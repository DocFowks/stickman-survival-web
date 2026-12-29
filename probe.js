// Sonde de mesure, chargée dans la page AVANT le moteur (balise script vers probe.js, posée par html/head_include).
// Depuis Godot : JavaScriptBridge.eval("window.__probe && __probe.begin('foule:200')"), puis .end(), et .done() à la fin.
// Une mesure garde les images ENTIÈRES entre begin et end : celles où ces appels tombent sont écartées.
//   work     : durée de tous les rappels de requestAnimationFrame de l'image, sur le fil principal
//   thread   : occupation totale du fil principal, son et navigateur compris (moyenne ajoutée par measure.mjs)
//   interval : du début de cette image au début de la suivante
//   gpu      : temps de la carte graphique, si le navigateur le donne (EXT_disjoint_timer_query_webgl2)
(() => {
	'use strict';
	if (window.__probe) return;

	const CAPACITY = 1 << 18; // images gardées pour toute la page : 30 min à 144 images/s
	const QUERIES = 16; // demandes de temps en vol vers la carte graphique
	const LIMITS = { over_16_7: 16.7, over_20: 20, over_33_4: 33.4 }; // ms
	const ROUNDING = 0.05; // ms : demi-pas de l'horloge arrondie, sinon 16,7 pile compte comme « au-delà de 16,7 »

	const READING = [
		'Durées en ms. performance.now() est arrondi à 0,1 ms hors page isolée, à 0,005 ms en page isolée (clock.step_ms : pas observé).',
		'work ne compte que requestAnimationFrame. Le son (surtout les sons joués en même temps), l\'envoi de l\'image et le ramasse-miettes occupent aussi le fil principal : thread.per_frame (moyenne, relevée par measure.mjs) compte tout. C\'est lui qui doit tenir dans 16,7 ms.',
		'Sur un écran à 60 Hz, un intervalle normal oscille autour de 16,7 ms : y lire over_20, pas over_16_7.',
		'work contient l\'attente de la carte quand elle est débordée : si work et gpu sont proches, c\'est la carte qui limite.',
		'gpu contient l\'attente de l\'écran : ne le lire que dans une mesure sans limite d\'images. Une carte peu chargée baisse aussi sa fréquence.',
	];

	// Tout est réservé d'avance : rien n'est alloué pendant une mesure.
	const work = new Float32Array(CAPACITY);
	const interval = new Float32Array(CAPACITY);
	const gpu = new Float32Array(CAPACITY).fill(NaN);
	const queries = new Array(QUERIES).fill(null);
	const querySlot = new Int32Array(QUERIES);
	let queryHead = 0; // prochaine demande à poser
	let queryTail = 0; // plus ancienne demande sans réponse

	// Depuis le début de la navigation. page_ms (page reçue) contient le retard du navigateur : à soustraire pour comparer.
	const load = { page_ms: null, engine_ms: null, context_ms: null, first_frame_ms: null };
	const notes = {};
	const measures = [];
	let open = null; // mesure en cours
	let used = 0; // cases remplies
	let slot = -1; // case de l'image en cours, -1 si elle n'est pas mesurée
	let frameStamp = -1;
	let frameStart = 0;
	let frameWork = 0;
	let gl = null;
	let timer = null;
	let heap = null; // WebAssembly.Memory du moteur
	let resolveContext, resolveDone;
	const context = new Promise((resolve) => { resolveContext = resolve; });
	const finished = new Promise((resolve) => { resolveDone = resolve; });

	// --- Images -------------------------------------------------------------------------------
	function nextFrame(stamp, at) {
		if (slot >= 0) {
			interval[slot] = at - frameStart;
			work[slot] = frameWork;
			used = slot + 1;
		}
		slot = open !== null && used < CAPACITY ? used : -1;
		frameStamp = stamp;
		frameStart = at;
		frameWork = 0;
		if (timer !== null) readQueries();
	}

	function run(callback, stamp) {
		const at = performance.now();
		if (stamp !== frameStamp) nextFrame(stamp, at);
		const timed = timer !== null && slot >= 0 && queryHead - queryTail < QUERIES;
		if (timed) gl.beginQuery(timer.TIME_ELAPSED_EXT, queries[queryHead % QUERIES]);
		const start = performance.now();
		try {
			callback(stamp);
		} finally {
			frameWork += performance.now() - start;
			if (timed) {
				gl.endQuery(timer.TIME_ELAPSED_EXT);
				querySlot[queryHead % QUERIES] = slot; // -1 si la mesure vient de finir
				queryHead++;
			}
			if (load.first_frame_ms === null && gl !== null) load.first_frame_ms = performance.now();
		}
	}

	// Emscripten redonne toujours la même fonction : son enveloppe n'est créée qu'une fois.
	const wrappers = new WeakMap();
	const nativeRequest = window.requestAnimationFrame.bind(window);
	window.requestAnimationFrame = (callback) => {
		let wrapper = wrappers.get(callback);
		if (wrapper === undefined) {
			wrapper = (stamp) => run(callback, stamp);
			wrappers.set(callback, wrapper);
		}
		return nativeRequest(wrapper);
	};

	function readQueries() {
		while (queryTail < queryHead) {
			const i = queryTail % QUERIES;
			if (!gl.getQueryParameter(queries[i], gl.QUERY_RESULT_AVAILABLE)) return;
			const elapsed = gl.getQueryParameter(queries[i], gl.QUERY_RESULT) / 1e6;
			const target = querySlot[i];
			if (target >= 0 && !gl.getParameter(timer.GPU_DISJOINT_EXT)) {
				gpu[target] = (gpu[target] || 0) + elapsed; // NaN au départ, puis somme des rappels de l'image
			}
			queryTail++;
		}
	}

	// --- Contexte WebGL et mémoire du moteur --------------------------------------------------
	const nativeGetContext = HTMLCanvasElement.prototype.getContext;
	HTMLCanvasElement.prototype.getContext = function (type, attributes) {
		const created = nativeGetContext.call(this, type, attributes);
		// Les toiles hors page servent aux essais de compatibilité du moteur : on les ignore.
		if (gl === null && created !== null && type === 'webgl2' && this.isConnected) {
			gl = created;
			load.context_ms = performance.now();
			timer = window.__probeGpuTimer === false ? null : gl.getExtension('EXT_disjoint_timer_query_webgl2');
			if (timer !== null) for (let i = 0; i < QUERIES; i++) queries[i] = gl.createQuery();
			resolveContext();
		}
		return created;
	};

	const findHeap = (group) => {
		for (const value of Object.values(group ?? {})) if (value instanceof WebAssembly.Memory) heap = value;
	};
	for (const name of ['instantiate', 'instantiateStreaming']) {
		const native = WebAssembly[name];
		WebAssembly[name] = async (source, imports) => {
			const result = await native.call(WebAssembly, source, imports);
			for (const group of Object.values(imports ?? {})) findHeap(group); // avec fils : mémoire importée
			findHeap((result.instance ?? result).exports); // sans fils : mémoire exportée
			load.engine_ms ??= performance.now();
			return result;
		};
	}

	const mega = (bytes) => (bytes === undefined ? null : +(bytes / 1048576).toFixed(1));
	const memory = () => ({
		wasm_mb: mega(heap?.buffer.byteLength),
		js_mb: mega(performance.memory?.usedJSHeapSize), // Chromium seulement
	});

	// --- Rapport ------------------------------------------------------------------------------
	const round = (value) => +value.toFixed(3);
	const mark = (edge) => window.__probeMark?.(edge); // posé par measure.mjs : relève l'occupation du fil principal

	function summary(values) {
		const sorted = values.filter((v) => !Number.isNaN(v)).sort(); // tableau typé : tri numérique
		const n = sorted.length;
		if (n === 0) return null;
		const rank = (p) => round(sorted[Math.max(0, Math.ceil(p * n) - 1)]);
		const out = {
			samples: n,
			mean: round(sorted.reduce((sum, v) => sum + v, 0) / n),
			median: rank(0.5), p95: rank(0.95), p99: rank(0.99), max: rank(1),
		};
		for (const [key, limit] of Object.entries(LIMITS)) out[key] = +(sorted.filter((v) => v > limit + ROUNDING).length / n).toFixed(4);
		return out;
	}

	function details(measure) {
		const to = measure.to ?? used;
		const frames = interval.subarray(measure.from, to);
		const seconds = frames.reduce((sum, v) => sum + v, 0) / 1000;
		return {
			name: measure.name, frames: frames.length, seconds: round(seconds),
			fps: seconds > 0 ? +(frames.length / seconds).toFixed(1) : null,
			work: summary(work.subarray(measure.from, to)),
			interval: summary(frames),
			gpu: summary(gpu.subarray(measure.from, to)),
			memory: measure.memory, notes: measure.notes,
			closed: measure.to !== null, truncated: to >= CAPACITY,
		};
	}

	// Plus petit saut observé de l'horloge.
	function clockStep() {
		let step = Infinity;
		for (let i = 0; i < 50; i++) {
			const a = performance.now();
			let b = a;
			while (b === a) b = performance.now();
			step = Math.min(step, b - a);
		}
		return +step.toFixed(4);
	}

	window.__probe = {
		context, // promesse : le moteur a créé son contexte WebGL2
		finished, // promesse : le jeu a appelé done()

		begin(name) {
			if (open !== null) this.end();
			open = { name: String(name), from: used, to: null, notes: {}, memory: null };
			measures.push(open);
			mark('begin');
		},
		end() {
			if (open === null) return;
			open.to = used;
			open.memory = memory();
			open = null;
			slot = -1; // l'image en cours contient l'appel à end : écartée
			mark('end');
		},
		note(key, value) {
			(open === null ? notes : open.notes)[key] = value;
		},
		done() {
			this.end();
			resolveDone();
		},
		graphics() {
			const info = gl?.getExtension('WEBGL_debug_renderer_info');
			return {
				renderer: info ? gl.getParameter(info.UNMASKED_RENDERER_WEBGL) : null,
				vendor: info ? gl.getParameter(info.UNMASKED_VENDOR_WEBGL) : null,
				canvas: gl ? [gl.drawingBufferWidth, gl.drawingBufferHeight] : null,
				gpu_timer: timer !== null,
			};
		},
		report() {
			load.page_ms = performance.getEntriesByType('navigation')[0]?.responseEnd ?? null;
			return {
				reading: READING,
				clock: { isolated: window.crossOriginIsolated, step_ms: clockStep() },
				page: { user_agent: navigator.userAgent, cores: navigator.hardwareConcurrency, pixel_ratio: devicePixelRatio, hidden: document.hidden },
				graphics: this.graphics(), load, memory: memory(), notes, measures: measures.map(details),
			};
		},
	};
})();
