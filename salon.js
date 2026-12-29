// Le rendez-vous des parties en ligne sans serveur à nous : deux pages se trouvent par des relais publics (Nostr, NIP-01), le temps
// d'échanger de quoi se relier de machine à machine. Rien de la partie n'y passe. Il parle au jeu comme le ferait meet.mjs
// (`in`, `peer`, `signal`, `no`, `over`) : src/game/net/room.gd ne voit presque pas la différence. Détails : docs/en_ligne.md.
//
// Un relais n'est pas digne de confiance, et n'importe qui l'écoute. Le code du salon n'est donc jamais écrit : il donne, par un calcul
// lent, un sujet et une clé. Les adresses, elles, sont chiffrées pour l'autre page seulement : deviner le code après coup ne les ouvre pas.
// Aucune horloge ici : le jeu appelle tick(), même caché derrière un autre onglet.
(() => {
	const KIND = 24_757; // événement éphémère : transmis, jamais gardé
	const SIGNS = 'CDFGHJKMNPQRTVWXY34679'; // les mêmes que meet.mjs
	const LENGTH = 6;
	const ROUNDS = 250_000; // tours de calcul pour tirer la clé du code
	const LONGEST = 48 * 1024; // signes d'un événement
	const KNOCK = 2000; // ms entre deux appels de l'invité
	const GIVE_UP = 10_000; // ms sans réponse : pas de salon à ce code (moins que REACH_TIME de room.gd)
	const HERE = 2500; // ms entre deux « je suis là », tant que le direct ne tient pas
	const ABSENT = 12_000; // ms sans rien entendre de l'autre
	const LOST = 45_000; // ms : on revient, et l'autre n'est plus là
	const PULSE = 40_000; // ms : un hôte seul vérifie que les relais l'entendent encore
	const GAP = 1500; // ms à attendre un message manquant avant de s'en passer
	const HOLD = 120; // s où l'on attend un absent

	// --- La courbe secp256k1, que les relais exigent pour signer (BIP 340) et que les navigateurs n'ont pas ---
	const P = 2n ** 256n - 2n ** 32n - 977n;
	const N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
	const G = [0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n, 1n];
	const mod = (a, m = P) => { const r = a % m; return r < 0n ? r + m : r; };
	function power(base, exponent) {
		let result = 1n;
		for (; exponent > 0n; exponent >>= 1n) {
			if (exponent & 1n) result = result * base % P;
			base = base * base % P;
		}
		return result;
	}
	function double([x, y, z]) {
		if (y === 0n || z === 0n) return [0n, 1n, 0n];
		const yy = y * y % P;
		const s = 4n * x * yy % P;
		const m = 3n * x * x % P;
		const nx = mod(m * m - 2n * s);
		return [nx, mod(m * (s - nx) - 8n * yy * yy), 2n * y * z % P];
	}
	function add(a, b) {
		if (a[2] === 0n) return b;
		if (b[2] === 0n) return a;
		const [za, zb] = [a[2] * a[2] % P, b[2] * b[2] % P];
		const [ua, ub] = [a[0] * zb % P, b[0] * za % P];
		const [sa, sb] = [a[1] * zb * b[2] % P, b[1] * za * a[2] % P];
		if (ua === ub) return sa === sb ? double(a) : [0n, 1n, 0n];
		const h = mod(ub - ua);
		const r = mod(sb - sa);
		const hh = h * h % P;
		const hhh = h * hh % P;
		const v = ua * hh % P;
		const x = mod(r * r - hhh - 2n * v);
		return [x, mod(r * (v - x) - sa * hhh), h * a[2] * b[2] % P];
	}
	function times(point, k) {
		let result = [0n, 1n, 0n];
		for (; k > 0n; k >>= 1n) {
			if (k & 1n) result = add(result, point);
			point = double(point);
		}
		if (result[2] === 0n) return null;
		const inverse = power(result[2], P - 2n);
		const square = inverse * inverse % P;
		return [result[0] * square % P, result[1] * square * inverse % P];
	}
	/** Le point d'abscisse x et d'ordonnée paire, ou null s'il n'y en a pas. */
	function lift(x) {
		if (x <= 0n || x >= P) return null;
		const c = (x * x * x + 7n) % P;
		const y = power(c, (P + 1n) / 4n);
		return y * y % P === c ? [x, y & 1n ? P - y : y, 1n] : null;
	}

	const subtle = globalThis.crypto?.subtle;
	const utf8 = new TextEncoder();
	const hex = (bytes) => Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
	const bytesOf = (text) => Uint8Array.from(text.match(/../g) ?? [], (two) => parseInt(two, 16));
	const number = (bytes) => BigInt(`0x${hex(bytes)}`);
	const wide = (value) => bytesOf(value.toString(16).padStart(64, '0'));
	const join = (...parts) => { const all = new Uint8Array(parts.reduce((sum, one) => sum + one.length, 0)); let at = 0; for (const one of parts) { all.set(one, at); at += one.length; } return all; };
	const random = (size) => crypto.getRandomValues(new Uint8Array(size));
	const sha = async (...parts) => new Uint8Array(await subtle.digest('SHA-256', join(...parts)));
	const tagged = async (tag, ...parts) => { const head = await sha(utf8.encode(tag)); return sha(head, head, ...parts); };
	const pack = (bytes) => btoa(Array.from(bytes, (b) => String.fromCharCode(b)).join(''));
	const unpack = (text) => Uint8Array.from(atob(text), (sign) => sign.charCodeAt(0));

	/** Une identité jetable, le temps d'un salon. */
	function identity(secret) {
		const d = number(secret);
		if (d === 0n || d >= N) return null;
		const [x, y] = times(G, d);
		return { secret, d: y & 1n ? N - d : d, id: hex(wide(x)) };
	}
	async function sign(who, digest, extra = random(32)) {
		const mask = await tagged('BIP0340/aux', extra);
		const nonce = mod(number(await tagged('BIP0340/nonce', wide(who.d).map((b, i) => b ^ mask[i]), bytesOf(who.id), digest)), N);
		const [x, y] = times(G, nonce);
		const k = y & 1n ? N - nonce : nonce;
		const e = mod(number(await tagged('BIP0340/challenge', wide(x), bytesOf(who.id), digest)), N);
		return hex(join(wide(x), wide(mod(k + e * who.d, N))));
	}

	const aes = (bytes) => subtle.importKey('raw', bytes, 'AES-GCM', false, ['encrypt', 'decrypt']);
	/** Du code au sujet et à la clé : lent exprès, un code n'a que six signes. */
	async function room(code) {
		const from = await subtle.importKey('raw', utf8.encode(code), 'PBKDF2', false, ['deriveBits']);
		const bits = new Uint8Array(await subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: utf8.encode('stickman-survival/salon/v1'), iterations: ROUNDS }, from, 512));
		return { topic: hex(bits.slice(0, 16)), raw: bits.slice(32), key: await aes(bits.slice(32)) };
	}
	/** La clé que seules ces deux pages ont : leur secret commun, mêlé à celui du salon. */
	async function shared(who, other, raw) {
		const point = lift(BigInt(`0x${other}`));
		return point && aes(await tagged('stickman-survival/paire/v1', wide(times(point, who.d)[0]), raw));
	}
	const bound = (from, to) => utf8.encode(`${from}>${to}`); // une fiche recopiée sous un autre nom ne s'ouvre pas
	async function seal(key, from, to, said) {
		const iv = random(12);
		return pack(join(iv, new Uint8Array(await subtle.encrypt({ name: 'AES-GCM', iv, additionalData: bound(from, to) }, key, utf8.encode(JSON.stringify(said))))));
	}
	async function open(key, from, to, content) {
		try {
			const all = unpack(content);
			const said = JSON.parse(new TextDecoder().decode(await subtle.decrypt({ name: 'AES-GCM', iv: all.slice(0, 12), additionalData: bound(from, to) }, key, all.slice(12))));
			return typeof said === 'object' && said !== null ? said : null;
		} catch { return null; }
	}

	const isKey = (text) => typeof text === 'string' && /^[0-9a-f]{64}$/.test(text);
	const isFlat = (value) => typeof value === 'object' && value !== null && !Array.isArray(value) && Object.keys(value).length <= 8 && Object.values(value).every((one) => ['string', 'number'].includes(typeof one));
	const reason = (why) => (/^[a-z_]{1,24}$/.test(why) ? why : 'left');

	class Meeting {
		constructor(urls) {
			this.links = urls.map((url) => ({ url, line: null, open: false, again: 0, misses: 0, heard: 0 }));
			this.told = []; // pour le jeu
			this.code = 0; // comme WebSocket.close : 4001, la place a été prise dans un autre onglet
			this.ended = false;
			this.run = hex(random(8)); // cette page-ci : rechargée, elle en a un autre
			this.born = Date.now();
			this.who = null;
			this.other = '';
			this.others = { run: '', born: 0, here: false, seen: 0, next: 0, kept: new Map(), gap: 0 };
			this.seat = -1;
			this.seated = false;
			this.linked = false; // le direct tient : plus rien à dire aux relais
			this.list = []; // signaux à envoyer, groupés
			this.count = 0;
			this.recent = []; // pour un relais qui s'ouvre juste après
			this.known = new Set();
			this.beaten = 0;
			this.looked = 0;
			this.reached = 0; // depuis quand un relais répond
			this.echo = false; // un relais nous a rendu notre propre message : il fait passer les nôtres
			this.inbox = Promise.resolve();
			this.outbox = Promise.resolve();
		}

		// --- Le jeu ---

		tell(said) { this.told.push(JSON.stringify(said)); }
		hear() { return this.told.shift() ?? ''; }
		waiting() { return this.told.length; }

		say(text) {
			const wish = JSON.parse(text);
			if (wish.do === 'signal') this.list.push(wish.data);
			else if (wish.do === 'linked') {
				this.linked = wish.on === true;
				this.others.seen = Date.now();
				this.beaten = 0;
			} else if (wish.do === 'leave') this.whisper({ do: 'bye', why: reason(wish.why) });
			else this.begin(wish).catch((error) => { console.error(error); this.stop('no', 'unreachable'); });
		}

		async begin(wish) {
			let secret = random(32);
			this.edition = String(wish.edition ?? '').slice(0, 64);
			if (wish.do === 'host') this.name = Array.from({ length: LENGTH }, () => SIGNS[this.dice(SIGNS.length)]).join('');
			else this.name = String(wish.code ?? '');
			this.seat = wish.do === 'join' ? 1 : 0;
			this.returning = wish.do === 'back';
			if (this.returning) {
				const kept = /^([hg])\.([0-9a-f]{64})\.([0-9a-f]{64})?\.(.*)$/.exec(wish.key);
				if (!kept) return this.stop('no', 'unknown');
				this.seat = kept[1] === 'h' ? 0 : 1;
				secret = bytesOf(kept[2]);
				this.other = kept[3] ?? '';
				this.edition = kept[4];
			}
			this.who = identity(secret);
			if (!this.who) return this.stop('no', 'unknown');
			this.room = await room(this.name);
			if (this.other) this.pair = await shared(this.who, this.other, this.room.raw);
			if (this.ended) return;
			this.ready = true;
			this.tick(true);
		}

		dice(sides) { // sans pencher vers les premiers
			for (;;) { const [value] = random(1); if (value < 256 - 256 % sides) return value % sides; }
		}

		key() { return `${this.seat === 0 ? 'h' : 'g'}.${hex(this.who.secret)}.${this.other}.${this.edition}`; }

		sit(here) {
			this.seated = true;
			this.tell({ say: 'in', code: this.name, key: this.key(), host: this.seat === 0, here, hold: HOLD, site: '' });
		}

		stop(say, why) {
			if (this.ended) return;
			this.tell({ say, why });
			this.close();
		}

		close(code = 1000) {
			if (this.ended) return;
			this.ended = true;
			this.code = code;
			// Nos derniers mots se chiffrent encore : les lignes se ferment juste après.
			this.outbox.finally(() => setTimeout(() => { for (const link of this.links) link.line?.close(); }, 400));
		}

		// --- Les relais ---

		tick(now_too = false) {
			const now = Date.now();
			if (this.ended || !this.ready || (!now_too && now - this.looked < 100)) return;
			this.looked = now;
			for (const link of this.links) {
				if (!link.line && now >= link.again) this.dial(link);
				else if (link.open && now - link.heard > PULSE * 2.5) link.line.close(); // une ligne morte ne le dit pas toujours
			}
			const beat = (every) => { if (now - this.beaten < every) return false; this.beaten = now; return true; };
			const { others } = this;
			if (!this.reached) return;
			if (!this.seated) {
				if (this.seat === 1 && !this.returning) {
					if (now - this.born > GIVE_UP && now - this.reached > 1500) this.stop('no', 'unknown');
					else if (beat(KNOCK)) this.shout({ do: 'knock', edition: this.edition });
				} else {
					if (beat(KNOCK)) this.shout({ do: 'here' });
					if (this.echo || now - this.reached > 2500) { this.sit(false); this.waited = now; }
				}
				return;
			}
			if (this.list.length && this.other) this.whisper({ do: 'signal', n: this.count++, list: this.list.splice(0, 40) });
			if (others.gap && now - others.gap > GAP) { others.next = Math.min(...others.kept.keys()); this.deliver(); }
			if (!this.other || this.linked) { if (beat(PULSE)) this.shout({ do: 'here' }); return; }
			if (beat(HERE)) this.shout({ do: 'here' });
			if (others.here && now - others.seen > ABSENT) { others.here = false; this.tell({ say: 'peer', here: false }); }
			if (this.returning && !others.run && now - this.waited > LOST) this.stop('over', 'gone');
		}

		dial(link) {
			let line;
			const lost = () => {
				if (link.line !== line) return;
				Object.assign(link, { line: null, open: false, misses: Math.min(link.misses + 1, 6) });
				link.again = Date.now() + 1000 * 2 ** link.misses;
			};
			try { line = new WebSocket(link.url); } catch { link.again = Infinity; return; }
			link.line = line;
			link.heard = Date.now();
			line.onopen = () => {
				if (this.ended) return line.close();
				Object.assign(link, { open: true, heard: Date.now() });
				line.send(JSON.stringify(['REQ', 'salon', { kinds: [KIND], '#t': [this.room.topic] }]));
				for (const { text, at } of this.recent) if (Date.now() - at < 8000) line.send(text);
			};
			line.onclose = lost;
			line.onerror = () => {};
			line.onmessage = ({ data }) => {
				link.heard = Date.now();
				if (this.ended || typeof data !== 'string' || data.length > LONGEST + 2048) return;
				let said;
				try { said = JSON.parse(data); } catch { return; }
				if (!Array.isArray(said)) return;
				if (said[0] === 'EOSE') { link.misses = 0; this.reached ||= Date.now(); }
				else if (said[0] === 'CLOSED') { link.misses = 5; line.close(); } // celui-ci ne veut pas de nous
				else if (said[0] === 'EVENT') this.inbox = this.inbox.then(() => this.take(said[2])).catch((error) => console.error(error));
			};
		}

		/** À qui a le code. */
		shout(said) { this.post(said, ''); }
		/** À l'autre page seulement. */
		whisper(said, to = this.other, pair = this.pair) { if (to && pair) this.post(said, to, pair); }

		post(said, to, pair) {
			if (!this.ready) return;
			this.outbox = this.outbox.then(async () => {
				const content = await seal(to ? pair : this.room.key, this.who.id, to, { ...said, run: this.run, born: this.born });
				const event = { pubkey: this.who.id, created_at: Math.floor(Date.now() / 1000), kind: KIND, tags: [['t', this.room.topic], ...(to ? [['p', to]] : [])], content };
				const digest = await sha(utf8.encode(JSON.stringify([0, event.pubkey, event.created_at, KIND, event.tags, content])));
				const text = JSON.stringify(['EVENT', { id: hex(digest), ...event, sig: await sign(this.who, digest) }]);
				this.recent = [...this.recent, { text, at: Date.now() }].slice(-6);
				for (const link of this.links) if (link.open && link.line.readyState === 1) link.line.send(text);
			}).catch((error) => console.error(error));
		}

		// --- L'autre page ---

		/** Un événement, tel qu'un relais le donne. Les relais vérifient les signatures ; nous, que son auteur a la clé. */
		async take(event) {
			if (this.ended || !isKey(event?.pubkey) || typeof event.content !== 'string' || event.content.length > LONGEST || !Array.isArray(event.tags)) return;
			if (this.known.has(event.content)) return; // le même, par un autre relais
			this.known.add(event.content);
			if (this.known.size > 600) this.known.delete(this.known.values().next().value);
			const from = event.pubkey;
			const to = event.tags.find((tag) => tag?.[0] === 'p')?.[1] ?? '';
			if (to !== '' && (to !== this.who.id || from === this.who.id)) return;
			let pair = from === this.other ? this.pair : null;
			if (to !== '' && !pair) {
				if (this.seat !== 1 || this.other) return; // seul l'invité entend un inconnu : l'hôte qui lui répond
				pair = await shared(this.who, from, this.room.raw);
				if (!pair) return;
			}
			const said = await open(to ? pair : this.room.key, from, to, event.content);
			if (this.ended || !said || typeof said.run !== 'string' || !Number.isFinite(said.born)) return;
			if (from === this.who.id) {
				if (said.run === this.run) this.echo = true;
				else if (said.born > this.born) this.close(4001);
				return;
			}
			if (to === '') {
				if (said.do === 'knock' && this.seat === 0 && this.seated) return this.answer(from, said);
				if (said.do === 'here' && from === this.other) this.greet(said);
				return;
			}
			if (said.do === 'in' && !this.other && !this.seated) {
				Object.assign(this, { other: from, pair });
				Object.assign(this.others, { run: said.run, born: said.born, here: true, seen: Date.now() });
				return this.sit(true);
			}
			if (said.do === 'no' && !this.other && !this.seated) return this.stop('no', reason(said.why));
			if (from !== this.other || !this.greet(said)) return;
			if (said.do === 'bye') this.stop('over', reason(said.why));
			else if (said.do === 'signal' && Number.isSafeInteger(said.n) && Array.isArray(said.list) && said.n >= this.others.next && this.others.kept.size < 64) {
				this.others.kept.set(said.n, said.list.filter(isFlat).slice(0, 60));
				this.deliver();
			}
		}

		/** Quelqu'un frappe au salon : le premier venu de la même version prend la place. */
		async answer(from, said) {
			const pair = from === this.other ? this.pair : await shared(this.who, from, this.room.raw);
			if (!pair) return;
			const refusal = this.other && from !== this.other ? 'full' : said.edition !== this.edition ? 'edition' : '';
			if (refusal) return this.whisper({ do: 'no', why: refusal }, from, pair);
			if (!this.other) {
				Object.assign(this, { other: from, pair });
				this.tell({ say: 'key', key: this.key() }); // pour le retrouver après un rechargement
			}
			this.whisper({ do: 'in' });
			this.greet(said);
		}

		/** Il est là. Faux si le message vient d'une page qu'il a depuis rechargée. */
		greet({ run, born }) {
			const { others } = this;
			if (run !== others.run) {
				if (born < others.born) return false;
				if (others.here) this.tell({ say: 'peer', here: false });
				Object.assign(others, { run, born, here: false, next: 0, gap: 0 });
				others.kept.clear();
				this.count = 0;
				this.list = [];
				this.beaten = 0; // se présenter aussitôt
			}
			others.seen = Date.now();
			if (!others.here) { others.here = true; this.tell({ say: 'peer', here: true }); }
			return true;
		}

		/** Dans l'ordre : deux relais ne vont pas à la même vitesse. */
		deliver() {
			const { others } = this;
			for (; others.kept.has(others.next); others.next++) {
				for (const data of others.kept.get(others.next)) this.tell({ say: 'signal', data });
				others.kept.delete(others.next);
			}
			others.gap = others.kept.size ? others.gap || Date.now() : 0;
		}
	}

	globalThis.jeu_rendezvous = {
		/** `list` : adresses des relais, en JSON. Rien si le navigateur ne sait pas chiffrer (page sans HTTPS). */
		open: (list) => (subtle ? new Meeting(JSON.parse(list)) : null),
		sign, identity, bytesOf, hex, // pour check_relays.mjs
	};
})();
