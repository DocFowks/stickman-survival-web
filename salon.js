// Le rendez-vous des parties en ligne sans serveur à nous : les pages d'un salon se trouvent par des relais publics (Nostr, NIP-01), le temps
// d'échanger de quoi se relier de machine à machine. Rien de la partie n'y passe. Il parle au jeu comme le ferait meet.mjs
// (`in`, `peer`, `signal`, `no`, `over`) : src/game/net/room.gd ne voit presque pas la différence. Détails : docs/en_ligne.md.
//
// Un relais n'est pas digne de confiance, et n'importe qui l'écoute. Le code du salon n'est donc jamais écrit : il donne, par un calcul
// lent, un sujet et une clé. Les adresses, elles, sont chiffrées pour l'autre page seulement : deviner le code après coup ne les ouvre pas.
// Aucune horloge ici : le jeu appelle tick(), même caché derrière un autre onglet.
(() => {
	const KIND = 24_757; // événement éphémère : transmis, jamais gardé
	const KIND_LIST = 24_758; // l'annonce d'un salon public
	const SEATS = 4; // places d'un salon, au plus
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
	const SILENT = 100_000; // ms sans un mot d'un relais : sa ligne est morte
	const SHOW = 3000; // ms entre deux annonces d'un salon public
	const FORGET = 10_000; // ms sans annonce : il n'est plus dans la liste
	const STALE = 300; // s d'écart d'horloge admis pour une annonce
	const CROWD = 60; // salons dans la liste, au plus
	const CODE = new RegExp(`^[${SIGNS}]{${LENGTH}}$`);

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
	const times = (point, k) => affine(multiple(point, k));
	function multiple(point, k) {
		let result = [0n, 1n, 0n];
		for (; k > 0n; k >>= 1n) {
			if (k & 1n) result = add(result, point);
			point = double(point);
		}
		return result;
	}
	function affine(result) {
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

	/** La signature est-elle bien celle de cet auteur ? */
	async function verify(id, digest, sig) {
		if (!/^[0-9a-f]{128}$/.test(sig)) return false;
		const [r, s] = [BigInt(`0x${sig.slice(0, 64)}`), BigInt(`0x${sig.slice(64)}`)];
		const point = lift(BigInt(`0x${id}`));
		if (!point || r >= P || s >= N) return false;
		const e = mod(number(await tagged('BIP0340/challenge', wide(r), bytesOf(id), digest)), N);
		const found = affine(add(multiple(G, s), multiple(point, mod(N - e, N))));
		return found !== null && !(found[1] & 1n) && found[0] === r;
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

	/** Les lignes vers les relais : elles se rouvrent seules, et disent aux nouveaux venus ce qui vient d'être dit. */
	class Lines {
		constructor(urls, name, filter, heard) {
			this.all = urls.map((url) => ({ url, line: null, open: false, again: 0, misses: 0, heard: 0 }));
			Object.assign(this, { name, filter, heard });
			this.recent = []; // pour un relais qui s'ouvre juste après
			this.reached = 0; // depuis quand un relais répond
			this.ended = false;
		}

		tick(now) {
			for (const link of this.all) {
				if (!link.line && now >= link.again) this.dial(link);
				else if (link.open && now - link.heard > SILENT) link.line.close(); // une ligne morte ne le dit pas toujours
			}
		}

		dial(link) {
			let line;
			const lost = () => {
				if (link.line !== line) return;
				Object.assign(link, { line: null, open: false, live: false, misses: Math.min(link.misses + 1, 6) });
				link.again = Date.now() + 1000 * 2 ** link.misses;
			};
			try { line = new WebSocket(link.url); } catch { link.again = Infinity; return; }
			link.line = line;
			link.heard = Date.now();
			line.onopen = () => {
				if (this.ended) return line.close();
				Object.assign(link, { open: true, heard: Date.now() });
				line.send(JSON.stringify(['REQ', this.name, this.filter]));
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
				if (said[0] === 'EOSE') { link.misses = 0; link.live = true; this.reached ||= Date.now(); }
				else if (said[0] === 'CLOSED') { link.misses = 5; line.close(); } // celui-ci ne veut pas de nous
				else if (said[0] === 'EVENT' && typeof said[2] === 'object' && said[2] !== null) this.heard(said[2], link.live === true); // avant EOSE : ce que le relais a gardé
			};
		}

		/** `keep` : le redire à un relais qui s'ouvre dans les huit secondes. */
		send(text, keep = true) {
			if (keep) this.recent = [...this.recent, { text, at: Date.now() }].slice(-8);
			for (const link of this.all) if (link.open && link.line.readyState === 1) link.line.send(text);
		}

		close() {
			this.ended = true;
			for (const link of this.all) link.line?.close();
		}
	}

	const digestOf = (event) => sha(utf8.encode(JSON.stringify([0, event.pubkey, event.created_at, event.kind, event.tags, event.content])));
	/** Un événement signé, prêt à partir. */
	async function signed(who, kind, tags, content, at = Math.floor(Date.now() / 1000)) {
		const event = { pubkey: who.id, created_at: at, kind, tags, content };
		const digest = await digestOf(event);
		return JSON.stringify(['EVENT', { id: hex(digest), ...event, sig: await sign(who, digest) }]);
	}
	/** Le sujet où s'annoncent les salons publics de cette version du jeu. */
	const square = async (edition) => hex(await sha(utf8.encode(`stickman-survival/salons/v1/${edition}`))).slice(0, 32);

	/** L'autre bout, vu d'ici : un invité pour l'hôte, l'hôte pour un invité. */
	class Mate {
		constructor(id, pair) {
			Object.assign(this, { id, pair, run: '', born: 0, here: false, seen: 0, next: 0, kept: new Map(), gap: 0 });
			this.linked = false; // le direct tient : plus rien à dire aux relais
			this.list = []; // signaux à lui envoyer, groupés
			this.count = 0;
		}
	}

	class Meeting {
		constructor(urls) {
			this.urls = urls;
			this.told = []; // pour le jeu
			this.code = 0; // comme WebSocket.close : 4001, la place a été prise dans un autre onglet
			this.ended = false;
			this.run = hex(random(8)); // cette page-ci : rechargée, elle en a un autre
			this.born = Date.now();
			this.who = null;
			this.seats = 2;
			this.mates = new Map(); // place → Mate ; l'hôte tient la place 0
			this.banned = new Set(); // marques de ceux que l'hôte a exclus
			this.shut = false; // une partie est en cours : seuls ceux qui en sont peuvent revenir
			this.card = null; // salon public : ce qui s'en annonce
			this.shown = 0;
			this.stamp = 0; // l'heure de notre dernière annonce, en s : chacune est plus récente que la précédente
			this.farewell = ''; // de quoi la retirer, signé d'avance : une page qui se ferme n'a plus le temps de rien calculer
			this.cries = 0;
			this.seat = -1;
			this.seated = false;
			this.known = new Set();
			this.beaten = 0;
			this.looked = 0;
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
			const mate = this.mates.get(wish.to ?? 0);
			if (wish.do === 'signal') mate?.list.push(wish.data);
			else if (wish.do === 'linked') {
				if (mate) Object.assign(mate, { linked: wish.on === true, seen: Date.now() });
				this.beaten = 0;
			} else if (wish.do === 'free') this.free(wish.to, reason(wish.why), wish.ban === true);
			else if (wish.do === 'shut') this.shut = wish.on === true;
			else if (wish.do === 'show') this.show(wish.card);
			else if (wish.do === 'leave') {
				this.show(null);
				for (const one of this.mates.values()) this.whisper({ do: 'bye', why: reason(wish.why) }, one);
			} else this.begin(wish).catch((error) => { console.error(error); this.stop('no', 'unreachable'); });
		}

		async begin(wish) {
			let secret = random(32);
			this.edition = String(wish.edition ?? '').slice(0, 64);
			this.mark = String(wish.mark ?? '').slice(0, 64);
			if (wish.do === 'host') {
				this.name = Array.from({ length: LENGTH }, () => SIGNS[this.dice(SIGNS.length)]).join('');
				this.seats = Math.min(Math.max(Number(wish.seats) || 2, 2), SEATS);
			} else this.name = String(wish.code ?? '');
			if (wish.do !== 'join') this.seat = 0;
			this.returning = wish.do === 'back';
			let ids = [];
			if (this.returning) {
				const kept = /^([0-3])\.([2-4])\.([0-9a-f]{64})\.([0-9a-f,]*)\.(.*)$/.exec(wish.key);
				if (!kept) return this.stop('no', 'unknown');
				this.seat = Number(kept[1]);
				this.seats = Number(kept[2]);
				secret = bytesOf(kept[3]);
				ids = kept[4].split(',');
				this.edition = kept[5];
			}
			this.who = identity(secret);
			if (!this.who) return this.stop('no', 'unknown');
			this.room = await room(this.name);
			this.square = await square(this.edition);
			for (const [n, id] of ids.entries()) {
				const pair = isKey(id) && await shared(this.who, id, this.room.raw);
				if (pair) this.mates.set(this.seat === 0 ? n + 1 : 0, new Mate(id, pair));
			}
			if (this.ended) return;
			this.lines = new Lines(this.urls, 'salon', { kinds: [KIND], '#t': [this.room.topic] },
				(event) => { this.inbox = this.inbox.then(() => this.take(event)).catch((error) => console.error(error)); });
			this.ready = true;
			this.tick(true);
		}

		dice(sides) { // sans pencher vers les premiers
			for (;;) { const [value] = random(1); if (value < 256 - 256 % sides) return value % sides; }
		}

		key() {
			const ids = this.seat === 0 ? Array.from({ length: this.seats - 1 }, (_, n) => this.mates.get(n + 1)?.id ?? '') : [this.mates.get(0).id];
			return `${this.seat}.${this.seats}.${hex(this.who.secret)}.${ids.join(',')}.${this.edition}`;
		}

		sit() {
			this.seated = true;
			this.tell({ say: 'in', code: this.name, key: this.key(), seat: this.seat, seats: this.seats, hold: HOLD });
			for (const [who, mate] of this.mates) {
				if (mate.here) this.tell({ say: 'peer', who, here: true });
				this.deliver(who, mate);
			}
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
			if (code !== 4001) this.hush(); // pris dans un autre onglet, le salon vit toujours
			// Nos derniers mots se chiffrent encore : les lignes se ferment juste après.
			this.outbox.finally(() => setTimeout(() => this.lines?.close(), 400));
		}

		// --- À chaque image ---

		tick(now_too = false) {
			const now = Date.now();
			if (this.ended || !this.ready || (!now_too && now - this.looked < 100)) return;
			this.looked = now;
			this.lines.tick(now);
			const beat = (every) => { if (now - this.beaten < every) return false; this.beaten = now; return true; };
			const { reached } = this.lines;
			if (!reached) return;
			if (!this.seated) {
				if (this.seat < 0) {
					if (now - this.born > GIVE_UP && now - reached > 1500) this.stop('no', 'unknown');
					else if (beat(KNOCK)) this.shout({ do: 'knock', edition: this.edition, mark: this.mark });
				} else {
					if (beat(KNOCK)) this.shout({ do: 'here' });
					if (this.echo || now - reached > 2500) { this.sit(); this.waited = now; }
				}
				return;
			}
			this.announce(now);
			for (const [who, mate] of this.mates) {
				if (mate.list.length) this.whisper({ do: 'signal', n: mate.count++, page: mate.run, list: mate.list.splice(0, 40) }, mate);
				if (mate.gap && now - mate.gap > GAP) { mate.next = Math.min(...mate.kept.keys()); this.deliver(who, mate); }
				if (!mate.linked && mate.here && now - mate.seen > ABSENT) { mate.here = false; this.tell({ say: 'peer', who, here: false }); }
				if (this.returning && !mate.run && now - this.waited > LOST) this.lose(who, 'gone');
			}
			// Tant que quelqu'un cherche un chemin, on se signale souvent ; sinon, juste de quoi savoir que les relais nous entendent.
			if (beat([...this.mates.values()].some((mate) => !mate.linked) ? HERE : PULSE)) this.shout({ do: 'here' });
		}

		/** À qui a le code. */
		shout(said) { this.post(said); }
		/** À cette page seulement. */
		whisper(said, mate) { if (mate) this.post(said, mate); }

		post(said, mate = null) {
			if (!this.ready) return;
			this.outbox = this.outbox.then(async () => {
				const to = mate?.id ?? '';
				const content = await seal(mate ? mate.pair : this.room.key, this.who.id, to, { ...said, run: this.run, born: this.born });
				this.lines.send(await signed(this.who, KIND, [['t', this.room.topic], ...(to ? [['p', to]] : [])], content));
			}).catch((error) => console.error(error));
		}

		// --- L'annonce d'un salon public ---

		show(card) {
			const was = this.card !== null;
			this.card = this.seat === 0 && isFlat(card) ? card : null;
			this.shown = 0;
			if (was && !this.card) this.hush();
		}

		/** Complet ou en pleine partie, il se retire de la liste tout de suite. */
		announce(now) {
			const free = !this.shut && this.mates.size < this.seats - 1;
			if (!this.card || (!free && this.away)) return;
			if (!free) { this.away = true; return this.hush(); }
			if (this.away) this.shown = 0;
			this.away = false;
			const players = this.mates.size + 1;
			if (now - this.shown < SHOW && players === this.players) return;
			Object.assign(this, { shown: now, players });
			this.cry({ ...this.card, code: this.name, players, seats: Math.min(this.card.seats || SEATS, this.seats) }); // un duel n'a que deux places
		}

		cry(said) {
			if (!this.ready) return;
			const turn = ++this.cries;
			this.outbox = this.outbox.then(async () => {
				const sign_ = (what) => {
					this.stamp = Math.max(Math.floor(Date.now() / 1000), this.stamp + 1);
					return signed(this.who, KIND_LIST, [['t', this.square]], JSON.stringify(what), this.stamp);
				};
				const card = await sign_(said);
				const farewell = await sign_({ gone: 1 });
				if (turn !== this.cries) return; // retirée entre-temps
				this.farewell = farewell;
				this.lines.send(card, false);
			}).catch((error) => console.error(error));
		}

		/** Hors de la liste, sur-le-champ et sans rien attendre : la page se ferme peut-être. */
		hush() {
			this.cries++;
			this.shown = 0; // si la page revient, elle s'annonce de nouveau
			if (this.farewell) this.lines.send(this.farewell, false);
			this.farewell = '';
		}

		// --- Les autres pages ---

		/** Un événement, tel qu'un relais le donne. Un relais peut mentir : on vérifie la clé du salon, puis la signature. */
		async take(event) {
			if (this.ended || !isKey(event.pubkey) || typeof event.content !== 'string' || event.content.length > LONGEST || !Array.isArray(event.tags)) return;
			if (this.known.has(event.content)) return; // le même, par un autre relais
			const from = event.pubkey;
			const to = event.tags.find((tag) => tag?.[0] === 'p')?.[1] ?? '';
			if (to !== '' && (to !== this.who.id || from === this.who.id)) return;
			let [who, mate] = [...this.mates].find(([, one]) => one.id === from) ?? [-1, null];
			let pair = mate?.pair;
			if (to !== '' && !pair) {
				if (this.seat !== -1) return; // seul l'invité entend un inconnu : l'hôte qui lui répond
				pair = await shared(this.who, from, this.room.raw);
				if (!pair) return;
			}
			const said = await open(to ? pair : this.room.key, from, to, event.content);
			if (this.ended || !said || typeof said.run !== 'string' || !Number.isFinite(said.born)) return;
			if (typeof event.sig !== 'string' || !await verify(from, await digestOf(event), event.sig) || this.ended || this.known.has(event.content)) return;
			this.known.add(event.content); // le même, reçu de deux relais à la fois, ne compte qu'une fois
			if (this.known.size > 1200) this.known.delete(this.known.values().next().value);
			if (from === this.who.id) {
				if (said.run === this.run) this.echo = true;
				else if (said.born > this.born) this.close(4001);
				return;
			}
			if (to === '') {
				if (said.do === 'knock' && this.seat === 0 && this.seated) return this.answer(from, said);
				if (said.do === 'here' && mate && this.mates.get(who) === mate) this.greet(who, mate, said);
				return;
			}
			if (this.seat === -1) {
				if (said.do === 'no') return this.stop('no', reason(said.why));
				if (said.do !== 'in' || !(said.seat >= 1 && said.seat < SEATS)) return;
				mate = new Mate(from, pair);
				Object.assign(mate, { run: said.run, born: said.born, here: true, seen: Date.now() });
				Object.assign(this, { seat: Math.floor(said.seat), seats: Math.min(Math.max(Number(said.seats) || 2, 2), SEATS) });
				this.mates.set(0, mate);
				return this.sit();
			}
			if (this.mates.get(who) !== mate || !mate || !this.greet(who, mate, said)) return;
			if (said.do === 'bye') this.lose(who, reason(said.why));
			else if (said.page && said.page !== this.run) return; // pour la page d'avant, qu'un relais redit : elle défaisait la liaison neuve
			else if (said.do === 'signal' && Number.isSafeInteger(said.n) && Array.isArray(said.list) && said.n >= mate.next && mate.kept.size < 64) {
				mate.kept.set(said.n, said.list.filter(isFlat).slice(0, 60));
				this.deliver(who, mate);
			}
		}

		/** Quelqu'un frappe au salon : les premiers venus de la même version prennent les places. */
		async answer(from, said) {
			let [who, mate] = [...this.mates].find(([, one]) => one.id === from) ?? [-1, null];
			if (!mate) {
				const pair = await shared(this.who, from, this.room.raw);
				if (!pair || this.ended) return;
				mate = new Mate(from, pair);
				who = Array.from({ length: this.seats - 1 }, (_, n) => n + 1).find((n) => !this.mates.has(n)) ?? -1;
				const mark = typeof said.mark === 'string' ? said.mark : '';
				const refusal = said.edition !== this.edition ? 'edition' : mark && this.banned.has(mark) ? 'kicked' : this.shut ? 'playing' : who < 0 ? 'full' : '';
				if (refusal) return this.whisper({ do: 'no', why: refusal }, mate);
				mate.mark = mark;
				this.mates.set(who, mate);
				this.tell({ say: 'key', key: this.key() }); // pour le retrouver après un rechargement
			}
			this.whisper({ do: 'in', seat: who, seats: this.seats }, mate);
			this.greet(who, mate, said);
		}

		/** L'hôte libère une place. */
		free(who, why, ban) {
			const mate = this.mates.get(who);
			if (this.seat !== 0 || !mate) return;
			if (ban && mate.mark) this.banned.add(mate.mark);
			this.whisper({ do: 'bye', why }, mate);
			this.mates.delete(who);
			this.tell({ say: 'key', key: this.key() });
		}

		/** Il est parti pour de bon. Sans l'hôte, plus de salon ; sans un invité, une place de plus. */
		lose(who, why) {
			if (who === 0) return this.stop('over', why);
			this.mates.delete(who);
			this.tell({ say: 'gone', who, why });
			this.tell({ say: 'key', key: this.key() });
		}

		/** Il est là. Faux si le message vient d'une page qu'il a depuis rechargée. */
		greet(who, mate, { run, born }) {
			if (run !== mate.run) {
				if (born < mate.born) return false;
				if (mate.here && this.seated) this.tell({ say: 'peer', who, here: false });
				Object.assign(mate, { run, born, here: false, next: 0, gap: 0, count: 0, list: [] });
				mate.kept.clear();
				this.beaten = 0; // se présenter aussitôt
			}
			mate.seen = Date.now();
			if (!mate.here) {
				mate.here = true;
				if (this.seated) this.tell({ say: 'peer', who, here: true });
			}
			return true;
		}

		/** Dans l'ordre : deux relais ne vont pas à la même vitesse. */
		deliver(who, mate) {
			if (!this.seated) return;
			for (; mate.kept.has(mate.next); mate.next++) {
				for (const data of mate.kept.get(mate.next)) this.tell({ say: 'signal', who, data });
				mate.kept.delete(mate.next);
			}
			mate.gap = mate.kept.size ? mate.gap || Date.now() : 0;
		}
	}

	/**
	 * Les salons publics du moment. N'importe qui peut écrire sur un relais : une annonce doit être de notre version, bien faite,
	 * signée, dite à l'instant et plus récente que la précédente du même hôte ; la liste est bornée, et le jeu contrôle encore ce qu'il en montre.
	 */
	class Square {
		constructor(urls, edition) {
			this.found = new Map(); // auteur → { card, at }
			this.last = new Map(); // auteur → heure de sa dernière annonce, retrait compris : rien de plus vieux ne la fait revenir
			this.due = [];
			this.busy = false;
			this.turn = 0; // change quand la liste change
			this.ended = false;
			square(edition).then((topic) => {
				this.topic = topic;
				this.lines = new Lines(urls, 'salons', { kinds: [KIND_LIST], '#t': [topic], limit: 1 },
					// Éphémères, ces annonces sont pourtant gardées par plusieurs relais, longtemps après le salon : seul le direct compte.
					(event, live) => { if (live) this.hear(event); });
				if (this.ended) this.lines.close();
			});
		}

		tick() {
			const now = Date.now();
			if (this.ended || !this.lines) return;
			this.lines.tick(now);
			for (const [from, { at }] of this.found) if (now - at > FORGET) { this.found.delete(from); this.turn++; }
			if (this.due.length && !this.busy) {
				this.busy = true;
				this.check(this.due.shift()).catch((error) => console.error(error)).finally(() => { this.busy = false; });
			}
		}

		hear(event) {
			if (!isKey(event.pubkey) || event.kind !== KIND_LIST || typeof event.content !== 'string' || event.content.length > 400 || typeof event.sig !== 'string'
				|| !Array.isArray(event.tags) || !event.tags.some((tag) => tag?.[0] === 't' && tag[1] === this.topic)
				|| !Number.isSafeInteger(event.created_at) || Math.abs(Date.now() / 1000 - event.created_at) > STALE) return;
			if (event.created_at <= this.last.get(event.pubkey)) return; // la même par un autre relais, ou une vieille
			if (this.due.length < CROWD * 2 && !this.due.some((one) => one.sig === event.sig && one.pubkey === event.pubkey && one.created_at === event.created_at)) this.due.push(event);
		}

		/** La signature coûte quelques millisecondes : une par image. */
		async check(event) {
			let card;
			try { card = JSON.parse(event.content); } catch { return; }
			if (!isFlat(card) || !await verify(event.pubkey, await digestOf(event), event.sig)) return;
			if (event.created_at <= this.last.get(event.pubkey)) return;
			this.last.delete(event.pubkey);
			this.last.set(event.pubkey, event.created_at);
			if (this.last.size > CROWD * 10) this.last.delete(this.last.keys().next().value);
			const known = this.found.get(event.pubkey);
			if (card.gone) {
				if (this.found.delete(event.pubkey)) this.turn++;
				return;
			}
			const right = CODE.test(card.code) && Number.isInteger(card.seats) && card.seats >= 2 && card.seats <= SEATS && Number.isInteger(card.players) && card.players >= 1 && card.players < card.seats;
			if (!right || (!known && this.found.size >= CROWD) || [...this.found].some(([from, one]) => from !== event.pubkey && one.card.code === card.code)) return;
			this.found.set(event.pubkey, { card, said: event.content, at: Date.now() });
			if (known?.said !== event.content) this.turn++;
		}

		/** Un relais répond, et chacun a eu le temps de s'annoncer : une liste vide veut dire « personne ». */
		reached() { return Boolean(this.lines?.reached) && Date.now() - this.lines.reached > SHOW + 500; }
		read() { return JSON.stringify([...this.found.values()].map((one) => one.card)); }
		close() { this.ended = true; this.lines?.close(); }
	}

	const open_ = new Set();
	/** La page se ferme ou se recharge : ses salons quittent la liste avec elle. */
	const vanish = () => { for (const one of open_) if (one.ended) open_.delete(one); else one.hush(); };
	globalThis.addEventListener?.('pagehide', vanish);

	globalThis.jeu_rendezvous = {
		/** `list` : adresses des relais, en JSON. Rien si le navigateur ne sait pas chiffrer (page sans HTTPS). */
		open: (list) => {
			if (!subtle) return null;
			for (const one of open_) if (one.ended) open_.delete(one);
			const made = new Meeting(JSON.parse(list));
			open_.add(made);
			return made;
		},
		vanish,
		/** La liste des salons publics de cette version. */
		look: (list, edition) => (subtle ? new Square(JSON.parse(list), edition) : null),
		sign, verify, identity, bytesOf, hex, square, // pour check_relays.mjs
	};
})();
