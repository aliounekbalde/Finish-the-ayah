// Finish the Ayah — quiz engine (text, difficulty, distractors, recitation matching)
// Works in the browser (window.Engine) and in Node (module.exports) for testing.
(function (root) {
  'use strict';

  // ---------- Arabic normalisation ----------
  const DIAC = /[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u08D3-\u08FF\u0640]/g;
  function norm(s) {
    return String(s)
      .replace(DIAC, '')
      .replace(/[أإآٱ]/g, 'ا')
      .replace(/ى/g, 'ي')
      .replace(/ة/g, 'ه')
      .replace(/ؤ/g, 'و')
      .replace(/ئ/g, 'ي')
      .replace(/ء/g, '')
      .replace(/[^\u0621-\u064A\s]/g, ' ')
      .replace(/\s+/g, ' ')
      .trim();
  }
  const words = s => { const n = norm(s); return n ? n.split(' ') : []; };

  // ---------- similarity ----------
  function bigrams(s) {
    const m = new Map();
    for (let i = 0; i < s.length - 1; i++) { const g = s.substr(i, 2); m.set(g, (m.get(g) || 0) + 1); }
    return m;
  }
  function dice(a, b) {
    if (a === b) return 1;
    if (a.length < 2 || b.length < 2) return 0;
    const A = bigrams(a), B = bigrams(b);
    let inter = 0;
    for (const [g, c] of A) { const d = B.get(g); if (d) inter += Math.min(c, d); }
    return (2 * inter) / (a.length - 1 + b.length - 1);
  }
  function lev(a, b) {
    if (a === b) return 0;
    const n = a.length, m = b.length;
    if (!n) return m; if (!m) return n;
    let prev = new Array(m + 1), cur = new Array(m + 1);
    for (let j = 0; j <= m; j++) prev[j] = j;
    for (let i = 1; i <= n; i++) {
      cur[0] = i;
      const ca = a.charCodeAt(i - 1);
      for (let j = 1; j <= m; j++) {
        cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca === b.charCodeAt(j - 1) ? 0 : 1));
      }
      [prev, cur] = [cur, prev];
    }
    return prev[m];
  }
  const levSim = (a, b) => (!a.length && !b.length) ? 1 : 1 - lev(a, b) / Math.max(a.length, b.length);

  // ---------- data ----------
  let Q = null;          // { chapters, ayahs: [{s,a,U:[],N:[]}], idx: {"s:a": i} }
  function load(data) {
    const ayahs = [], idx = {};
    data.s.forEach((sur, si) => sur.forEach((pair, ai) => {
      const U = pair[0].split('|');
      const I = pair[1].split('|');
      const N = I.map(w => norm(w));
      idx[(si + 1) + ':' + (ai + 1)] = ayahs.length;
      ayahs.push({ s: si + 1, a: ai + 1, U, N });
    }));
    Q = { chapters: data.c, ayahs, idx };
    return Q;
  }
  const at = (s, a) => { const i = Q.idx[s + ':' + a]; return i == null ? null : Q.ayahs[i]; };
  const indexOf = (s, a) => Q.idx[s + ':' + a];

  // fragment helpers (k words)
  const endN = (ay, k) => ay.N.slice(-k).join(' ');
  const endU = (ay, k) => ay.U.slice(-k).join(' ');
  const startN = (ay, k) => ay.N.slice(0, k).join(' ');
  const startU = (ay, k) => ay.U.slice(0, k).join(' ');

  // ---------- settings by difficulty ----------
  const HIDE = { easy: [1, 4], medium: [4, 8], hard: [8, 12] };   // words to finish
  const NEXT = { easy: [2, 4], medium: [4, 8], hard: [8, 12] };   // words of the next ayah (Wasl mode)

  function rnd(rng, lo, hi) { return lo + Math.floor(rng() * (hi - lo + 1)); }
  function shuffle(arr, rng) { for (let i = arr.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1)); [arr[i], arr[j]] = [arr[j], arr[i]]; } return arr; }
  function seeded(seed) { let s = seed >>> 0 || 1; return () => ((s = (s * 1664525 + 1013904223) >>> 0) / 4294967296); }

  // Rank every other ayah's fragment by similarity to `target` (normalised).
  // side: 'end' | 'start'. Returns [{i, sim, n, u}] best first, unique by text, excluding target text.
  // letters + shared whole words (mutashabihat usually share words, not just letters)
  function simOf(n, target, tw) {
    const nw = n.split(' ');
    let shared = 0; for (const w of nw) if (tw.includes(w)) shared++;
    return 0.6 * dice(n, target) + 0.4 * (shared / Math.max(nw.length, tw.length));
  }
  const rivalCache = new Map();
  function rivals(target, k, side, excludeIdx) {
    const key = target + '|' + k + '|' + side + '|' + excludeIdx;
    if (rivalCache.has(key)) return rivalCache.get(key);
    if (rivalCache.size > 400) rivalCache.clear();
    const out = [], seen = new Set([target]);
    const tw = target.split(' ');
    for (let i = 0; i < Q.ayahs.length; i++) {
      if (i === excludeIdx) continue;
      const ay = Q.ayahs[i];
      if (ay.N.length < k) continue;
      const n = side === 'end' ? endN(ay, k) : startN(ay, k);
      if (seen.has(n)) continue;
      seen.add(n);
      const sim = simOf(n, target, tw);
      out.push({ i, sim, n, u: side === 'end' ? endU(ay, k) : startU(ay, k) });
    }
    out.sort((x, y) => y.sim - x.sim);
    rivalCache.set(key, out);
    return out;
  }

  // How "mutashabih" an ending is: similarity of the closest *different* ending elsewhere in the Quran
  // (last 3 words — the part people actually confuse). Uses an index of ending words for speed.
  let endIndex = null;
  function buildEndIndex() {
    endIndex = new Map();
    Q.ayahs.forEach((ay, i) => {
      for (const w of new Set(ay.N.slice(-3).join(' ').split(' '))) {
        if (!endIndex.has(w)) endIndex.set(w, []);
        endIndex.get(w).push(i);
      }
    });
  }
  const scoreCache = new Map();
  function confusability(i) {
    if (scoreCache.has(i)) return scoreCache.get(i);
    if (!endIndex) buildEndIndex();
    const ay = Q.ayahs[i];
    const k = Math.min(3, ay.N.length);
    const target = endN(ay, k), tw = target.split(' ');
    const cands = new Set();
    const lists = [...new Set(tw)].map(w => endIndex.get(w) || []).sort((a, b) => a.length - b.length);
    for (const L of lists) { if (cands.size && L.length > 700) break; for (const j of L) cands.add(j); }
    const sims = [];
    const seen = new Set([target]);
    for (const j of cands) {
      if (j === i) continue;
      const b = Q.ayahs[j]; if (b.N.length < k) continue;
      const n = endN(b, k); if (seen.has(n)) continue; seen.add(n);
      sims.push(simOf(n, target, tw));
    }
    sims.sort((a, b) => b - a);
    const v = (sims[0] || 0) * 0.5 + (sims[1] || 0) * 0.3 + (sims[2] || 0) * 0.2;
    scoreCache.set(i, v);
    return v;
  }

  // Choose distractors for a fragment.
  function pickOptions(target, k, side, excludeIdx, level, rng) {
    const all = rivals(target, k, side, excludeIdx).filter(x => x.sim < 0.995 && x.n.length > 0);
    let band;
    if (level === 'hard') band = all.slice(0, 6);
    else if (level === 'medium') band = all.slice(2, 14);
    else band = all.slice(6, 40);
    // "never obvious": in easy/medium keep the same closing letter (rhyme) where possible
    if (level !== 'hard' && side === 'end') {
      const last = target.slice(-1);
      const same = band.filter(x => x.n.slice(-1) === last);
      if (same.length >= 3) band = same;
    }
    // avoid two distractors that look the same as each other
    const chosen = [];
    for (const c of shuffle(band.slice(), rng)) {
      if (chosen.some(o => dice(o.n, c.n) > 0.92)) continue;
      chosen.push(c);
      if (chosen.length === 3) break;
    }
    for (const c of all) { if (chosen.length === 3) break; if (!chosen.includes(c) && !chosen.some(o => dice(o.n, c.n) > 0.92)) chosen.push(c); }
    if (level === 'hard') chosen.sort((a, b) => b.sim - a.sim);
    return chosen.map(c => ({ u: c.u, n: c.n, ref: Q.ayahs[c.i].s + ':' + Q.ayahs[c.i].a }));
  }

  // ---------- build a quiz ----------
  // cfg: {from:[s,a], to:[s,a], mode:'standard'|'wasl', blocks:[{n, level}], order, seed, prefer:[ "s:a", ...] }
  // Each block is built in turn (e.g. 4 easy warm-up, 4 hard, 4 easy); an ayah is never asked twice.
  function build(cfg) {
    const rng = seeded(cfg.seed || Date.now());
    let lo = indexOf(cfg.from[0], cfg.from[1]), hi = indexOf(cfg.to[0], cfg.to[1]);
    if (lo == null || hi == null) throw new Error('Range not found');
    if (lo > hi) [lo, hi] = [hi, lo];
    const blocks = cfg.blocks || [{ n: cfg.count || 10, level: cfg.level || 'medium' }];
    const used = new Set();
    // ayahs you missed before (inside the range) come back first, spread over the quiz
    const prefer = new Set((cfg.prefer || []).map(r => { const [s, a] = r.split(':'); return indexOf(+s, +a); }).filter(i => i != null && i >= lo && i <= hi));
    let preferLeft = Math.ceil(blocks.reduce((t, b) => t + b.n, 0) * 0.35);
    const out = [];
    for (const blk of blocks) {
      const qs = buildBlock(cfg, blk.level, blk.n, lo, hi, used, prefer, () => preferLeft > 0 ? (preferLeft--, true) : false, rng);
      qs.forEach(q => { q.level = blk.level; });
      out.push(...(cfg.order === 'mushaf' && blocks.length === 1 ? qs.sort((x, y) => indexOf(x.s, x.a) - indexOf(y.s, y.a)) : qs));
    }
    if (!out.length) throw new Error('No ayahs in that range can be asked');
    return out;
  }

  function buildBlock(cfg, level, count, lo, hi, used, prefer, takePrefer, rng) {
    const [h0, h1] = HIDE[level];
    const pool = [];
    for (let i = lo; i <= hi; i++) {
      if (used.has(i)) continue;
      const ay = Q.ayahs[i];
      const prev = Q.ayahs[i - 1] && Q.ayahs[i - 1].s === ay.s ? Q.ayahs[i - 1] : null;
      if (ay.N.length < 2 && !prev) continue;
      const next = Q.ayahs[i + 1] && Q.ayahs[i + 1].s === ay.s ? Q.ayahs[i + 1] : null;
      if (cfg.mode === 'wasl' && !next) continue;
      let k = rnd(rng, h0, h1);
      k = Math.max(1, Math.min(k, ay.N.length - (prev ? 0 : 1), ay.N.length));
      if (k >= ay.N.length && !prev) k = ay.N.length - 1;
      pool.push({ i, k, score: confusability(i) });
    }
    if (!pool.length) return [];
    const ranked = pool.slice().sort((a, b) => a.score - b.score);
    const n = ranked.length;
    let band;
    if (level === 'easy') band = ranked.slice(0, Math.ceil(n * 0.45));
    else if (level === 'medium') band = ranked.slice(Math.floor(n * 0.25), Math.ceil(n * 0.8));
    else band = ranked.slice(Math.floor(n * 0.6));
    count = Math.min(count, n);
    if (band.length < count) {
      const extra = level === 'easy' ? ranked : ranked.slice().reverse();
      for (const p of extra) { if (band.length >= count) break; if (!band.includes(p)) band.push(p); }
    }
    let picks = [];
    for (const p of shuffle(pool.filter(p => prefer.has(p.i)), rng)) { if (picks.length >= count) break; if (takePrefer()) picks.push(p); else break; }
    for (const p of shuffle(band.slice(), rng)) { if (picks.length >= count) break; if (!picks.includes(p)) picks.push(p); }
    picks = shuffle(picks, rng);
    picks.forEach(p => used.add(p.i));
    return picks.map(p => makeQ(cfg, level, p, rng));
  }

  function makeQ(cfg, level, p, rng) {
    const ay = Q.ayahs[p.i];
    const prev = Q.ayahs[p.i - 1] && Q.ayahs[p.i - 1].s === ay.s ? Q.ayahs[p.i - 1] : null;
    const shownCount = ay.U.length - p.k;
    const q = {
      s: ay.s, a: ay.a, k: p.k, words: ay.U.length,
      prevU: prev && (shownCount < 4) ? prev.U.join(' ') : null,
      prevA: prev ? prev.a : null,
      shownU: ay.U.slice(0, shownCount).join(' '),
      answerU: endU(ay, p.k), answerN: endN(ay, p.k), steps: [],
    };
    const riv = (target, k, side, ex) => rivals(target, k, side, ex).filter(x => x.sim < 0.995).slice(0, 4)
      .map(x => ({ n: x.n, ref: Q.ayahs[x.i].s + ':' + Q.ayahs[x.i].a }));
    q.steps.push({
      kind: 'end', s: ay.s, a: ay.a, answerU: q.answerU, answerN: q.answerN, blankWord: shownCount + 1,
      distractors: pickOptions(q.answerN, p.k, 'end', p.i, level, rng),
      rivals: riv(q.answerN, p.k, 'end', p.i),
    });
    if (cfg.mode === 'wasl') {
      const nx = Q.ayahs[p.i + 1];
      const [m0, m1] = NEXT[level];
      const m = Math.max(1, Math.min(rnd(rng, m0, m1), nx.N.length));
      const aN = startN(nx, m);
      q.steps.push({
        kind: 'next', s: nx.s, a: nx.a, m, blankWord: 1,
        answerU: startU(nx, m), answerN: aN, restU: nx.U.slice(m).join(' '),
        distractors: pickOptions(aN, m, 'start', p.i + 1, level, rng),
        rivals: riv(aN, m, 'start', p.i + 1),
      });
    }
    for (const st of q.steps) {
      const opts = [{ u: st.answerU, n: st.answerN, ok: true }].concat(st.distractors.map(d => ({ u: d.u, n: d.n, ok: false, ref: d.ref })));
      st.options = shuffle(opts, rng);
    }
    return q;
  }

  // compare two ayahs on the part that was asked (last k words, or first k for an opening):
  // each word is 'ctx' (outside that part), 'same' or 'diff'
  function diffAyahs(r1, r2, k, side) {
    const [s1, a1] = r1.split(':').map(Number), [s2, a2] = r2.split(':').map(Number);
    const A = at(s1, a1), B = at(s2, a2);
    const part = ay => { const n = ay.N.length, kk = Math.min(k || n, n); return side === 'start' ? [0, kk] : [n - kk, n]; };
    const [pa0, pa1] = part(A), [pb0, pb1] = part(B);
    const a = A.N.slice(pa0, pa1), b = B.N.slice(pb0, pb1), n = a.length, m = b.length;
    const dp = Array.from({ length: n + 1 }, () => new Array(m + 1).fill(0));
    for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--)
      dp[i][j] = a[i] === b[j] ? 1 + dp[i + 1][j + 1] : Math.max(dp[i + 1][j], dp[i][j + 1]);
    const sa = new Array(n).fill(false), sb = new Array(m).fill(false);
    let i = 0, j = 0;
    while (i < n && j < m) {
      if (a[i] === b[j]) { sa[i] = sb[j] = true; i++; j++; }
      else if (dp[i + 1][j] >= dp[i][j + 1]) i++; else j++;
    }
    const tag = (ay, p0, p1, same) => ay.U.map((w, x) => x < p0 || x >= p1 ? 'ctx' : same[x - p0] ? 'same' : 'diff');
    return [{ ref: r1, U: A.U, st: tag(A, pa0, pa1, sa) }, { ref: r2, U: B.U, st: tag(B, pb0, pb1, sb) }];
  }

  // ---------- recitation matching ----------
  // best similarity of `target` (normalised phrase) to any stretch of the transcript
  function bestWindow(tw, target) {
    const tl = target.split(' ').length;
    let best = 0, at = [0, 0];
    if (!tw.length) return { sim: 0, at };
    for (let L = Math.max(1, tl - 2); L <= tl + 2; L++) {
      for (let s = 0; s + L <= tw.length || (s === 0 && L > tw.length); s++) {
        const seg = tw.slice(s, s + L).join(' ');
        const sim = levSim(seg.replace(/ /g, ''), target.replace(/ /g, ''));
        if (sim > best) { best = sim; at = [s, s + L]; }
        if (s + L > tw.length) break;
      }
    }
    return { sim: best, at };
  }
  // word-by-word marks for the target words (true = heard)
  function wordMarks(tw, target) {
    const T = target.split(' ');
    const n = T.length, m = tw.length;
    const eq = (a, b) => a === b || levSim(a, b) >= 0.67;
    const dp = Array.from({ length: n + 1 }, () => new Array(m + 1).fill(0));
    for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--)
      dp[i][j] = eq(T[i], tw[j]) ? 1 + dp[i + 1][j + 1] : Math.max(dp[i + 1][j], dp[i][j + 1]);
    const marks = new Array(n).fill(false);
    let i = 0, j = 0;
    while (i < n && j < m) {
      if (eq(T[i], tw[j]) && dp[i][j] === 1 + dp[i + 1][j + 1]) { marks[i] = true; i++; j++; }
      else if (dp[i + 1][j] >= dp[i][j + 1]) i++; else j++;
    }
    return marks;
  }
  // transcripts: array of strings (alternatives); target: normalised phrase; rivalList: normalised phrases
  // threshold: 0.65 lenient / 0.75 normal / 0.85 strict
  // the article "ال" is often added or dropped by speech engines: compare without it
  const deAl = p => p.split(' ').map(w => w.length > 3 && w.startsWith('ال') ? w.slice(2) : w).join(' ');
  // lenient: ignore "ال" (speech engines often add/drop it, but e.g. غفور رحيم vs الغفور الرحيم is a real difference)
  function judge(transcripts, target0, rivalList0, threshold, lenient) {
    const f = lenient ? deAl : (x => x);
    const target = f(target0);
    // a "rival" that is the same words plus more (or fewer) whole words is not a different ending
    const over = (a, b) => a.endsWith(' ' + b) || a.startsWith(b + ' ') || a.includes(' ' + b + ' ');
    const refOf = {}; (rivalList0 || []).forEach(r => { if (typeof r === 'object') refOf[f(r.n)] = r.ref; });
    const rivalList = [...new Set((rivalList0 || []).map(r => f(typeof r === 'object' ? r.n : r)))]
      .filter(r => r !== target && !over(r, target) && !over(target, r));
    let best = null;
    for (const t of transcripts) {
      const tw = words(t).map(w => f(w));
      const own = bestWindow(tw, target);
      let rival = { sim: 0, n: null };
      for (const r of rivalList) {
        const w = bestWindow(tw, r);
        if (w.sim > rival.sim) rival = { sim: w.sim, n: r };
      }
      const cand = { own: own.sim, rival: rival.sim, rivalN: rival.n, tw };
      if (!best || cand.own - Math.max(0, cand.rival - cand.own) > best.own - Math.max(0, best.rival - best.own)) best = cand;
    }
    if (!best) return { ok: false, sim: 0, marks: target.split(' ').map(() => false) };
    // must clearly sound like this ending, and more like it than like any look-alike
    const ok = best.own >= threshold && (best.own > best.rival || best.own >= 0.99);
    return {
      ok, sim: best.own, rival: best.rival, confusedWith: !ok && best.rival > best.own ? best.rivalN : null,
      confusedRef: !ok && best.rival > best.own ? refOf[best.rivalN] || null : null,
      marks: wordMarks(best.tw, target),
      heard: best.tw.join(' '),
    };
  }

  const api = { load, norm, words, dice, levSim, at, build, judge, rivals, diffAyahs, HIDE, NEXT, get data() { return Q; } };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.Engine = api;
})(typeof window !== 'undefined' ? window : globalThis);
