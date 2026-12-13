// Browser-side single-click Open Cube SAT Minesweeper generator + verifier.
// Produces verified 37x42 boards starting 100% covered with (0, 0) highlighted.
(() => {
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function pick(rng, arr) {
    return arr[Math.floor(rng() * arr.length)];
  }

  function buildRawBoard(opts) {
    const { c0U, m4, m5, m6, m7, rev5, rev7, sInit } = opts;
    const dyN = 7, dyS = 13, dxW = 7, dxE = 10;
    const padN = 8, padS = 8, padW = 12, padE = 12;
    const H = padN + dyN + dyS + 1 + padS; // 37
    const W = padW + dxW + dxE + 1 + padE; // 42
    const rTop = padN, r0 = padN + dyN, rBot = r0 + dyS;
    const cLeft = padW, c0 = padW + dxW, cRight = c0 + dxE;

    // Cell values: "." | "M" | { v: 0..7, s: 0|1 }
    const g = Array.from({ length: H }, () => Array(W).fill("."));

    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) {
        throw new Error(`OOB (${r},${c})`);
      }
      const cur = g[r][c];
      if (cur !== ".") {
        const same =
          cur === val ||
          (typeof cur === "object" &&
            typeof val === "object" &&
            cur.v === val.v &&
            cur.s === val.s);
        if (!same) throw new Error(`Collision at (${r},${c})`);
      }
      g[r][c] = val;
    }

    function placeWire(r, c, dr, dc, blocks, v, s) {
      const pr = -dc, pc = dr;
      let er = r, ec = c, es = s;
      for (let bi = 0; bi < blocks.length; bi++) {
        if (bi > 0) {
          r += dr;
          c += dc;
          s = 1 - s;
        }
        const b = blocks[bi];
        if (b === "P") {
          put(r, c, { v, s });
          r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s });
          er = r; ec = c; es = s;
          r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s });
          put(r + pr, c + pc, "M");
          put(r - pr, c - pc, "M");
          er = r; ec = c; es = s;
          r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }

    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }

    const gates = [
      [r0, c0, c0U],
      [rTop, cRight, [1, -1]],
      [rBot, cRight, [-1, -1]],
      [rBot, cLeft, [-1, 1]],
      [rTop, cLeft, [1, 1]],
    ];
    for (const [gr, gc, [ur, uc]] of gates) {
      for (const dr of [-1, 1]) {
        for (const dc of [-1, 1]) {
          if (dr !== ur || dc !== uc) {
            put(gr + dr, gc + dc, "M");
          }
        }
      }
    }

    function placeInnerSplitterStraight(v, dirIdx, sC0, leftBlocks, rightBlocks) {
      const dirs = [[-1, 0], [0, 1], [1, 0], [0, -1]];
      const [dr, dc] = dirs[dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const stemDist = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (d, p, val) => put(r0 + d * dr + p * rdr, c0 + d * dc + p * rdc, val);

      ps(stemDist, -1, "M");
      ps(stemDist, 0, "M");
      ps(stemDist, 1, "M");
      ps(stemDist + 1, -1, "M");
      ps(stemDist + 1, 1, "M");

      if (stemDist === 7) {
        ps(1, 0, { v, s: sC0 });
        ps(2, 0, { v, s: 1 - sC0 });
        ps(4, 0, { v, s: sC0 });
        ps(5, 0, { v, s: 1 - sC0 });
        ps(6, 0, "M");
      } else if (stemDist === 10) {
        ps(1, 0, { v, s: sC0 });
        ps(2, 0, { v, s: 1 - sC0 });
        ps(4, 0, { v, s: sC0 });
        ps(5, 0, { v, s: 1 - sC0 });
        ps(7, 0, { v, s: sC0 });
        ps(8, 0, { v, s: 1 - sC0 });
        ps(9, 0, "M");
      } else {
        throw new Error(`Unsupported stemDist ${stemDist}`);
      }
      const bs = sC0;
      placeWire(r0 + stemDist * dr + 2 * ldr, c0 + stemDist * dc + 2 * ldc, ldr, ldc, leftBlocks, v, bs);
      placeWire(r0 + stemDist * dr + 2 * rdr, c0 + stemDist * dc + 2 * rdc, rdr, rdc, rightBlocks, v, bs);
    }

    function placeX2StaircaseSplitter(v, sC0) {
      let s = sC0;
      [, , s] = placeWire(r0 + 1, c0, 1, 0, "P", v, s);
      placeTurn(r0 + 3, c0, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 3, c0 + 1, 0, 1, "S", v, 1 - s);
      placeTurn(r0 + 3, c0 + 2, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 4, c0 + 2, 1, 0, "P", v, 1 - s);
      placeTurn(r0 + 6, c0 + 2, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 6, c0 + 3, 0, 1, "S", v, 1 - s);
      placeTurn(r0 + 6, c0 + 4, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 7, c0 + 4, 1, 0, "P", v, 1 - s);
      placeTurn(r0 + 9, c0 + 4, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 9, c0 + 5, 0, 1, "S", v, 1 - s);
      placeTurn(r0 + 9, c0 + 6, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 10, c0 + 6, 1, 0, "P", v, 1 - s);

      const sr = r0 + 13, sc = c0 + 6;
      put(sr - 1, sc, "M");
      put(sr, sc - 1, "M");
      put(sr, sc, "M");
      put(sr, sc + 1, "M");
      put(sr + 1, sc - 1, "M");
      put(sr + 1, sc + 1, "M");

      const bs = 1 - s;
      placeWire(sr, sc + 2, 0, 1, "P", v, bs);
      placeWire(sr, sc - 2, 0, -1, "PPPP", v, bs);
    }

    const outerCfg = [
      [rTop, cLeft, rTop, cRight, -1, 0, 0, 1],
      [rTop, cRight, rBot, cRight, 0, 1, 1, 0],
      [rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ];

    function placeOuterStraight(v, sideIdx, sStart, midBlocks) {
      const [r1, c1, r2, c2, odr, odc, adr, adc] = outerCfg[sideIdx];
      put(r1 + odr, c1 + odc, { v, s: sStart });
      put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
      put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
      const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
      placeTurn(t1r, t1c, odr, odc, adr, adc);
      const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
      placeTurn(t2r, t2c, adr, adc, -odr, -odc);
      const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, midBlocks, v, 1 - sStart);
      if (er + adr !== t2r || ec + adc !== t2c) throw new Error("Outer straight alignment error");
      const s2 = 1 - sm;
      put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
      put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
      put(r2 + odr, c2 + odc, { v, s: s2 });
    }

    function placeOuterStaircase(v, sideIdx, sStart, seg3Blocks, reverse) {
      let [r1, c1, r2, c2, odr, odc, adr, adc] = outerCfg[sideIdx];
      if (reverse) {
        [r1, c1, r2, c2, adr, adc] = [r2, c2, r1, c1, -adr, -adc];
      }
      put(r1 + odr, c1 + odc, { v, s: sStart });
      put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
      put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
      let curR = r1 + 5 * odr, curC = c1 + 5 * odc, curS = sStart;
      placeTurn(curR, curC, odr, odc, adr, adc);
      let er, ec;
      [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
      curR = er + adr; curC = ec + adc;
      placeTurn(curR, curC, adr, adc, odr, odc);
      [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
      curR = er + odr; curC = ec + odc;
      placeTurn(curR, curC, odr, odc, adr, adc);
      [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
      curR = er + adr; curC = ec + adc;
      placeTurn(curR, curC, adr, adc, odr, odc);
      [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
      curR = er + odr; curC = ec + odc;
      placeTurn(curR, curC, odr, odc, adr, adc);
      [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, seg3Blocks, v, 1 - curS);
      const t2r = er + adr, t2c = ec + adc;
      if (t2r !== r2 + 9 * odr || t2c !== c2 + 9 * odc) throw new Error("Staircase T2 alignment error");
      placeTurn(t2r, t2c, adr, adc, -odr, -odc);
      [er, ec] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - curS);
      if (er - odr !== r2 || ec - odc !== c2) throw new Error("Staircase leg2 alignment error");
    }

    placeInnerSplitterStraight(0, 0, sInit[0], "PP", "PPP");
    placeInnerSplitterStraight(1, 1, sInit[1], "PP", "PPPP");
    placeX2StaircaseSplitter(2, sInit[2]);
    placeInnerSplitterStraight(3, 3, sInit[3], "PPPP", "PP");
    placeOuterStraight(4, 0, sInit[4], m4);
    placeOuterStaircase(5, 1, sInit[5], m5, rev5);
    placeOuterStraight(6, 2, sInit[6], m6);
    placeOuterStaircase(7, 3, sInit[7], m7, rev7);

    return { H, W, g, gateCoords: gates.map(([gr, gc]) => [gr, gc]) };
  }

  function applySymmetry(raw, flipH, flipV) {
    const { H, W, g, gateCoords } = raw;
    const mapR = (r) => (flipV ? H - 1 - r : r);
    const mapC = (c) => (flipH ? W - 1 - c : c);
    const ng = Array.from({ length: H }, () => Array(W).fill("."));
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        ng[mapR(r)][mapC(c)] = g[r][c];
      }
    }
    const nGates = gateCoords.map(([gr, gc]) => [mapR(gr), mapC(gc)]);
    return { H, W, g: ng, gateCoords: nGates };
  }

  function verifySingleClickCascade(H, W, g, numbers, mines, startCell) {
    const opened = Array.from({ length: H }, () => Array(W).fill(false));
    const flagged = Array.from({ length: H }, () => Array(W).fill(false));
    let openedCount = 0;
    let flaggedCount = 0;
    const openList = [];

    function openCell(sr, sc) {
      if (opened[sr][sc]) return;
      if (mines[sr][sc] !== 0 || g[sr][sc] !== ".") {
        throw new Error(`Cascade leaked or opened mine at (${sr},${sc})`);
      }
      const q = [[sr, sc]];
      opened[sr][sc] = true;
      openedCount++;
      openList.push([sr, sc]);
      for (let qi = 0; qi < q.length; qi++) {
        const [r, c] = q[qi];
        if (numbers[r][c] === 0) {
          for (let dr = -1; dr <= 1; dr++) {
            for (let dc = -1; dc <= 1; dc++) {
              if (dr === 0 && dc === 0) continue;
              const nr = r + dr, nc = c + dc;
              if (nr >= 0 && nr < H && nc >= 0 && nc < W && !opened[nr][nc] && !flagged[nr][nc]) {
                if (g[nr][nc] !== ".") throw new Error(`0-flood leaked (${nr},${nc})`);
                opened[nr][nc] = true;
                openedCount++;
                openList.push([nr, nc]);
                q.push([nr, nc]);
              }
            }
          }
        }
      }
    }

    openCell(startCell[0], startCell[1]);
    const firstClickOpened = openedCount;

    let changed = true;
    while (changed) {
      changed = false;
      const consMap = new Map();
      for (let oi = 0; oi < openList.length; oi++) {
        const [r, c] = openList[oi];
        const cov = [];
        let fl = 0;
        for (let dr = -1; dr <= 1; dr++) {
          for (let dc = -1; dc <= 1; dc++) {
            if (dr === 0 && dc === 0) continue;
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < H && nc >= 0 && nc < W) {
              if (flagged[nr][nc]) fl++;
              else if (!opened[nr][nc]) cov.push(nr * W + nc);
            }
          }
        }
        if (cov.length === 0) continue;
        const rem = numbers[r][c] - fl;
        if (rem === 0) {
          for (const id of cov) openCell(Math.floor(id / W), id % W);
          changed = true;
        } else if (rem === cov.length) {
          for (const id of cov) {
            const nr = Math.floor(id / W), nc = id % W;
            if (g[nr][nc] !== "M") throw new Error(`Flagged non-wall at (${nr},${nc})`);
            if (!flagged[nr][nc]) {
              flagged[nr][nc] = true;
              flaggedCount++;
            }
          }
          changed = true;
        } else {
          cov.sort((a, b) => a - b);
          const key = cov.join(",");
          consMap.set(key, { cells: cov, rem });
        }
      }
      if (changed) continue;

      let subChanged = true;
      while (subChanged && !changed) {
        subChanged = false;
        const items = Array.from(consMap.values());
        const byCell = new Map();
        for (let i = 0; i < items.length; i++) {
          for (const cell of items[i].cells) {
            let arr = byCell.get(cell);
            if (!arr) { arr = []; byCell.set(cell, arr); }
            arr.push(i);
          }
        }
        const newCons = [];
        for (let i = 0; i < items.length && !changed; i++) {
          const s1 = items[i].cells;
          const r1 = items[i].rem;
          const cand = new Set();
          for (const cell of s1) {
            for (const j of byCell.get(cell)) {
              if (j !== i) cand.add(j);
            }
          }
          const set1 = new Set(s1);
          for (const j of cand) {
            const s2 = items[j].cells;
            const r2 = items[j].rem;
            const set2 = new Set(s2);
            const only2 = [];
            for (const x of s2) if (!set1.has(x)) only2.push(x);
            const only1 = [];
            for (const x of s1) if (!set2.has(x)) only1.push(x);

            if (r2 - r1 === only2.length && (only2.length > 0 || only1.length > 0)) {
              for (const id of only2) {
                const nr = Math.floor(id / W), nc = id % W;
                if (g[nr][nc] !== "M") throw new Error(`1-2 flagged non-wall (${nr},${nc})`);
                if (!flagged[nr][nc]) {
                  flagged[nr][nc] = true;
                  flaggedCount++;
                }
              }
              for (const id of only1) openCell(Math.floor(id / W), id % W);
              changed = true;
              break;
            } else if (only1.length === 0 && only2.length > 0) {
              const key = only2.join(",");
              if (!consMap.has(key)) {
                newCons.push([key, { cells: only2, rem: r2 - r1 }]);
              }
            }
          }
        }
        if (newCons.length > 0 && !changed) {
          for (const [k, v] of newCons) {
            if (!consMap.has(k)) {
              consMap.set(k, v);
              subChanged = true;
            }
          }
        }
      }
    }

    let expectedSafe = 0, expectedM = 0;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (g[r][c] === ".") expectedSafe++;
        else if (g[r][c] === "M") expectedM++;
      }
    }
    if (openedCount !== expectedSafe || flaggedCount !== expectedM) {
      return { ok: false, firstClickOpened, expectedSafe };
    }
    return { ok: true, firstClickOpened, expectedSafe };
  }

  function generateEvilPuzzle(inputSeed) {
    const seed =
      typeof inputSeed === "number" && Number.isFinite(inputSeed)
        ? (inputSeed >>> 0)
        : ((Math.floor(Math.random() * 0xffffffff) ^ Date.now()) >>> 0);
    const rng = mulberry32(seed);

    const c0UChoices = [[-1, -1], [-1, 1], [1, -1]];
    const mHChoices = ["PSPPPP", "PPSPPP", "PPPSPP", "PPPPSP"];
    const mVChoices = ["PSPPP", "PPSPP", "PPPSP"];

    for (let attempt = 0; attempt < 16; attempt++) {
      const opts = {
        c0U: pick(rng, c0UChoices),
        m4: pick(rng, mHChoices),
        m5: pick(rng, mVChoices),
        m6: pick(rng, mHChoices),
        m7: pick(rng, mVChoices),
        rev5: rng() < 0.5,
        rev7: rng() < 0.5,
        sInit: Array.from({ length: 8 }, () => (rng() < 0.5 ? 1 : 0)),
      };
      const flipH = rng() < 0.5;
      const flipV = rng() < 0.5;
      const solIdx = rng() < 0.5 ? 0 : 1;

      const sym = applySymmetry(buildRawBoard(opts), flipH, flipV);
      const { H, W, g, gateCoords } = sym;
      const gateSet = new Set(gateCoords.map(([r, c]) => `${r},${c}`));

      // 1. Symbolic zero-leakage check on all non-gate '.' cells
      let leaked = false;
      for (let r = 0; r < H && !leaked; r++) {
        for (let c = 0; c < W && !leaked; c++) {
          if (g[r][c] === "." && !gateSet.has(`${r},${c}`)) {
            const coeffs = [0, 0, 0, 0, 0, 0, 0, 0];
            for (let dr = -1; dr <= 1; dr++) {
              for (let dc = -1; dc <= 1; dc++) {
                if (dr === 0 && dc === 0) continue;
                const nr = r + dr, nc = c + dc;
                if (nr >= 0 && nr < H && nc >= 0 && nc < W) {
                  const x = g[nr][nc];
                  if (typeof x === "object") coeffs[x.v] += x.s === 1 ? 1 : -1;
                }
              }
            }
            if (coeffs.some((k) => k !== 0)) leaked = true;
          }
        }
      }
      if (leaked) continue;

      // 2. Extract SAT clauses & global mine count equation
      const clauses = gateCoords.map(([gr, gc]) =>
        [[-1, 0], [0, 1], [1, 0], [0, -1]].map(([dr, dc]) => g[gr + dr][gc + dc])
      );
      let totConst = 0;
      const totCoeffs = [0, 0, 0, 0, 0, 0, 0, 0];
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          const x = g[r][c];
          if (x === "M") totConst++;
          else if (typeof x === "object") {
            if (x.s === 1) totCoeffs[x.v]++;
            else { totConst++; totCoeffs[x.v]--; }
          }
        }
      }

      const localSols = [];
      for (let mask = 0; mask < 256; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          let sum = 0;
          const lits = clauses[ci];
          for (let k = 0; k < 4; k++) {
            const bit = (mask >> lits[k].v) & 1;
            if (bit === lits[k].s) sum++;
          }
          if (sum !== 2) { ok = false; break; }
        }
        if (ok) {
          const a = Array.from({ length: 8 }, (_, i) => (mask >> i) & 1);
          localSols.push(a);
        }
      }
      if (localSols.length !== 2) continue;

      const mineCounts = localSols.map((a) => {
        let m = totConst;
        for (let i = 0; i < 8; i++) m += totCoeffs[i] * a[i];
        return m;
      });
      if (mineCounts[0] === mineCounts[1]) continue;

      const sol = localSols[solIdx];
      const targetMines = mineCounts[solIdx];
      const altLocalMines = mineCounts[1 - solIdx];

      // 3. Strict minimality check
      const dropCounts = [];
      let strictlyMinimal = true;
      for (let drop = 0; drop < 5; drop++) {
        let cnt = 0;
        for (let mask = 0; mask < 256; mask++) {
          let m = totConst;
          for (let i = 0; i < 8; i++) m += totCoeffs[i] * ((mask >> i) & 1);
          if (m !== targetMines) continue;
          let ok = true;
          for (let ci = 0; ci < 5; ci++) {
            if (ci === drop) continue;
            let sum = 0;
            const lits = clauses[ci];
            for (let k = 0; k < 4; k++) {
              if (((mask >> lits[k].v) & 1) === lits[k].s) sum++;
            }
            if (sum !== 2) { ok = false; break; }
          }
          if (ok) cnt++;
        }
        if (cnt < 2) { strictlyMinimal = false; break; }
        dropCounts.push(cnt);
      }
      if (!strictlyMinimal) continue;

      // 4. Build concrete mines, numbers, metadata
      const mines = Array.from({ length: H }, () => Array(W).fill(0));
      const insulationMines = [];
      const wireMeta = {};
      let wireCount = 0;
      let wireMines = 0;
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          const x = g[r][c];
          if (x === "M") {
            mines[r][c] = 1;
            insulationMines.push([r, c]);
          } else if (typeof x === "object") {
            const isMine = sol[x.v] === x.s ? 1 : 0;
            mines[r][c] = isMine;
            wireMeta[`${r},${c}`] = { var: x.v, sign: x.s };
            wireCount++;
            if (isMine) wireMines++;
          }
        }
      }

      const numbers = Array.from({ length: H }, (_, r) =>
        Array.from({ length: W }, (_, c) => {
          let sum = 0;
          for (let dr = -1; dr <= 1; dr++) {
            for (let dc = -1; dc <= 1; dc++) {
              if (dr === 0 && dc === 0) continue;
              const nr = r + dr, nc = c + dc;
              if (nr >= 0 && nr < H && nc >= 0 && nc < W) sum += mines[nr][nc];
            }
          }
          return sum;
        })
      );

      // 5. Verify 100% single-click local cascade from (0, 0)
      const startCell = [0, 0];
      const cascade = verifySingleClickCascade(H, W, g, numbers, mines, startCell);
      if (!cascade.ok) continue;

      const gatesOut = gateCoords.map(([gr, gc], i) => {
        const expr =
          clauses[i].map((lit) => (lit.s ? `x${lit.v}` : `¬x${lit.v}`)).join(" + ") + " = 2";
        return { name: `C${i}`, r: gr, c: gc, expr };
      });

      return {
        id: `open-cube-37x42-${seed}`,
        seed,
        title: `Open Cube 2-in-4 SAT — Single-Click #${seed}`,
        rows: H,
        cols: W,
        startCell,
        totalMines: targetMines,
        altLocalMines,
        insulationCount: insulationMines.length,
        wireCount,
        wireMines,
        wireSafe: wireCount - wireMines,
        nonWireSafeCount: cascade.expectedSafe,
        firstClickOpened: cascade.firstClickOpened,
        dropCounts,
        mines,
        numbers,
        initialRevealed: Array.from({ length: H }, () => Array(W).fill(false)),
        insulationMines,
        gates: gatesOut,
        wireMeta,
        satSolution: sol,
        globalConstraint: { const: totConst, coeffs: totCoeffs, target: targetMines },
      };
    }

    throw new Error("Failed to generate a verified single-click puzzle");
  }

  window.generateEvilPuzzle = generateEvilPuzzle;
})();
