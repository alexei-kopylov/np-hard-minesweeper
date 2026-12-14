// Two-stage Random SAT -> Single-Click Minesweeper Compiler & Verifier.
//
// Stage 1 (generateRandomSAT / generateRandomSAT5Var):
//   Samples a random planar exact-cardinality SAT formula over:
//     - 4-var gate circuit ("4"): 6..8 variables, 5 clauses (1-in-3..3-in-4)
//     - 5-var gate circuit ("5"): 8..9 variables, 5 clauses where C0 and C1 are
//       BOTH 5-variable single-cell gates (1-in-5..4-in-5) linked by a diagonal
//       9th wire x8 across the NE quadrant!
//   All clauses enforce 1 <= k <= d-1 (no trivial 0-in-n / n-in-n gates) and
//   strict minimality (dropping any gate yields >= 2 solutions).
//   Difficulty filters:
//     - "normal": no pairwise/lookahead filter (fast, varied warmup puzzles)
//     - "hard":   0 variables forced by pairwise 2-clause deduction
//     - "evil":   0 pairwise-forced AND 0 forced by 1-variable lookahead (depth-2)
//
// Stage 2 (buildBoardFromSAT / build5VarBoardFromSAT + verifySingleClickCascade):
//   Compiles the generated SAT formula directly into a 100%-covered, landscape,
//   single-click-solvable Minesweeper board with (0, 0) highlighted, then
//   verifies 0 leaks and 100% single-click cascade opening.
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

  function combinations(arr, r) {
    const out = [];
    const cur = [];
    function rec(start) {
      if (cur.length === r) {
        out.push(cur.slice());
        return;
      }
      for (let i = start; i <= arr.length - (r - cur.length); i++) {
        cur.push(arr[i]);
        rec(i + 1);
        cur.pop();
      }
    }
    rec(0);
    return out;
  }

  function cnfForClause(k, lits) {
    const d = lits.length;
    const cnf = [];
    for (const sub of combinations(lits, k + 1)) {
      cnf.push(sub.map((lit) => ({ v: lit.v, want: 1 - lit.s })));
    }
    for (const sub of combinations(lits, d - k + 1)) {
      cnf.push(sub.map((lit) => ({ v: lit.v, want: lit.s })));
    }
    return cnf;
  }

  function runUnitProp(cnf, initMap) {
    const a = new Map(initMap);
    let changed = true;
    while (changed) {
      changed = false;
      for (let i = 0; i < cnf.length; i++) {
        const cl = cnf[i];
        let sat = false;
        let un = null;
        let unCount = 0;
        for (let j = 0; j < cl.length; j++) {
          const { v, want } = cl[j];
          if (a.has(v)) {
            if (a.get(v) === want) { sat = true; break; }
          } else {
            un = cl[j];
            unCount++;
          }
        }
        if (sat) continue;
        if (unCount === 0) return null; // contradiction
        if (unCount === 1) {
          a.set(un.v, un.want);
          changed = true;
        }
      }
    }
    return a;
  }

  function countPairwiseForced(clauses) {
    const forced = new Set();
    for (let a = 0; a < clauses.length; a++) {
      for (let b = a + 1; b < clauses.length; b++) {
        const pairVars = Array.from(
          new Set([...clauses[a].lits, ...clauses[b].lits].map((l) => l.v))
        );
        const N = pairVars.length;
        const varIdx = new Map(pairVars.map((v, idx) => [v, idx]));
        const seenMask = new Uint8Array(N); // bit 0: saw 0, bit 1: saw 1
        const litsA = clauses[a].lits;
        const litsB = clauses[b].lits;
        const kA = clauses[a].k;
        const kB = clauses[b].k;
        const total = 1 << N;
        for (let mask = 0; mask < total; mask++) {
          let sA = 0;
          for (let i = 0; i < litsA.length; i++) {
            if (((mask >> varIdx.get(litsA[i].v)) & 1) === litsA[i].s) sA++;
          }
          if (sA !== kA) continue;
          let sB = 0;
          for (let i = 0; i < litsB.length; i++) {
            if (((mask >> varIdx.get(litsB[i].v)) & 1) === litsB[i].s) sB++;
          }
          if (sB !== kB) continue;
          for (let i = 0; i < N; i++) {
            seenMask[i] |= 1 << ((mask >> i) & 1);
          }
        }
        for (let i = 0; i < N; i++) {
          if (seenMask[i] === 1 || seenMask[i] === 2) {
            forced.add(pairVars[i]);
          }
        }
      }
    }
    return forced.size;
  }

  // Subsets of outer edges {4,5,6,7} keeping every outer gate degree >= 3
  const VALID_OUTER_SETS = [
    [4, 5, 6, 7],
    [4, 5, 6], [4, 5, 7], [4, 6, 7], [5, 6, 7],
    [4, 6], [5, 7],
  ];

  // =========================================================================
  // STAGE 1: Random Nontrivial SAT Problem Generator
  // =========================================================================
  function generateRandomSAT(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const preferredLocalSols =
      diff === "evil" ? 2 : diff === "hard" ? (rng() < 0.45 ? 2 : 1) : (rng() < 0.35 ? 2 : 1);

    for (let tries = 0; tries < 25000; tries++) {
      const targetLocalSols = diff === "evil" ? 2 : tries < 5000 ? preferredLocalSols : null;
      const activeOuter =
        diff === "evil" && tries < 6000 ? [4, 5, 6, 7] : pick(rng, VALID_OUTER_SETS);
      const activeOuterSet = new Set(activeOuter);
      const activeVars = [0, 1, 2, 3, ...activeOuter];
      const nVars = activeVars.length;

      const st2 = rng() < 0.5 ? 1 : 0;
      const sInit = Array.from({ length: 8 }, () => (rng() < 0.5 ? 1 : 0));
      const oFlip = {};
      for (const v of activeOuter) {
        oFlip[v] = rng() < 0.5 ? 1 : 0;
      }

      // Build the 5 clause literal lists (signs reflect planar wire parities)
      const c0Lits = [0, 1, 2, 3].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [{ v: 0, s: sInit[0] ^ 1 }, { v: 1, s: sInit[1] ^ 1 }];
      const c2Lits = [{ v: 1, s: sInit[1] ^ 1 }, { v: 2, s: sInit[2] ^ 1 ^ st2 }];
      const c3Lits = [{ v: 2, s: sInit[2] ^ 1 ^ st2 }, { v: 3, s: sInit[3] ^ 1 }];
      const c4Lits = [{ v: 3, s: sInit[3] ^ 1 }, { v: 0, s: sInit[0] ^ 1 }];

      if (activeOuterSet.has(4)) {
        c4Lits.push({ v: 4, s: sInit[4] });
        c1Lits.push({ v: 4, s: sInit[4] ^ oFlip[4] });
      }
      if (activeOuterSet.has(5)) {
        c1Lits.push({ v: 5, s: sInit[5] });
        c2Lits.push({ v: 5, s: sInit[5] ^ oFlip[5] });
      }
      if (activeOuterSet.has(6)) {
        c2Lits.push({ v: 6, s: sInit[6] });
        c3Lits.push({ v: 6, s: sInit[6] ^ oFlip[6] });
      }
      if (activeOuterSet.has(7)) {
        c3Lits.push({ v: 7, s: sInit[7] });
        c4Lits.push({ v: 7, s: sInit[7] ^ oFlip[7] });
      }

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const k4Pool =
        diff === "evil"
          ? [2]
          : targetLocalSols === 2
          ? [1, 2, 2, 2, 3]
          : [1, 2, 3];
      const ks = gateLits.map((lits) =>
        lits.length === 4 ? pick(rng, k4Pool) : pick(rng, [1, 2])
      );
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      // Predict exact wire mine-count weights totW[v] for Stage 2 compilation
      const wireWeights = [0, 0, 0, 0, 0, 0, 0, 0];
      if (st2 === 1) wireWeights[2] = sInit[2] === 1 ? 1 : -1;
      for (const v of activeOuter) {
        if (oFlip[v] === 0) wireWeights[v] = sInit[v] === 1 ? 1 : -1;
      }

      // Enumerate all 2^nVars assignments
      const sols = [];
      const totalMasks = 1 << nVars;
      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            const idx = activeVars.indexOf(lits[j].v);
            if (((mask >> idx) & 1) === lits[j].s) sum++;
          }
          if (sum !== k) { ok = false; break; }
        }
        if (ok) {
          const a = {};
          for (let i = 0; i < nVars; i++) a[activeVars[i]] = (mask >> i) & 1;
          sols.push(a);
          if (sols.length > 2) break;
        }
      }
      if (targetLocalSols !== null) {
        if (sols.length !== targetLocalSols) continue;
      } else if (sols.length !== 1 && sols.length !== 2) {
        continue;
      }

      // If 2 local SAT solutions, verify global mine count separates them!
      const solIdx = sols.length === 2 ? (rng() < 0.5 ? 0 : 1) : 0;
      const chosenSol = sols[solIdx];
      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;
      const targetWeight = weightOf(chosenSol);

      // Verify strict minimality (dropping any single clause yields >= 2 solutions)
      const dropCounts = [];
      let minimal = true;
      for (let drop = 0; drop < 5; drop++) {
        let cnt = 0;
        for (let mask = 0; mask < totalMasks; mask++) {
          if (sols.length === 2) {
            let w = 0;
            for (let i = 0; i < nVars; i++) w += wireWeights[activeVars[i]] * ((mask >> i) & 1);
            if (w !== targetWeight) continue;
          }
          let ok = true;
          for (let ci = 0; ci < 5; ci++) {
            if (ci === drop) continue;
            const { k, lits } = clauses[ci];
            let sum = 0;
            for (let j = 0; j < lits.length; j++) {
              const idx = activeVars.indexOf(lits[j].v);
              if (((mask >> idx) & 1) === lits[j].s) sum++;
            }
            if (sum !== k) { ok = false; break; }
          }
          if (ok) cnt++;
        }
        if (cnt < 2) { minimal = false; break; }
        dropCounts.push(cnt);
      }
      if (!minimal) continue;

      // Apply hardness filters ONLY for Hard and Evil difficulties!
      // (Note: 1 <= k <= d-1 already guarantees 0 CNF unit-propagation clauses.)
      const pairwiseForced = countPairwiseForced(clauses);
      if ((diff === "hard" || diff === "evil") && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        const r0 = runUnitProp(cnf, new Map([[v, 0]]));
        const r1 = runUnitProp(cnf, new Map([[v, 1]]));
        if (r0 === null || r1 === null) lookahead1Forced++;
      }
      if (diff === "evil" && lookahead1Forced > 0) continue;

      return {
        circuitKind: "4var",
        numVars: 8,
        difficulty: diff,
        activeOuter,
        activeVars,
        st2,
        sInit,
        oFlip,
        ks,
        clauses,
        sols,
        solIdx,
        chosenSol,
        dropCounts,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} random SAT formula`);
  }

  // Valid outer subsets for the 5-variable-gate circuit: x4 & x5 stay active
  // (enabling exterior-U on 5-var gate C1), and at least one of x6, x7 is active
  // so C3 always has degree >= 3.
  const VALID_OUTER_SETS_5VAR = [
    [4, 5, 6, 7],
    [4, 5, 6],
    [4, 5, 7],
  ];

  function generateRandomSAT5Var(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const preferredLocalSols =
      diff === "evil" ? 2 : diff === "hard" ? (rng() < 0.45 ? 2 : 1) : (rng() < 0.4 ? 2 : 1);

    for (let tries = 0; tries < 25000; tries++) {
      const targetLocalSols = diff === "evil" ? 2 : tries < 6000 ? preferredLocalSols : null;
      const activeOuter =
        diff === "evil" && tries < 6000 ? [4, 5, 6, 7] : pick(rng, VALID_OUTER_SETS_5VAR);
      const activeOuterSet = new Set(activeOuter);
      const activeVars = [0, 1, 2, 3, ...activeOuter, 8];
      const nVars = activeVars.length;

      // st2=0 gives Pure SAT (1 local sol) on compact 34x41..38x41 boards;
      // st2=1 adds the SE x2 staircase enabling Global-Count (2 local sols) and Evil depth-2!
      const st2 =
        diff === "evil"
          ? 1
          : targetLocalSols === 1
          ? 0
          : targetLocalSols === 2
          ? 1
          : rng() < 0.5
          ? 1
          : 0;
      const sInit = Array.from({ length: 9 }, () => (rng() < 0.5 ? 1 : 0));
      const oFlip = { 4: 0, 5: 0 };
      if (activeOuterSet.has(6)) oFlip[6] = rng() < 0.5 ? 1 : 0;
      if (activeOuterSet.has(7)) oFlip[7] = rng() < 0.5 ? 1 : 0;

      // C0 and C1 are BOTH 5-variable single-cell gates linked by diagonal wire x8 (o8 = 1)
      const c0Lits = [0, 1, 2, 3, 8].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 5, s: sInit[5] },
        { v: 8, s: sInit[8] ^ 1 },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 ^ st2 },
        { v: 5, s: sInit[5] },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 ^ st2 },
        { v: 3, s: sInit[3] ^ 1 },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 4, s: sInit[4] },
      ];
      if (activeOuterSet.has(6)) {
        c2Lits.push({ v: 6, s: sInit[6] });
        c3Lits.push({ v: 6, s: sInit[6] ^ oFlip[6] });
      }
      if (activeOuterSet.has(7)) {
        c3Lits.push({ v: 7, s: sInit[7] });
        c4Lits.push({ v: 7, s: sInit[7] ^ oFlip[7] });
      }

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const k5Pool = diff === "evil" ? [2, 3] : [1, 2, 3, 4];
      const k4Pool =
        diff === "evil" ? [2] : targetLocalSols === 2 ? [1, 2, 2, 2, 3] : [1, 2, 3];
      const ks = gateLits.map((lits) =>
        lits.length === 5
          ? pick(rng, k5Pool)
          : lits.length === 4
          ? pick(rng, k4Pool)
          : pick(rng, [1, 2])
      );
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const wireWeights = [0, 0, 0, 0, 0, 0, 0, 0, 0];
      if (st2 === 1) wireWeights[2] = sInit[2] === 1 ? 1 : -1;
      for (const v of activeOuter) {
        if (oFlip[v] === 0) wireWeights[v] = sInit[v] === 1 ? 1 : -1;
      }

      const sols = [];
      const totalMasks = 1 << nVars;
      const varPos = new Int8Array(9).fill(-1);
      for (let i = 0; i < nVars; i++) varPos[activeVars[i]] = i;

      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            if (((mask >> varPos[lits[j].v]) & 1) === lits[j].s) sum++;
          }
          if (sum !== k) { ok = false; break; }
        }
        if (ok) {
          const a = {};
          for (let i = 0; i < nVars; i++) a[activeVars[i]] = (mask >> i) & 1;
          sols.push(a);
          if (sols.length > 2) break;
        }
      }
      if (targetLocalSols !== null) {
        if (sols.length !== targetLocalSols) continue;
      } else if (sols.length !== 1 && sols.length !== 2) {
        continue;
      }

      const solIdx = sols.length === 2 ? (rng() < 0.5 ? 0 : 1) : 0;
      const chosenSol = sols[solIdx];
      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;
      const targetWeight = weightOf(chosenSol);

      const dropCounts = [];
      let minimal = true;
      for (let drop = 0; drop < 5; drop++) {
        let cnt = 0;
        for (let mask = 0; mask < totalMasks; mask++) {
          if (sols.length === 2) {
            let w = 0;
            for (let i = 0; i < nVars; i++) w += wireWeights[activeVars[i]] * ((mask >> i) & 1);
            if (w !== targetWeight) continue;
          }
          let ok = true;
          for (let ci = 0; ci < 5; ci++) {
            if (ci === drop) continue;
            const { k, lits } = clauses[ci];
            let sum = 0;
            for (let j = 0; j < lits.length; j++) {
              if (((mask >> varPos[lits[j].v]) & 1) === lits[j].s) sum++;
            }
            if (sum !== k) { ok = false; break; }
          }
          if (ok) cnt++;
        }
        if (cnt < 2) { minimal = false; break; }
        dropCounts.push(cnt);
      }
      if (!minimal) continue;

      const pairwiseForced = countPairwiseForced(clauses);
      if ((diff === "hard" || diff === "evil") && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        const r0 = runUnitProp(cnf, new Map([[v, 0]]));
        const r1 = runUnitProp(cnf, new Map([[v, 1]]));
        if (r0 === null || r1 === null) lookahead1Forced++;
      }
      if (diff === "evil" && lookahead1Forced > 0) continue;

      return {
        circuitKind: "5var",
        numVars: 9,
        difficulty: diff,
        activeOuter,
        activeVars,
        st2,
        sInit,
        oFlip,
        ks,
        clauses,
        sols,
        solIdx,
        chosenSol,
        dropCounts,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} 5-variable-gate random SAT formula`);
  }

  // =========================================================================
  // STAGE 2: Planar Single-Click Minesweeper Compiler + Verifier
  // =========================================================================
  function blocks1Mod3(L) {
    const p = (L - 1) / 3;
    const out = [];
    for (let i = 1; i < p; i++) {
      out.push("P".repeat(i) + "S" + "P".repeat(p - i));
    }
    if (out.length === 0 && p >= 1) {
      out.push("P".repeat(p) + "S");
    }
    return out;
  }

  // Places an outer straight middle segment from t1 to t2, optionally inserting an
  // inward 'PP' bump (for offset=9, span >= 19) with 'PP' at both ends and the single 'S'
  // centered inside the bump bottom, making the board 100% bidirectional (interior <-> outer moat)!
  function placeStraightOuterMiddle(placeWire, placeTurn, t1r, t1c, t2r, t2c, odr, odc, adr, adc, span, v, sStart, useBump, rng) {
    if (!useBump || span < 19) {
      const mb = pick(rng, blocks1Mod3(span));
      const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, sStart);
      if (er + adr !== t2r || ec + adc !== t2c) throw new Error("Straight outer alignment error");
      return sm;
    }
    // Put pure P blocks in bump bottom ("PP" for span=19, "PPP" for span=22) so the PP gap
    // ALWAYS crosses bidirectionally (interior <-> outer moat!), and put the single S in right ("PSP").
    const botP = (span - 13) / 3;
    const botBlocks = "P".repeat(botP);
    let curS;
    let er, ec;
    [er, ec, curS] = placeWire(t1r + adr, t1c + adc, adr, adc, "PP", v, sStart);
    const to1r = er + adr, to1c = ec + adc;
    placeTurn(to1r, to1c, adr, adc, -odr, -odc);
    [er, ec, curS] = placeWire(to1r - odr, to1c - odc, -odr, -odc, "P", v, 1 - curS);
    const ti1r = er - odr, ti1c = ec - odc;
    placeTurn(ti1r, ti1c, -odr, -odc, adr, adc);
    [er, ec, curS] = placeWire(ti1r + adr, ti1c + adc, adr, adc, botBlocks, v, 1 - curS);
    const ti2r = er + adr, ti2c = ec + adc;
    placeTurn(ti2r, ti2c, adr, adc, odr, odc);
    [er, ec, curS] = placeWire(ti2r + odr, ti2c + odc, odr, odc, "P", v, 1 - curS);
    const to2r = er + odr, to2c = ec + odc;
    placeTurn(to2r, to2c, odr, odc, adr, adc);
    [er, ec, curS] = placeWire(to2r + adr, to2c + adc, adr, adc, "PSP", v, 1 - curS);
    if (er + adr !== t2r || ec + adc !== t2c) throw new Error("Inward P-bump alignment error");
    return curS;
  }

  function buildBoardFromSAT(sat, rng, needBidirectional = false) {
    const activeOuterSet = new Set(sat.activeOuter);
    const { oFlip, st2, sInit } = sat;

    // When all 4 outer wires are active and an interior startCell is requested,
    // use dxW=10 on st2=1 with offset=9 ('PPP' legs) + inward bump on x4 (span=19)
    // so the board is 100% bidirectionally openable from ANY interior quadrant!
    const bumpSideIdx =
      needBidirectional && activeOuterSet.size === 4 && oFlip[4] === 0 ? 0 : -1;

    const dyN = 7;
    const dyS = st2 === 0 ? 7 : 13;
    const dxW = bumpSideIdx === 0 ? 10 : 7;
    const dxE = bumpSideIdx === 0 || st2 === 1 ? 10 : 7;

    const sidePad = (si) => {
      const v = 4 + si;
      if (!activeOuterSet.has(v)) return 4;
      if (si === bumpSideIdx) return 11;
      return oFlip[v] === 1 ? 12 : 8;
    };
    const padN = sidePad(0);
    const padE = sidePad(1);
    const padS = sidePad(2);
    const padW = sidePad(3);

    const H = padN + dyN + dyS + 1 + padS;
    const W = padW + dxW + dxE + 1 + padE;
    const rTop = padN, r0 = padN + dyN, rBot = r0 + dyS;
    const cLeft = padW, c0 = padW + dxW, cRight = c0 + dxE;

    const g = Array.from({ length: H }, () => Array(W).fill("."));

    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`OOB (${r},${c})`);
      const cur = g[r][c];
      if (cur !== ".") {
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`Collision at (${r},${c})`);
      }
      g[r][c] = val;
    }

    function placeWire(r, c, dr, dc, blocks, v, s) {
      const pr = -dc, pc = dr;
      let er = r, ec = c, es = s;
      for (let bi = 0; bi < blocks.length; bi++) {
        if (bi > 0) { r += dr; c += dc; s = 1 - s; }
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

    const c0U =
      st2 === 1
        ? pick(rng, [[-1, -1], [-1, 1], [1, -1]])
        : pick(rng, [[-1, -1], [-1, 1], [1, -1], [1, 1]]);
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
          if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
        }
      }
    }

    function placeInnerStraight(v, dirIdx, sC0, leftBlocks, rightBlocks) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);

      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      if (d === 7) {
        ps(1, 0, { v, s: sC0 }); ps(2, 0, { v, s: 1 - sC0 });
        ps(4, 0, { v, s: sC0 }); ps(5, 0, { v, s: 1 - sC0 });
        ps(6, 0, "M");
      } else if (d === 10) {
        ps(1, 0, { v, s: sC0 }); ps(2, 0, { v, s: 1 - sC0 });
        ps(4, 0, { v, s: sC0 }); ps(5, 0, { v, s: 1 - sC0 });
        ps(7, 0, { v, s: sC0 }); ps(8, 0, { v, s: 1 - sC0 });
        ps(9, 0, "M");
      }
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, leftBlocks, v, sC0);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, rightBlocks, v, sC0);
    }

    if (st2 === 0) {
      const nB = dxW === 10 ? "PPP" : "PP";
      const eB = dxE === 10 ? "PPP" : "PP";
      placeInnerStraight(0, 0, sInit[0], nB, eB);
      placeInnerStraight(1, 1, sInit[1], "PP", "PP");
      placeInnerStraight(2, 2, sInit[2], eB, nB);
      placeInnerStraight(3, 3, sInit[3], "PP", "PP");
    } else {
      placeInnerStraight(0, 0, sInit[0], dxW === 10 ? "PPP" : "PP", "PPP");
      placeInnerStraight(1, 1, sInit[1], "PP", "PPPP");
      let s = sInit[2];
      [, , s] = placeWire(r0 + 1, c0, 1, 0, "P", 2, s); placeTurn(r0 + 3, c0, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 3, c0 + 1, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 3, c0 + 2, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 4, c0 + 2, 1, 0, "P", 2, 1 - s); placeTurn(r0 + 6, c0 + 2, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 6, c0 + 3, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 6, c0 + 4, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 7, c0 + 4, 1, 0, "P", 2, 1 - s); placeTurn(r0 + 9, c0 + 4, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 9, c0 + 5, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 9, c0 + 6, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 10, c0 + 6, 1, 0, "P", 2, 1 - s);
      const sr = r0 + 13, sc = c0 + 6;
      put(sr - 1, sc, "M");
      put(sr, sc - 1, "M"); put(sr, sc, "M"); put(sr, sc + 1, "M");
      put(sr + 1, sc - 1, "M"); put(sr + 1, sc + 1, "M");
      placeWire(sr, sc + 2, 0, 1, "P", 2, 1 - s);
      placeWire(sr, sc - 2, 0, -1, dxW === 10 ? "PPPPP" : "PPPP", 2, 1 - s);
      placeInnerStraight(3, 3, sInit[3], "PPPP", "PP");
    }

    const outerCfg = [
      [rTop, cLeft, rTop, cRight, -1, 0, 0, 1],
      [rTop, cRight, rBot, cRight, 0, 1, 1, 0],
      [rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ];

    for (let sideIdx = 0; sideIdx < 4; sideIdx++) {
      const v = 4 + sideIdx;
      let [r1, c1, r2, c2, odr, odc, adr, adc] = outerCfg[sideIdx];
      if (!activeOuterSet.has(v)) {
        // Absent outer wire -> cap both unused gate ports cleanly with 'M'
        put(r1 + odr, c1 + odc, "M");
        put(r2 + odr, c2 + odc, "M");
        continue;
      }
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      let sStart = sInit[v];

      if (oFlip[v] === 0) {
        if (sideIdx === bumpSideIdx) {
          // Offset=9 ('PPP' legs) + inward bump -> 100% bidirectional (interior <-> outer moat)!
          const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, "PPP", v, sStart);
          const t1r = r1 + 9 * odr, t1c = c1 + 9 * odc;
          placeTurn(t1r, t1c, odr, odc, adr, adc);
          const t2r = r2 + 9 * odr, t2c = c2 + 9 * odc;
          placeTurn(t2r, t2c, adr, adc, -odr, -odc);
          const sm = placeStraightOuterMiddle(
            placeWire, placeTurn, t1r, t1c, t2r, t2c, odr, odc, adr, adc, span, v, 1 - es, true, rng
          );
          const [er2, ec2] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - sm);
          if (er2 - odr !== r2 || ec2 - odc !== c2) throw new Error("Bumped outer leg2 error");
        } else {
          const mb = pick(rng, blocks1Mod3(span));
          put(r1 + odr, c1 + odc, { v, s: sStart });
          put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
          put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
          const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
          placeTurn(t1r, t1c, odr, odc, adr, adc);
          const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
          placeTurn(t2r, t2c, adr, adc, -odr, -odc);
          const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - sStart);
          if (er + adr !== t2r || ec + adc !== t2c) throw new Error("Straight outer alignment error");
          const s2 = 1 - sm;
          put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
          put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
          put(r2 + odr, c2 + odc, { v, s: s2 });
        }
      } else {
        // Keep South staircase starting at C3 when x2 staircase splitter is at c0 + 6
        const rev = sideIdx === 2 && st2 === 1 ? true : rng() < 0.5;
        if (rev) {
          [r1, c1, r2, c2, adr, adc] = [r2, c2, r1, c1, -adr, -adc];
          sStart = 1 - sStart;
        }
        const seg3 = pick(rng, blocks1Mod3(span - 6));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        let curR = r1 + 5 * odr, curC = c1 + 5 * odc, curS = sStart;
        placeTurn(curR, curC, odr, odc, adr, adc);
        let er, ec;
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
        curR = er + adr; curC = ec + adc; placeTurn(curR, curC, adr, adc, odr, odc);
        [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
        curR = er + odr; curC = ec + odc; placeTurn(curR, curC, odr, odc, adr, adc);
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
        curR = er + adr; curC = ec + adc; placeTurn(curR, curC, adr, adc, odr, odc);
        [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
        curR = er + odr; curC = ec + odc; placeTurn(curR, curC, odr, odc, adr, adc);
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, seg3, v, 1 - curS);
        const t2r = er + adr, t2c = ec + adc;
        if (t2r !== r2 + 9 * odr || t2c !== c2 + 9 * odc) throw new Error("Staircase T2 alignment error");
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        [er, ec] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - curS);
        if (er - odr !== r2 || ec - odc !== c2) throw new Error("Staircase leg2 alignment error");
      }
    }

    return { H, W, g, gateCoords: gates.map(([gr, gc]) => [gr, gc]) };
  }

  function build5VarBoardFromSAT(sat, rng, needBidirectional = false) {
    const activeOuterSet = new Set(sat.activeOuter);
    const { oFlip, st2, sInit } = sat;

    const dyN = 10;
    const dyS = st2 === 0 ? 10 : 13;
    const dxW = 10;
    const dxE = 13;

    const bump5N = needBidirectional && activeOuterSet.size === 4;
    const padN = bump5N ? 11 : 9;
    const padE = 9;
    const padS = activeOuterSet.has(6) ? (oFlip[6] === 1 ? 12 : 8) : 4;
    const padW = activeOuterSet.has(7) ? (oFlip[7] === 1 ? 12 : 8) : 4;

    const H = padN + dyN + dyS + 1 + padS;
    const W = padW + dxW + dxE + 1 + padE;
    const rTop = padN, r0 = padN + dyN, rBot = r0 + dyS;
    const cLeft = padW, c0 = padW + dxW, cRight = c0 + dxE;

    const g = Array.from({ length: H }, () => Array(W).fill("."));

    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`OOB (${r},${c})`);
      const cur = g[r][c];
      if (cur !== ".") {
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`Collision at (${r},${c})`);
      }
      g[r][c] = val;
    }

    function placeWire(r, c, dr, dc, blocks, v, s) {
      const pr = -dc, pc = dr;
      let er = r, ec = c, es = s;
      for (let bi = 0; bi < blocks.length; bi++) {
        if (bi > 0) { r += dr; c += dc; s = 1 - s; }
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

    // Gate diagonal walls:
    //   C0 (5-var): U=(+1,-1) SW, diag x8 at (-1,+1) NE, M at (-1,-1) and (+1,+1)
    //   C1 (5-var): U=(-1,+1) NE (exterior!), diag x8 at (+1,-1) SW, M at (-1,-1) and (+1,+1)
    //   C2..C4 (3..4-var): interior U + 3 diagonal M's
    const gateCoords = [
      [r0, c0],
      [rTop, cRight],
      [rBot, cRight],
      [rBot, cLeft],
      [rTop, cLeft],
    ];
    put(r0 - 1, c0 - 1, "M"); put(r0 + 1, c0 + 1, "M");
    put(rTop - 1, cRight - 1, "M"); put(rTop + 1, cRight + 1, "M");
    for (const [gr, gc, [ur, uc]] of [
      [rBot, cRight, [-1, -1]],
      [rBot, cLeft, [-1, 1]],
      [rTop, cLeft, [1, 1]],
    ]) {
      for (const dr of [-1, 1]) {
        for (const dc of [-1, 1]) {
          if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
        }
      }
    }

    function placeInnerStraight(v, dirIdx, sC0, leftBlocks, rightBlocks) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);

      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), v, sC0);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, leftBlocks, v, sC0);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, rightBlocks, v, sC0);
    }

    if (st2 === 0) {
      placeInnerStraight(0, 0, sInit[0], "PPP", "PPPP");
      placeInnerStraight(1, 1, sInit[1], "PPP", "PPP");
      placeInnerStraight(2, 2, sInit[2], "PPPP", "PPP");
      placeInnerStraight(3, 3, sInit[3], "PPP", "PPP");
    } else {
      placeInnerStraight(0, 0, sInit[0], "PPP", "PPPP");
      placeInnerStraight(1, 1, sInit[1], "PPP", "PPPP");
      let s = sInit[2];
      [, , s] = placeWire(r0 + 1, c0, 1, 0, "P", 2, s); placeTurn(r0 + 3, c0, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 3, c0 + 1, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 3, c0 + 2, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 4, c0 + 2, 1, 0, "P", 2, 1 - s); placeTurn(r0 + 6, c0 + 2, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 6, c0 + 3, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 6, c0 + 4, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 7, c0 + 4, 1, 0, "P", 2, 1 - s); placeTurn(r0 + 9, c0 + 4, 1, 0, 0, 1);
      [, , s] = placeWire(r0 + 9, c0 + 5, 0, 1, "S", 2, 1 - s); placeTurn(r0 + 9, c0 + 6, 0, 1, 1, 0);
      [, , s] = placeWire(r0 + 10, c0 + 6, 1, 0, "P", 2, 1 - s);
      const sr = r0 + 13, sc = c0 + 6;
      put(sr - 1, sc, "M");
      put(sr, sc - 1, "M"); put(sr, sc, "M"); put(sr, sc + 1, "M");
      put(sr + 1, sc - 1, "M"); put(sr + 1, sc + 1, "M");
      placeWire(sr, sc + 2, 0, 1, "PP", 2, 1 - s);
      placeWire(sr, sc - 2, 0, -1, "PPPPP", 2, 1 - s);
      placeInnerStraight(3, 3, sInit[3], "PPPP", "PPP");
    }

    // Outer x4 (N) and x5 (E): offset=6 ('PP' legs) normally, or offset=9 ('PPP' legs) + inward bump on x4
    // when needBidirectional && all 4 outer wires active so interior clicks also open the outer moat!
    for (const [v, r1, c1, r2, c2, odr, odc, adr, adc] of [
      [4, rTop, cLeft, rTop, cRight, -1, 0, 0, 1],
      [5, rTop, cRight, rBot, cRight, 0, 1, 1, 0],
    ]) {
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      const sStart = sInit[v];
      const useBump = v === 4 && bump5N;
      const legB = useBump ? "PPP" : "PP";
      const legOff = useBump ? 9 : 6;
      const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, legB, v, sStart);
      const t1r = r1 + legOff * odr, t1c = c1 + legOff * odc;
      placeTurn(t1r, t1c, odr, odc, adr, adc);
      const t2r = r2 + legOff * odr, t2c = c2 + legOff * odc;
      placeTurn(t2r, t2c, adr, adc, -odr, -odc);
      const sm = placeStraightOuterMiddle(
        placeWire, placeTurn, t1r, t1c, t2r, t2c, odr, odc, adr, adc, span, v, 1 - es, useBump, rng
      );
      const [er2, ec2] = placeWire(t2r - odr, t2c - odc, -odr, -odc, legB, v, 1 - sm);
      if (er2 - odr !== r2 || ec2 - odc !== c2) throw new Error("5var outer N/E leg2 error");
    }

    // Outer x6 (S) and x7 (W): offset=5 ('SP' legs) + optional staircase or absent-cap
    for (let [v, r1, c1, r2, c2, odr, odc, adr, adc] of [
      [6, rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [7, rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ]) {
      if (!activeOuterSet.has(v)) {
        put(r1 + odr, c1 + odc, "M");
        put(r2 + odr, c2 + odc, "M");
        continue;
      }
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      let sStart = sInit[v];
      if (oFlip[v] === 0) {
        const mb = pick(rng, blocks1Mod3(span));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - sStart);
        if (er + adr !== t2r || ec + adc !== t2c) throw new Error("5var outer S/W alignment error");
        const s2 = 1 - sm;
        put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
        put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
        put(r2 + odr, c2 + odc, { v, s: s2 });
      } else {
        const rev = v === 6 && st2 === 1 ? true : rng() < 0.5;
        if (rev) {
          [r1, c1, r2, c2, adr, adc] = [r2, c2, r1, c1, -adr, -adc];
          sStart = 1 - sStart;
        }
        const seg3 = pick(rng, blocks1Mod3(span - 6));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        let curR = r1 + 5 * odr, curC = c1 + 5 * odc, curS = sStart;
        placeTurn(curR, curC, odr, odc, adr, adc);
        let er, ec;
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
        curR = er + adr; curC = ec + adc; placeTurn(curR, curC, adr, adc, odr, odc);
        [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
        curR = er + odr; curC = ec + odc; placeTurn(curR, curC, odr, odc, adr, adc);
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, "P", v, 1 - curS);
        curR = er + adr; curC = ec + adc; placeTurn(curR, curC, adr, adc, odr, odc);
        [er, ec, curS] = placeWire(curR + odr, curC + odc, odr, odc, "S", v, 1 - curS);
        curR = er + odr; curC = ec + odc; placeTurn(curR, curC, odr, odc, adr, adc);
        [er, ec, curS] = placeWire(curR + adr, curC + adc, adr, adc, seg3, v, 1 - curS);
        const t2r = er + adr, t2c = ec + adc;
        if (t2r !== r2 + 9 * odr || t2c !== c2 + 9 * odc) throw new Error("5var staircase T2 alignment error");
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        [er, ec] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - curS);
        if (er - odr !== r2 || ec - odc !== c2) throw new Error("5var staircase leg2 alignment error");
      }
    }

    // Verified 100%-openable diagonal wire x8 across the 10x13 NE quadrant (C0 -> C1, flips sign)
    const L = (dr, dc, val) => put(r0 - dr, c0 + dc, val);
    const s8 = sInit[8];
    L(1, 1, { v: 8, s: s8 }); L(2, 2, { v: 8, s: 1 - s8 }); L(1, 3, "M"); L(2, 3, "M");
    L(4, 2, { v: 8, s: s8 }); L(5, 2, { v: 8, s: 1 - s8 });
    L(7, 2, "M"); L(6, 1, "M");
    L(6, 3, { v: 8, s: s8 }); L(5, 3, "M"); L(7, 3, "M");
    L(6, 5, { v: 8, s: 1 - s8 }); L(6, 6, { v: 8, s: s8 });
    L(6, 8, "M"); L(5, 7, "M");
    L(7, 7, { v: 8, s: 1 - s8 }); L(7, 6, "M"); L(7, 8, "M");
    L(9, 7, "M"); L(8, 6, "M");
    L(8, 8, { v: 8, s: s8 }); L(8, 9, { v: 8, s: 1 - s8 });
    L(8, 11, { v: 8, s: s8 }); L(9, 12, { v: 8, s: 1 - s8 }); L(7, 11, "M"); L(7, 12, "M");

    return { H, W, g, gateCoords };
  }

  function orientBoard(raw, flipH, flipV) {
    let { H, W, g, gateCoords } = raw;
    // Transpose tall boards so every generated board is landscape (rows <= cols)
    if (H > W) {
      const ng = Array.from({ length: W }, (_, r) =>
        Array.from({ length: H }, (_, c) => g[c][r])
      );
      gateCoords = gateCoords.map(([gr, gc]) => [gc, gr]);
      [H, W] = [W, H];
      g = ng;
    }
    const mapR = (r) => (flipV ? H - 1 - r : r);
    const mapC = (c) => (flipH ? W - 1 - c : c);
    const fg = Array.from({ length: H }, () => Array(W).fill("."));
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) fg[mapR(r)][mapC(c)] = g[r][c];
    }
    const fGates = gateCoords.map(([gr, gc]) => [mapR(gr), mapC(gc)]);
    return { H, W, g: fg, gateCoords: fGates };
  }

  function getTargetBoardSize(difficulty = "hard", gateMode = "5") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const gm = gateMode === "4" || gateMode === "mixed" ? gateMode : "5";
    if (gm === "4") {
      return { rows: 46, cols: 50 };
    }
    if (diff === "evil") return { rows: 48, cols: 50 };
    return { rows: 44, cols: 48 };
  }

  // Returns up to maxResults valid (flipH, flipV, offR, offC) embeddings of rawBoard inside
  // targetH x targetW such that startCell [sr, sc] has a completely clean 3x3 neighborhood (0-cell!).
  function findEmbeddingsForStartCell(raw, targetH, targetW, startCell, rng, maxResults = 6) {
    let { H, W, g, gateCoords } = raw;
    if (H > W) {
      const ng = Array.from({ length: W }, (_, r) =>
        Array.from({ length: H }, (_, c) => g[c][r])
      );
      gateCoords = gateCoords.map(([gr, gc]) => [gc, gr]);
      [H, W] = [W, H];
      g = ng;
    }
    const gateSet = new Set(gateCoords.map(([r, c]) => `${r},${c}`));
    let minR = H, maxR = -1, minC = W, maxC = -1;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (g[r][c] !== "." || gateSet.has(`${r},${c}`)) {
          if (r < minR) minR = r;
          if (r > maxR) maxR = r;
          if (c < minC) minC = c;
          if (c > maxC) maxC = c;
        }
      }
    }
    const boxH = maxR - minR + 1;
    const boxW = maxC - minC + 1;
    // Always keep >= 2 empty border rows/cols around the tight circuit box so the outer moat
    // forms one unbroken 0-flood around all 4 sides!
    if (boxH + 4 > targetH || boxW + 4 > targetW) return [];

    const occ = Array.from({ length: boxH }, (_, r) =>
      Array.from({ length: boxW }, (_, c) => {
        const rr = r + minR, cc = c + minC;
        return g[rr][cc] !== "." || gateSet.has(`${rr},${cc}`);
      })
    );

    const [cr, cc] = startCell;
    const goodChoices = [];

    for (const [fh, fv] of [[0, 0], [0, 1], [1, 0], [1, 1]]) {
      for (let offR = 2; offR <= targetH - boxH - 2; offR++) {
        for (let offC = 2; offC <= targetW - boxW - 2; offC++) {
          let clean3 = true;
          for (let dr = -1; dr <= 1 && clean3; dr++) {
            for (let dc = -1; dc <= 1 && clean3; dc++) {
              const rr = cr + dr, ccc = cc + dc;
              if (rr < 0 || rr >= targetH || ccc < 0 || ccc >= targetW) continue;
              const br = rr - offR, bc = ccc - offC;
              if (br >= 0 && br < boxH && bc >= 0 && bc < boxW) {
                const or = fv ? boxH - 1 - br : br;
                const oc = fh ? boxW - 1 - bc : bc;
                if (occ[or][oc]) clean3 = false;
              }
            }
          }
          if (clean3) goodChoices.push([fh, fv, offR, offC]);
        }
      }
    }

    for (let i = goodChoices.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [goodChoices[i], goodChoices[j]] = [goodChoices[j], goodChoices[i]];
    }
    const combined = goodChoices.slice(0, maxResults);

    return combined.map(([fh, fv, offR, offC]) => {
      const fg = Array.from({ length: targetH }, () => Array(targetW).fill("."));
      for (let br = 0; br < boxH; br++) {
        for (let bc = 0; bc < boxW; bc++) {
          const or = fv ? boxH - 1 - br : br;
          const oc = fh ? boxW - 1 - bc : bc;
          fg[offR + br][offC + bc] = g[minR + or][minC + oc];
        }
      }
      const fGates = gateCoords.map(([gr, gc]) => {
        const br = fv ? boxH - 1 - (gr - minR) : gr - minR;
        const bc = fh ? boxW - 1 - (gc - minC) : gc - minC;
        return [offR + br, offC + bc];
      });
      return { H: targetH, W: targetW, g: fg, gateCoords: fGates };
    });
  }

  // Place 1 or 2 compact 2x4 corner inequality gadgets:
  // Each gadget has 3 covered cells {a, b, c} with clues (a + b = 1) and (b + c = 1),
  // shielded by 3 auto-flagged walls. Valid mine counts are {1, 2} (unique at 1: a=0, b=1, c=0).
  // Combined with the main SAT global mine budget (M_min + n), main imposes <= n while
  // corners impose >= n, pinching both simultaneously to a unique solution!
  function placeCornerInequalityGadgets(H, W, g, gateSet, startCell, wantCount, rng) {
    if (wantCount <= 0) return [];
    const cornerSpecs = [];
    // 4 corners x 2 orientations (horizontal 2x4 along edge, vertical 4x2 along edge)
    const corners = [
      { r0: 0, c0: 0, dr: 1, dc: 1, name: "top-left" },
      { r0: 0, c0: W - 1, dr: 1, dc: -1, name: "top-right" },
      { r0: H - 1, c0: 0, dr: -1, dc: 1, name: "bottom-left" },
      { r0: H - 1, c0: W - 1, dr: -1, dc: -1, name: "bottom-right" },
    ];
    for (const cn of corners) {
      cornerSpecs.push({ ...cn, swap: false });
      cornerSpecs.push({ ...cn, swap: true });
    }
    for (let i = cornerSpecs.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [cornerSpecs[i], cornerSpecs[j]] = [cornerSpecs[j], cornerSpecs[i]];
    }

    const usedCorners = new Set();
    const placed = [];

    for (const spec of cornerSpecs) {
      if (placed.length >= wantCount) break;
      if (usedCorners.has(spec.name)) continue;

      const mapPt = (lr, lc) =>
        spec.swap
          ? [spec.r0 + lc * spec.dr, spec.c0 + lr * spec.dc]
          : [spec.r0 + lr * spec.dr, spec.c0 + lc * spec.dc];

      // Verify 3x5 footprint (gadget + 1-cell clean clue border) is completely empty & away from startCell
      let clear = true;
      for (let lr = 0; lr <= 2 && clear; lr++) {
        for (let lc = 0; lc <= 4 && clear; lc++) {
          const [r, c] = mapPt(lr, lc);
          if (r < 0 || r >= H || c < 0 || c >= W) { clear = false; break; }
          if (g[r][c] !== "." || gateSet.has(`${r},${c}`)) { clear = false; break; }
          if (Math.abs(r - startCell[0]) <= 1 && Math.abs(c - startCell[1]) <= 1) {
            clear = false;
            break;
          }
          // Check distance >= 2 from any wire, gate, or existing ineq cell around the 2x4 body
          if (lr <= 1 && lc <= 3) {
            for (let nr = Math.max(0, r - 2); nr <= Math.min(H - 1, r + 2) && clear; nr++) {
              for (let nc = Math.max(0, c - 2); nc <= Math.min(W - 1, c + 2) && clear; nc++) {
                const cell = g[nr][nc];
                if (typeof cell === "object" || gateSet.has(`${nr},${nc}`)) clear = false;
              }
            }
          }
        }
      }
      if (!clear) continue;

      const id = placed.length;
      const cPos = mapPt(0, 0); // c: safe (0) in unique min solution
      const bPos = mapPt(0, 1); // b: mine (1) in unique min solution
      const aPos = mapPt(0, 2); // a: safe (0) in unique min solution
      const w1 = mapPt(0, 3);
      const w2 = mapPt(1, 3);
      const w3 = mapPt(1, 1);

      g[cPos[0]][cPos[1]] = { ineq: id, idx: 2, isMine: 0 };
      g[bPos[0]][bPos[1]] = { ineq: id, idx: 1, isMine: 1 };
      g[aPos[0]][aPos[1]] = { ineq: id, idx: 0, isMine: 0 };
      g[w1[0]][w1[1]] = "M";
      g[w2[0]][w2[1]] = "M";
      g[w3[0]][w3[1]] = "M";

      usedCorners.add(spec.name);
      placed.push({
        id,
        corner: spec.name,
        minMines: 1,
        altMines: 2,
        cells: [aPos, bPos, cPos],
        walls: [w1, w2, w3],
      });
    }
    return placed;
  }

  function computeNumbers(H, W, mines) {
    return Array.from({ length: H }, (_, r) =>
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
  }

  // Sprinkle organic random Minesweeper mines into empty spaces (away from wires/gates/inequalities
  // and away from startCell's 3x3), then iteratively prune any mine that breaks 100% deterministic
  // single-click solvability from startCell.
  function addOrganicClutter(H, W, g, gateSet, startCell, mines, rng, density = 0.14) {
    const prot = Array.from({ length: H }, () => Array(W).fill(false));
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        const x = g[r][c];
        const isSensitive = typeof x === "object" || gateSet.has(`${r},${c}`);
        if (isSensitive) {
          for (let dr = -2; dr <= 2; dr++) {
            for (let dc = -2; dc <= 2; dc++) {
              const nr = r + dr, nc = c + dc;
              if (nr >= 0 && nr < H && nc >= 0 && nc < W) prot[nr][nc] = true;
            }
          }
        }
      }
    }
    // Keep 3x3 around startCell mine-free so first click always opens a 0-flood
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        const nr = startCell[0] + dr, nc = startCell[1] + dc;
        if (nr >= 0 && nr < H && nc >= 0 && nc < W) prot[nr][nc] = true;
      }
    }

    const candidates = [];
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (g[r][c] === "." && !prot[r][c]) candidates.push([r, c]);
      }
    }
    for (const [r, c] of candidates) {
      if (rng() < density) {
        g[r][c] = "C";
        mines[r][c] = 1;
      }
    }

    for (let pass = 0; pass < 8; pass++) {
      const numbers = computeNumbers(H, W, mines);
      let cascade;
      try {
        cascade = verifySingleClickCascade(H, W, g, numbers, mines, startCell, true);
      } catch (_err) {
        cascade = null;
      }
      if (cascade && cascade.ok) {
        return { numbers, cascade };
      }
      // Remove any unflagged clutter mine or clutter mine within radius 2 of an unopened safe / unflagged wall cell
      let removed = 0;
      if (cascade) {
        for (let r = 0; r < H; r++) {
          for (let c = 0; c < W; c++) {
            if (g[r][c] !== "C") continue;
            let bad = !cascade.flagged[r][c];
            if (!bad) {
              for (let dr = -2; dr <= 2 && !bad; dr++) {
                for (let dc = -2; dc <= 2 && !bad; dc++) {
                  const nr = r + dr, nc = c + dc;
                  if (nr >= 0 && nr < H && nc >= 0 && nc < W) {
                    if (g[nr][nc] === "." && !cascade.opened[nr][nc]) bad = true;
                    if (g[nr][nc] === "M" && !cascade.flagged[nr][nc]) bad = true;
                  }
                }
              }
            }
            if (bad) {
              g[r][c] = ".";
              mines[r][c] = 0;
              removed++;
            }
          }
        }
      }
      if (!cascade || removed === 0) {
        // Fallback: clear all clutter mines and return clean base cascade
        for (const [r, c] of candidates) {
          if (g[r][c] === "C") { g[r][c] = "."; mines[r][c] = 0; }
        }
        const cleanNums = computeNumbers(H, W, mines);
        const cleanCasc = verifySingleClickCascade(H, W, g, cleanNums, mines, startCell, false);
        return { numbers: cleanNums, cascade: cleanCasc };
      }
    }

    // Final safety cleanup
    for (const [r, c] of candidates) {
      if (g[r][c] === "C") { g[r][c] = "."; mines[r][c] = 0; }
    }
    const cleanNums = computeNumbers(H, W, mines);
    const cleanCasc = verifySingleClickCascade(H, W, g, cleanNums, mines, startCell, false);
    return { numbers: cleanNums, cascade: cleanCasc };
  }

  function verifySingleClickCascade(H, W, g, numbers, mines, startCell, returnMaps = false) {
    const opened = Array.from({ length: H }, () => Array(W).fill(false));
    const flagged = Array.from({ length: H }, () => Array(W).fill(false));
    let openedCount = 0;
    let flaggedCount = 0;
    const openList = [];
    const isDeterministicMine = (val) => val === "M" || val === "C";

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
            if (!isDeterministicMine(g[nr][nc])) throw new Error(`Flagged non-wall at (${nr},${nc})`);
            if (!flagged[nr][nc]) { flagged[nr][nc] = true; flaggedCount++; }
          }
          changed = true;
        } else {
          cov.sort((a, b) => a - b);
          consMap.set(cov.join(","), { cells: cov, rem });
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
          const s1 = items[i].cells, r1 = items[i].rem;
          const cand = new Set();
          for (const cell of s1) for (const j of byCell.get(cell)) if (j !== i) cand.add(j);
          const set1 = new Set(s1);
          for (const j of cand) {
            const s2 = items[j].cells, r2 = items[j].rem;
            const set2 = new Set(s2);
            const only2 = [], only1 = [];
            for (const x of s2) if (!set1.has(x)) only2.push(x);
            for (const x of s1) if (!set2.has(x)) only1.push(x);

            if (r2 - r1 === only2.length && (only2.length > 0 || only1.length > 0)) {
              for (const id of only2) {
                const nr = Math.floor(id / W), nc = id % W;
                if (!isDeterministicMine(g[nr][nc])) throw new Error(`1-2 flagged non-wall (${nr},${nc})`);
                if (!flagged[nr][nc]) { flagged[nr][nc] = true; flaggedCount++; }
              }
              for (const id of only1) openCell(Math.floor(id / W), id % W);
              changed = true;
              break;
            } else if (only1.length === 0 && only2.length > 0) {
              const key = only2.join(",");
              if (!consMap.has(key)) newCons.push([key, { cells: only2, rem: r2 - r1 }]);
            }
          }
        }
        if (newCons.length > 0 && !changed) {
          for (const [k, v] of newCons) {
            if (!consMap.has(k)) { consMap.set(k, v); subChanged = true; }
          }
        }
      }
    }

    let expectedSafe = 0, expectedM = 0;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (g[r][c] === ".") expectedSafe++;
        else if (isDeterministicMine(g[r][c])) expectedM++;
      }
    }
    const out = {
      ok: openedCount === expectedSafe && flaggedCount === expectedM,
      firstClickOpened,
      expectedSafe,
    };
    if (returnMaps) {
      out.opened = opened;
      out.flagged = flagged;
    }
    return out;
  }

  function generateEvilPuzzle(inputSeed, difficulty = "hard", gateMode = "4") {
    let seedArg = inputSeed;
    let diff = difficulty;
    let gMode = gateMode;
    let reqStartCell = null;
    let reqRows = null;
    let reqCols = null;
    let enableClutter = true;
    let enableInequality = true;

    if (typeof inputSeed === "object" && inputSeed !== null) {
      seedArg = inputSeed.seed;
      diff = inputSeed.difficulty || "hard";
      gMode = inputSeed.gateMode || "4";
      if (Array.isArray(inputSeed.startCell) && inputSeed.startCell.length === 2) {
        reqStartCell = [inputSeed.startCell[0] | 0, inputSeed.startCell[1] | 0];
      }
      if (typeof inputSeed.targetRows === "number") reqRows = inputSeed.targetRows | 0;
      if (typeof inputSeed.targetCols === "number") reqCols = inputSeed.targetCols | 0;
      if (typeof inputSeed.clutter === "boolean") enableClutter = inputSeed.clutter;
      if (typeof inputSeed.inequality === "boolean") enableInequality = inputSeed.inequality;
    } else if (typeof inputSeed === "string") {
      diff = inputSeed;
      seedArg = undefined;
      if (typeof difficulty === "string" && (difficulty === "4" || difficulty === "5" || difficulty === "mixed")) {
        gMode = difficulty;
      }
    }
    diff = diff === "normal" || diff === "evil" ? diff : "hard";
    gMode = gMode === "5" || gMode === "mixed" ? gMode : "4";

    const seed =
      typeof seedArg === "number" && Number.isFinite(seedArg)
        ? (seedArg >>> 0)
        : ((Math.floor(Math.random() * 0xffffffff) ^ Date.now()) >>> 0);
    const rng = mulberry32(seed);

    for (let attempt = 0; attempt < 35; attempt++) {
      const use5Var = gMode === "5" ? true : gMode === "mixed" ? rng() < 0.5 : false;

      // Stage 1: Generate a random SAT problem at the requested difficulty & gate size
      const sat = use5Var
        ? generateRandomSAT5Var(rng, diff)
        : generateRandomSAT(rng, diff);
      const numVars = sat.numVars || 8;

      // Stage 2: Compile the SAT problem into a landscape single-click Minesweeper board
      // If startCell is away from the outer border (interior click), build a bidirectional outer bump
      // so interior 0-cells also cross outward into the outer moat!
      const defSize = getTargetBoardSize(diff, gMode);
      const tH = reqRows || defSize.rows;
      const tW = reqCols || defSize.cols;
      const isInteriorClick =
        reqStartCell &&
        reqStartCell[0] >= 4 &&
        reqStartCell[0] <= tH - 5 &&
        reqStartCell[1] >= 4 &&
        reqStartCell[1] <= tW - 5;
      const rawBoard = use5Var
        ? build5VarBoardFromSAT(sat, rng, !!isInteriorClick)
        : buildBoardFromSAT(sat, rng, !!isInteriorClick);

      let candidates;
      let startCell;
      if (reqStartCell) {
        const sr = Math.max(0, Math.min(tH - 1, reqStartCell[0]));
        const sc = Math.max(0, Math.min(tW - 1, reqStartCell[1]));
        startCell = [sr, sc];
        candidates = findEmbeddingsForStartCell(rawBoard, tH, tW, startCell, rng, 6);
        if (candidates.length === 0) continue;
      } else {
        const flipH = rng() < 0.5;
        const flipV = rng() < 0.5;
        candidates = [orientBoard(rawBoard, flipH, flipV)];
        startCell = [0, 0];
      }

      for (const board of candidates) {
      const { H, W, g, gateCoords } = board;
      const gateSet = new Set(gateCoords.map(([r, c]) => `${r},${c}`));

      // Optional Corner Inequality Gadgets (>= n mines, uniquely solved at = n!)
      const wantIneq = enableInequality ? (sat.sols.length === 2 ? (rng() < 0.75 ? 1 : 2) : (rng() < 0.65 ? 1 : 0)) : 0;
      const ineqGadgets = placeCornerInequalityGadgets(H, W, g, gateSet, startCell, wantIneq, rng);

      // Verify zero symbolic leakage on all non-gate '.' cells (for circuit wires)
      let leaked = false;
      for (let r = 0; r < H && !leaked; r++) {
        for (let c = 0; c < W && !leaked; c++) {
          if (g[r][c] === "." && !gateSet.has(`${r},${c}`)) {
            const coeffs = new Int32Array(numVars);
            for (let dr = -1; dr <= 1; dr++) {
              for (let dc = -1; dc <= 1; dc++) {
                if (dr === 0 && dc === 0) continue;
                const nr = r + dr, nc = c + dc;
                if (nr >= 0 && nr < H && nc >= 0 && nc < W) {
                  const x = g[nr][nc];
                  if (typeof x === "object" && x.v !== undefined) coeffs[x.v] += x.s === 1 ? 1 : -1;
                }
              }
            }
            for (let vi = 0; vi < numVars; vi++) {
              if (coeffs[vi] !== 0) { leaked = true; break; }
            }
          }
        }
      }
      if (leaked) continue;

      // Compute exact global mine count equation from compiled board (circuit + inequality walls)
      let totConst = 0;
      const totCoeffs = Array(numVars).fill(0);
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          const x = g[r][c];
          if (x === "M") totConst++;
          else if (typeof x === "object" && x.v !== undefined) {
            if (x.s === 1) totCoeffs[x.v]++;
            else { totConst++; totCoeffs[x.v]--; }
          }
        }
      }

      const mineCounts = sat.sols.map((a) => {
        let m = totConst;
        for (const v of sat.activeVars) m += totCoeffs[v] * a[v];
        return m;
      });
      if (sat.sols.length === 2 && mineCounts[0] === mineCounts[1]) continue;

      // CRITICAL for Corner Inequalities: when ineqGadgets.length > 0 and 2 local SAT sols exist,
      // ALWAYS select the minimum-mine SAT solution M_min so (M_min + n) is strictly smaller than
      // both (M_min + n + 1) and (M_max + n) -> mathematically guaranteed unique global solution!
      let solIdx = sat.solIdx;
      if (ineqGadgets.length > 0 && sat.sols.length === 2) {
        solIdx = mineCounts[0] < mineCounts[1] ? 0 : 1;
      }
      const sol = sat.sols[solIdx];
      const ineqMinMines = ineqGadgets.reduce((acc, gd) => acc + gd.minMines, 0);

      // Build concrete mine grid and metadata (before organic clutter)
      const mines = Array.from({ length: H }, () => Array(W).fill(0));
      const insulationMines = [];
      const wireMeta = {};
      const ineqMeta = {};
      let wireCount = 0;
      let wireMines = 0;
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          const x = g[r][c];
          if (x === "M") {
            mines[r][c] = 1;
            insulationMines.push([r, c]);
          } else if (typeof x === "object" && x.v !== undefined) {
            const isMine = sol[x.v] === x.s ? 1 : 0;
            mines[r][c] = isMine;
            wireMeta[`${r},${c}`] = { var: x.v, sign: x.s };
            wireCount++;
            if (isMine) wireMines++;
          } else if (typeof x === "object" && x.ineq !== undefined) {
            mines[r][c] = x.isMine;
            ineqMeta[`${r},${c}`] = { id: x.ineq, idx: x.idx, isMine: x.isMine };
          }
        }
      }

      // First verify base circuit + corner inequalities without clutter
      const baseNumbers = computeNumbers(H, W, mines);
      let gateOk = true;
      const gatesOut = [];
      for (let i = 0; i < 5; i++) {
        const [gr, gc] = gateCoords[i];
        let mNbs = 0;
        const compiledLits = [];
        for (let dr = -1; dr <= 1; dr++) {
          for (let dc = -1; dc <= 1; dc++) {
            if (dr === 0 && dc === 0) continue;
            const nb = g[gr + dr][gc + dc];
            if (nb === "M") mNbs++;
            else if (typeof nb === "object" && nb.v !== undefined) compiledLits.push(nb);
          }
        }
        const k = sat.ks[i];
        if (baseNumbers[gr][gc] !== mNbs + k || compiledLits.length !== sat.clauses[i].lits.length) {
          gateOk = false;
          break;
        }
        compiledLits.sort((a, b) => a.v - b.v);
        const expr =
          compiledLits.map((lit) => (lit.s ? `x${lit.v}` : `¬x${lit.v}`)).join(" + ") + ` = ${k}`;
        gatesOut.push({
          name: `C${i}`,
          r: gr,
          c: gc,
          k,
          deg: compiledLits.length,
          clue: baseNumbers[gr][gc],
          expr,
        });
      }
      if (!gateOk) continue;

      let baseCascade;
      try {
        baseCascade = verifySingleClickCascade(H, W, g, baseNumbers, mines, startCell, false);
      } catch (_err) {
        continue;
      }
      if (!baseCascade.ok) continue;

      // Sprinkle & verify solvable organic Minesweeper clutter in empty spaces!
      let numbers = baseNumbers;
      let cascade = baseCascade;
      const clutterMines = [];
      if (enableClutter) {
        const clutterRes = addOrganicClutter(H, W, g, gateSet, startCell, mines, rng, 0.13 + rng() * 0.04);
        if (!clutterRes.cascade.ok) continue;
        numbers = clutterRes.numbers;
        cascade = clutterRes.cascade;
        for (let r = 0; r < H; r++) {
          for (let c = 0; c < W; c++) {
            if (g[r][c] === "C") clutterMines.push([r, c]);
          }
        }
      }

      const clutterCount = clutterMines.length;
      const targetMines = mineCounts[solIdx] + ineqMinMines + clutterCount;
      const altLocalMines =
        sat.sols.length === 2 ? mineCounts[1 - solIdx] + ineqMinMines + clutterCount : null;
      const ineqSafeCount = ineqGadgets.length * 2; // 2 safe + 1 mine per 1-or-2 gadget
      const maxGateDeg = Math.max(...gatesOut.map((gt) => gt.deg));

      return {
        id: `sat-${diff}-${sat.circuitKind}-${seed}`,
        seed,
        difficulty: diff,
        circuitKind: sat.circuitKind,
        maxGateDeg,
        title: `Random SAT Minesweeper (${diff}, max ${maxGateDeg}-var gates) #${seed}`,
        rows: H,
        cols: W,
        startCell,
        totalMines: targetMines,
        altLocalMines,
        localSolutionsCount: sat.sols.length,
        activeVars: sat.activeVars,
        clauseTypes: gatesOut.map((gt) => `${gt.k}-in-${gt.deg}`),
        pairwiseForced: sat.pairwiseForced,
        lookahead1Forced: sat.lookahead1Forced,
        insulationCount: insulationMines.length,
        clutterCount,
        wireCount,
        wireMines,
        wireSafe: wireCount - wireMines,
        ineqGadgets,
        ineqMeta,
        ineqMinMines,
        ineqSafeCount,
        nonWireSafeCount: cascade.expectedSafe,
        firstClickOpened: cascade.firstClickOpened,
        dropCounts: sat.dropCounts,
        mines,
        numbers,
        initialRevealed: Array.from({ length: H }, () => Array(W).fill(false)),
        insulationMines,
        clutterMines,
        gates: gatesOut,
        wireMeta,
        satSolution: sat.activeVars.map((v) => sol[v]),
        globalConstraint: {
          const: totConst + clutterCount,
          coeffs: totCoeffs,
          target: targetMines,
          ineqMinMines,
        },
      };
      }
    }

    throw new Error("Failed to compile a verified random SAT Minesweeper puzzle");
  }

  window.generateEvilPuzzle = generateEvilPuzzle;
  window.getTargetBoardSize = getTargetBoardSize;
  window.generateRandomSAT = (seed, difficulty = "hard", gateMode = "4") => {
    const rng = mulberry32((seed || Date.now()) >>> 0);
    return gateMode === "5"
      ? generateRandomSAT5Var(rng, difficulty)
      : generateRandomSAT(rng, difficulty);
  };
})();
