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
    const vars = Array.from(new Set(lits.map((lit) => lit.v)));
    if (vars.length === lits.length) {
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
    // General truth-table CNF for weighted / repeated-variable clauses (e.g. 2*x5 + ...)
    const N = vars.length;
    const varIdx = new Map(vars.map((v, idx) => [v, idx]));
    const cnf = [];
    const total = 1 << N;
    for (let mask = 0; mask < total; mask++) {
      let sum = 0;
      for (let i = 0; i < lits.length; i++) {
        if (((mask >> varIdx.get(lits[i].v)) & 1) === lits[i].s) sum++;
      }
      if (sum !== k) {
        cnf.push(vars.map((v, idx) => ({ v, want: 1 - ((mask >> idx) & 1) })));
      }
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

  // Compact asymmetric subsets of outer edges {4,5,6,7}
  const VALID_OUTER_SETS_NORMAL = [
    [5, 7],
    [4, 5],
    [4, 7],
  ];
  const VALID_OUTER_SETS_HARD = [
    [4, 5, 6], [4, 5, 7],
  ];

  // =========================================================================
  // STAGE 1: Random Nontrivial SAT Problem Generators
  //   - Compact Asymmetric 4-var (2-outer L/opp, 3-outer C, 4-outer)
  //   - Chorded Parallel-Wire 4-var (#5: C3--C1 parallel chord alongside x4!)
  //   - Compact Asymmetric SE-Diagonal 5-var (st2=0, 1-flip Evil -> 48% yield!)
  // =========================================================================
  function generateRandomSATChord(rng, difficulty = "hard", allowFlip = true) {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const activeVars = [0, 1, 2, 3, 4, 6, 7];
    const nVars = activeVars.length;
    const st2 = diff === "normal" ? 0 : 1;

    for (let tries = 0; tries < 20000; tries++) {
      const preferredLocalSols = diff === "hard" ? (rng() < 0.65 ? 2 : 1) : (rng() < 0.4 ? 2 : 1);
      const targetLocalSols = tries < 5000 ? preferredLocalSols : null;
      const cflip = allowFlip ? (rng() < 0.5 ? 1 : 0) : 0;
      const sInit = Array.from({ length: 8 }, () => (rng() < 0.5 ? 1 : 0));

      // C3(W) -- C1(E) parallel chord (x7) runs alongside x4 on North!
      const c0Lits = [0, 1, 2, 3].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 7, s: sInit[7] ^ cflip },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 ^ st2 },
        { v: 6, s: sInit[6] },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 ^ st2 },
        { v: 3, s: sInit[3] ^ 1 },
        { v: 6, s: sInit[6] },
        { v: 7, s: sInit[7] },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 4, s: sInit[4] },
      ];

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const k4Pool = diff === "normal" ? [1, 2, 3] : [1, 2, 2, 2, 3];
      const ks = gateLits.map((lits) =>
        lits.length === 4 ? pick(rng, k4Pool) : pick(rng, [1, 2])
      );
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const wireWeights = [
        0,
        0,
        st2 === 1 ? (sInit[2] ? 1 : -1) : 0,
        0,
        sInit[4] ? 1 : -1,
        0,
        sInit[6] ? 1 : -1,
        cflip === 0 ? (sInit[7] ? 1 : -1) : 0,
      ];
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

      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;

      const minRequired = diff === "normal" ? 3 : 5;
      const tryIdxs = sols.length === 2 ? (rng() < 0.5 ? [0, 1] : [1, 0]) : [0];
      let chosenIdx = -1;
      let chosenDrops = null;
      for (const si of tryIdxs) {
        const targetWeight = weightOf(sols[si]);
        const dropCounts = [];
        let nonRedundant = 0;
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
          if (cnt >= 2) nonRedundant++;
          dropCounts.push(cnt);
        }
        if (nonRedundant >= minRequired) {
          chosenIdx = si;
          chosenDrops = dropCounts;
          break;
        }
      }
      if (chosenIdx < 0) continue;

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

      return {
        circuitKind: "chord-parallel",
        numVars: 8,
        difficulty: diff,
        activeOuter: [4, 6, 7],
        activeVars,
        st2,
        cflip,
        sInit,
        oFlip: { 4: 0, 6: 0, 7: cflip },
        ks,
        clauses,
        sols,
        solIdx: chosenIdx,
        chosenSol: sols[chosenIdx],
        dropCounts: chosenDrops,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} chord-parallel SAT formula`);
  }

  function generateRandomSAT(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const preferredLocalSols =
      diff === "evil" ? 2 : diff === "hard" ? (rng() < 0.65 ? 2 : 1) : 1;

    for (let tries = 0; tries < 25000; tries++) {
      const targetLocalSols = diff === "evil" ? 2 : tries < 5000 ? preferredLocalSols : null;
      const activeOuter =
        diff === "evil"
          ? [4, 5, 6, 7]
          : diff === "normal"
          ? pick(rng, VALID_OUTER_SETS_NORMAL)
          : pick(rng, VALID_OUTER_SETS_HARD);
      const activeOuterSet = new Set(activeOuter);
      const activeVars = [0, 1, 2, 3, ...activeOuter];
      const nVars = activeVars.length;

      // Compact: st2=0 on Normal (17x24..21x27 tight!), st2=1 on Hard/Evil (strict 5/5 minimality)
      const st2 = diff === "normal" ? 0 : 1;
      const sInit = Array.from({ length: 8 }, () => (rng() < 0.5 ? 1 : 0));
      const oFlip = {};
      if (diff === "normal") {
        for (const v of activeOuter) oFlip[v] = 0;
      } else if (diff === "evil") {
        // {5, 7}-flip is the unique depth-2 Evil 4-var flip pattern (North x4 stays straight for pitch=1 dip & pitch=2!)
        oFlip[4] = 0; oFlip[5] = 1; oFlip[6] = 0; oFlip[7] = 1;
      } else {
        // Hard 3-outer: [4,5,6] flips x5, [4,5,7] flips x4 -> both 29x30 tight with strict 5/5 minimality!
        const flipVar = activeOuterSet.has(6) ? 5 : 4;
        for (const v of activeOuter) oFlip[v] = v === flipVar ? 1 : 0;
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
        lits.length === 4 ? pick(rng, k4Pool) : lits.length === 3 ? pick(rng, [1, 2]) : 1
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
      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;

      // Verify minimality (strict 5/5 on Hard/Evil; essential C0 + non-trivial 1<=k<=d-1 on Normal st2=0)
      const minRequired = diff === "normal" ? 1 : 5;
      const tryIdxs = sols.length === 2 ? (rng() < 0.5 ? [0, 1] : [1, 0]) : [0];
      let chosenIdx = -1;
      let chosenDrops = null;
      for (const si of tryIdxs) {
        const targetWeight = weightOf(sols[si]);
        const dropCounts = [];
        let nonRedundant = 0;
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
          if (cnt >= 2) nonRedundant++;
          dropCounts.push(cnt);
        }
        if (nonRedundant >= minRequired && dropCounts[0] >= 2) {
          chosenIdx = si;
          chosenDrops = dropCounts;
          break;
        }
      }
      if (chosenIdx < 0) continue;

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
        solIdx: chosenIdx,
        chosenSol: sols[chosenIdx],
        dropCounts: chosenDrops,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} random SAT formula`);
  }

  // Compact SE-diagonal 5-variable-gate outer subsets (C0 and C2 linked by 10x13 diagonal x8):
  //   Normal: [5, 7] (2-outer E,W -> ultra-compact 20x30 tight!)
  //   Hard:   [5, 7] or [4, 5, 7] (20x30 or 25x30 tight!)
  //   Evil:   [4, 5, 6, 7] with st2=0 and ONLY x7 flipped (50.4% pure Evil, ZERO x2 staircase!)
  function generateRandomSAT5Var(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const preferredLocalSols =
      diff === "evil" ? 2 : diff === "hard" ? (rng() < 0.5 ? 2 : 1) : (rng() < 0.45 ? 2 : 1);

    for (let tries = 0; tries < 25000; tries++) {
      const targetLocalSols = diff === "evil" ? 2 : tries < 6000 ? preferredLocalSols : null;
      const activeOuter =
        diff === "evil"
          ? [4, 5, 6, 7]
          : diff === "normal"
          ? pick(rng, [[5, 7], [4, 5], [4, 7]])
          : pick(rng, [[5, 7], [4, 5, 7]]);
      const activeOuterSet = new Set(activeOuter);
      const activeVars = [0, 1, 2, 3, ...activeOuter, 8];
      const nVars = activeVars.length;

      // Normal/Hard: st0 = 0 (compact 20x30..25x33 tight!).
      // Evil: st0 = 1 (x0 North staircase) + ONLY x4 flipped -> 48.9% pure Evil in 33x41 tight!
      const st0 = diff === "evil" ? 1 : 0;
      const st2 = 0;
      const sInit = Array.from({ length: 9 }, () => (rng() < 0.5 ? 1 : 0));
      const oFlip = {};
      for (const v of activeOuter) {
        oFlip[v] = diff === "evil" && v === 4 ? 1 : 0;
      }

      // C0 and C2 are linked by SE diagonal wire x8 (flips sign: s8 at C0, 1-s8 at C2)
      const c0Lits = [0, 1, 2, 3, 8].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 ^ st0 },
        { v: 1, s: sInit[1] ^ 1 },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 },
        { v: 8, s: sInit[8] ^ 1 },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 },
        { v: 3, s: sInit[3] ^ 1 },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 ^ st0 },
      ];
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

      // Exact topological wire weights (every straight outer wire with same sign at both ends has +(sInit[v]))
      const wireWeights = [0, 0, 0, 0, 0, 0, 0, 0, 0];
      if (st0 === 1) wireWeights[0] = sInit[0] === 1 ? 1 : -1;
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
        st0,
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

  // Universal Pitch=2 outer wire (offset=2: just 1 single clue row/col between outer wire & inner wire!).
  // Places the single 'S' at chosen=0 or chosen=p (sharing a corner gate's diagonal M) so the entire
  // 1-cell clue corridor stays 100% openable with 0 leaks and preserves flip=0 parity.
  function placeOuterPitch2(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, v, sStart, sAtEnd = false) {
    const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
    const p = (span - 1) / 3;
    const bStr = sAtEnd ? "P".repeat(p) + "S" : "S" + "P".repeat(p);
    put(r1 + odr, c1 + odc, { v, s: sStart });
    placeTurn(r1 + 2 * odr, c1 + 2 * odc, odr, odc, adr, adc);
    placeTurn(r2 + 2 * odr, c2 + 2 * odc, adr, adc, -odr, -odc);
    const [er, ec, sm] = placeWire(r1 + 2 * odr + adr, c1 + 2 * odc + adc, adr, adc, bStr, v, 1 - sStart);
    if (er + adr !== r2 + 2 * odr || ec + adc !== c2 + 2 * odc) {
      throw new Error("Pitch-2 outer wire alignment error");
    }
    put(r2 + odr, c2 + odc, { v, s: 1 - sm });
  }

  // Universal Floor-Sharing Pitch=1 Inward Dip (offset=6 legs dipping down to offset=1, literally
  // touching the inner wire skin-to-skin with 0 rows/cols between them for 5 cells!).
  // Precondition: distance from T-splitter along (adr, adc) to (r2, c2) is d2 === 13; d1 in {4, 7, 10, 13}.
  // Uses "PP" legs (compatible with exterior U-corners too!), 0 leaks, 100% single-click openable, flip=0.
  function placeOuterPitch1Dip(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, d1, v, sStart) {
    let curS;
    [, , curS] = placeWire(r1 + odr, c1 + odc, odr, odc, "PP", v, sStart);
    const t1r = r1 + 6 * odr, t1c = c1 + 6 * odc;
    placeTurn(t1r, t1c, odr, odc, adr, adc);
    const leftLen = d1 + 4; // always 2 mod 3!
    [, , curS] = placeWire(t1r + adr, t1c + adc, adr, adc, "P".repeat((leftLen + 1) / 3), v, 1 - curS);
    const d1r = t1r + (d1 + 5) * adr, d1c = t1c + (d1 + 5) * adc;
    placeTurn(d1r, d1c, adr, adc, -odr, -odc);
    [, , curS] = placeWire(d1r - odr, d1c - odc, -odr, -odc, "SP", v, 1 - curS);
    // Floor-sharing corner 1 (inner wire itself forms the floor!): only outside M wall
    const fc1r = r1 + odr + (d1 + 5) * adr, fc1c = c1 + odc + (d1 + 5) * adc;
    put(fc1r - adr, fc1c - adc, "M");
    // Touching inner wire at pitch=1 (0 rows/cols gap) for 2 P-blocks (5 cells)!
    [, , curS] = placeWire(fc1r + adr, fc1c + adc, adr, adc, "PP", v, 1 - curS);
    const fc2r = fc1r + 6 * adr, fc2c = fc1c + 6 * adc;
    put(fc2r + adr, fc2c + adc, "M");
    [, , curS] = placeWire(fc2r + odr, fc2c + odc, odr, odc, "PS", v, 1 - curS);
    const d2r = d1r + 6 * adr, d2c = d1c + 6 * adc;
    placeTurn(d2r, d2c, odr, odc, adr, adc);
    [, , curS] = placeWire(d2r + adr, d2c + adc, adr, adc, "S", v, 1 - curS);
    const t2r = r2 + 6 * odr, t2c = c2 + 6 * odc;
    placeTurn(t2r, t2c, adr, adc, -odr, -odc);
    const [er, ec] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PP", v, 1 - curS);
    if (er - odr !== r2 || ec - odc !== c2) throw new Error("Pitch-1 dip alignment error");
  }

  function buildBoardFromSAT(sat, rng, needBidirectional = false) {
    const activeOuterSet = new Set(sat.activeOuter);
    const { oFlip, st2, sInit } = sat;

    // Compact asymmetric off-center dimensions (#1 & #2) + pitch-1 & pitch-2 parallel wire diversity!
    const bumpSideIdx =
      needBidirectional && activeOuterSet.size === 4 && oFlip[4] === 0 ? 0 : -1;

    // On Normal with active North x4 ([4,5], [4,7]) or Evil 4-outer (straight North x4), use dxE=13 for a pitch=1 floor dip!
    const useNormalNDip =
      st2 === 0 &&
      bumpSideIdx < 0 &&
      activeOuterSet.has(4) &&
      !activeOuterSet.has(6) &&
      oFlip[4] === 0 &&
      rng() < 0.7;
    const useEvilNDip =
      st2 === 1 &&
      bumpSideIdx < 0 &&
      activeOuterSet.size === 4 &&
      oFlip[4] === 0 &&
      rng() < 0.55;

    let dyN, dyS, dxW, dxE;
    if (st2 === 1) {
      dyN = 4;
      dyS = 13;
      dxW = bumpSideIdx === 0 ? 10 : 7;
      dxE = useEvilNDip ? 13 : 10;
    } else if (bumpSideIdx === 0) {
      dyN = 4;
      dyS = 7;
      dxW = 10;
      dxE = 10;
    } else if (useNormalNDip) {
      // [4, 5] or [4, 7] with North x4 pitch=1 floor dip -> tight 23x25!
      dyN = 7;
      dyS = 7;
      dxW = 4;
      dxE = 13;
    } else if (!activeOuterSet.has(6) && activeOuterSet.has(4)) {
      dyN = 4;
      dyS = 7;
      dxW = 7;
      dxE = 7;
    } else {
      dyN = 7;
      dyS = 7;
      dxW = 4;
      dxE = 7;
    }

    // Choose per-side style ("off5", "pitch2", "pitch1") ensuring >= 1 entry door (absent, off5, or flip staircase)
    const sideStyle = ["off5", "off5", "off5", "off5"];
    if (useNormalNDip || useEvilNDip) sideStyle[0] = "pitch1";
    // On st2=1 (Hard [4,5,7] or Evil {5,6}-flip), West x7 has dyS=13 & oFlip[7]=0 -> eligible for pitch=1 floor dip!
    if (st2 === 1 && activeOuterSet.has(7) && oFlip[7] === 0 && rng() < 0.75) {
      sideStyle[3] = "pitch1";
    }
    const hasDoorAlready = () => {
      for (let si = 0; si < 4; si++) {
        const v = 4 + si;
        if (!activeOuterSet.has(v)) return true;
        if (oFlip[v] === 1 || si === bumpSideIdx) return true;
        if (sideStyle[si] === "off5") return true;
      }
      return false;
    };
    const p2Order = [0, 1, 2, 3];
    for (let i = p2Order.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [p2Order[i], p2Order[j]] = [p2Order[j], p2Order[i]];
    }
    for (const si of p2Order) {
      const v = 4 + si;
      if (!activeOuterSet.has(v) || oFlip[v] === 1 || si === bumpSideIdx || sideStyle[si] !== "off5") continue;
      // Avoid pitch=2 on South when st2=1 (x2 staircase splitter shifted to c0+6) or on East when wDip+dyN=4
      if (si === 2 && st2 === 1) continue;
      if (si === 1 && st2 === 1 && sideStyle[3] === "pitch1") continue;
      if (rng() < 0.7) {
        sideStyle[si] = "pitch2";
        if (!hasDoorAlready()) sideStyle[si] = "off5";
      }
    }

    const sidePad = (si) => {
      const v = 4 + si;
      if (!activeOuterSet.has(v)) return 3;
      if (si === bumpSideIdx) return 12;
      if (oFlip[v] === 1) return 12;
      if (sideStyle[si] === "pitch1") return 9;
      if (sideStyle[si] === "pitch2") return 5;
      return 8;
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

    // Keep C0 U-corner at NW [-1, -1] whenever dyN===4 or dxW===4 so its neck M flags cleanly!
    const c0U =
      dyN === 4 || dxW === 4
        ? [-1, -1]
        : st2 === 1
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

    function placeInnerStraight(v, dirIdx, sC0, leftSpan, rightSpan) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);

      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), v, sC0);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((leftSpan - 1) / 3), v, sC0);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rightSpan - 1) / 3), v, sC0);
    }

    if (st2 === 0) {
      placeInnerStraight(0, 0, sInit[0], dxW, dxE);
      placeInnerStraight(1, 1, sInit[1], dyN, dyS);
      placeInnerStraight(2, 2, sInit[2], dxE, dxW);
      placeInnerStraight(3, 3, sInit[3], dyS, dyN);
    } else {
      placeInnerStraight(0, 0, sInit[0], dxW, dxE);
      placeInnerStraight(1, 1, sInit[1], dyN, dyS);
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
      placeWire(sr, sc + 2, 0, 1, dxE === 13 ? "PP" : "P", 2, 1 - s);
      placeWire(sr, sc - 2, 0, -1, dxW === 10 ? "PPPPP" : "PPPP", 2, 1 - s);
      placeInnerStraight(3, 3, sInit[3], dyS, dyN);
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
        } else if (sideStyle[sideIdx] === "pitch1") {
          if (sideIdx === 0) {
            placeOuterPitch1Dip(put, placeWire, placeTurn, rTop, cLeft, rTop, cRight, -1, 0, 0, 1, dxW, v, sStart);
          } else {
            // West x7: go South from C4(W) to C3(W) so d1=dyN, d2=dyS=13!
            placeOuterPitch1Dip(put, placeWire, placeTurn, rTop, cLeft, rBot, cLeft, 0, -1, 1, 0, dyN, v, sStart);
          }
        } else if (sideStyle[sideIdx] === "pitch2") {
          const dStart = [dxW, dyN, dxE, dyS][sideIdx];
          const dEnd = [dxE, dyS, dxW, dyN][sideIdx];
          const sAtEnd = dStart === 4 ? true : dEnd === 4 ? false : rng() < 0.5;
          placeOuterPitch2(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, v, sStart, sAtEnd);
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

    const wirePitches = [];
    if (sideStyle.includes("pitch1")) wirePitches.push(1);
    if (sideStyle.includes("pitch2")) wirePitches.push(2);
    return { H, W, g, gateCoords: gates.map(([gr, gc]) => [gr, gc]), wirePitches };
  }

  // Compiler for Chorded Parallel-Wire 4-var Circuit (#5 & #2):
  //   Supports Roof-Sharing Pitch=1 (x7 literally touching x4!), Pitch=2 (1 clue row between x7 & x4!),
  //   and classic Pitch=4, plus Pitch=2 (offset=2) on South x6 when st2=0!
  function buildChordParallelBoardFromSAT(sat, rng) {
    const { cflip, sInit, st2 = 0 } = sat;
    // Choose parallel bus pitch matching cflip:
    //   cflip === 0 -> pitch=1 (roof-sharing, 80%) or pitch=4 (20%)
    //   cflip === 1 -> pitch=2 (1 clue row, 80%) or pitch=4 (20%)
    const busPitch = cflip === 0 ? (rng() < 0.8 ? 1 : 4) : (rng() < 0.8 ? 2 : 4);
    const useSouthPitch2 = st2 === 0 && rng() < 0.7;

    const dyN = st2 === 1 ? 4 : 7;
    const dyS = st2 === 1 ? 13 : 7;
    const dxW = busPitch === 1 || st2 === 1 || useSouthPitch2 ? 7 : 4;
    const dxE = st2 === 1 ? 10 : 7;
    const topOff = busPitch === 2 ? 7 : 9;
    const sideOffW = busPitch === 4 && cflip === 1 ? 6 : 5;
    const sideOffE = busPitch === 2 ? 11 : sideOffW;
    const padN = topOff + 3;
    const padE = sideOffE + 3;
    const padS = useSouthPitch2 ? 5 : 8;
    const padW = sideOffW + 3;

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
          put(r, c, { v, s }); r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s }); er = r; ec = c; es = s; r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s }); put(r + pr, c + pc, "M"); put(r - pr, c - pc, "M");
          er = r; ec = c; es = s; r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }
    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }

    const gates = [
      [r0, c0, [-1, -1]],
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

    function placeInner(v, dirIdx, sC0, lSpan, rSpan) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);
      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), v, sC0);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((lSpan - 1) / 3), v, sC0);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rSpan - 1) / 3), v, sC0);
    }
    placeInner(0, 0, sInit[0], dxW, dxE);
    placeInner(1, 1, sInit[1], dyN, dyS);
    if (st2 === 0) {
      placeInner(2, 2, sInit[2], dxE, dxW);
    } else {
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
      placeWire(sr, sc + 2, 0, 1, dxE === 13 ? "PP" : "P", 2, 1 - s);
      placeWire(sr, sc - 2, 0, -1, "PPPP", 2, 1 - s);
    }
    placeInner(3, 3, sInit[3], dyS, dyN);

    // Cap unused ports: C4(W) and C2(E)
    put(rTop, cLeft - 1, "M");
    put(rBot, cRight + 1, "M");

    const hSpan = cRight - cLeft - 1;

    // South x6 (C2(S) -- C3(S)): pitch=2 (offset=2) or offset=5
    {
      const s6 = sInit[6];
      if (useSouthPitch2) {
        placeOuterPitch2(put, placeWire, placeTurn, rBot, cRight, rBot, cLeft, 1, 0, 0, -1, 6, s6, rng() < 0.5);
      } else {
        const mb = pick(rng, blocks1Mod3(hSpan));
        put(rBot + 1, cRight, { v: 6, s: s6 });
        put(rBot + 3, cRight, { v: 6, s: 1 - s6 });
        put(rBot + 4, cRight, { v: 6, s: s6 });
        placeTurn(rBot + 5, cRight, 1, 0, 0, -1);
        placeTurn(rBot + 5, cLeft, 0, -1, -1, 0);
        const [, , sm] = placeWire(rBot + 5, cRight - 1, 0, -1, mb, 6, 1 - s6);
        const s2 = 1 - sm;
        put(rBot + 4, cLeft, { v: 6, s: s2 });
        put(rBot + 3, cLeft, { v: 6, s: 1 - s2 });
        put(rBot + 1, cLeft, { v: 6, s: s2 });
      }
    }

    // North x4 + Parallel Chord x7 at busPitch (1 = roof-sharing touching, 2 = 1 clue row, 4 = classic)
    const s4 = sInit[4], s7 = sInit[7];
    if (busPitch === 1) {
      let curS = s4;
      put(rTop - 1, cLeft, { v: 4, s: s4 });
      put(rTop - 3, cLeft, { v: 4, s: 1 - s4 });
      put(rTop - 4, cLeft, { v: 4, s: s4 });
      placeTurn(rTop - 5, cLeft, -1, 0, 0, 1);
      [, , curS] = placeWire(rTop - 5, cLeft + 1, 0, 1, "PS", 4, 1 - curS);
      placeTurn(rTop - 5, cLeft + 5, 0, 1, -1, 0);
      [, , curS] = placeWire(rTop - 6, cLeft + 5, -1, 0, "P", 4, 1 - curS);
      put(rTop - 8, cLeft + 4, "M"); // roof-sharing left corner (x7 on rTop-9 forms roof!)
      const pureLen = cRight - (cLeft + 5) - 1;
      [, , curS] = placeWire(rTop - 8, cLeft + 6, 0, 1, "P".repeat((pureLen + 1) / 3), 4, 1 - curS);
      put(rTop - 8, cRight + 1, "M"); // roof-sharing right corner
      const [, , esR] = placeWire(rTop - 7, cRight, 1, 0, "PP", 4, 1 - curS);
      put(rTop - 1, cRight, { v: 4, s: 1 - esR });

      put(rBot, cLeft - 1, { v: 7, s: s7 });
      put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
      put(rBot, cLeft - 4, { v: 7, s: s7 });
      placeTurn(rBot, cLeft - 5, 0, -1, -1, 0);
      const upSpan = rBot - (rTop - 9) - 1;
      const upB = pick(rng, blocks1Mod3(upSpan));
      [, , curS] = placeWire(rBot - 1, cLeft - 5, -1, 0, upB, 7, 1 - s7);
      placeTurn(rTop - 9, cLeft - 5, -1, 0, 0, 1);
      const topSpan = (cRight + 5) - (cLeft - 5) - 1;
      [, , curS] = placeWire(rTop - 9, cLeft - 4, 0, 1, "P".repeat((topSpan + 1) / 3), 7, 1 - curS);
      placeTurn(rTop - 9, cRight + 5, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 8, cRight + 5, 1, 0, "PPP", 7, 1 - curS);
      placeTurn(rTop, cRight + 5, 1, 0, 0, -1);
      const s2 = 1 - curS;
      put(rTop, cRight + 4, { v: 7, s: s2 });
      put(rTop, cRight + 3, { v: 7, s: 1 - s2 });
      put(rTop, cRight + 1, { v: 7, s: s2 });
    } else if (busPitch === 2) {
      const p4 = (hSpan - 1) / 3;
      const mb4 = "S" + "P".repeat(p4);
      put(rTop - 1, cLeft, { v: 4, s: s4 });
      put(rTop - 3, cLeft, { v: 4, s: 1 - s4 });
      put(rTop - 4, cLeft, { v: 4, s: s4 });
      placeTurn(rTop - 5, cLeft, -1, 0, 0, 1);
      placeTurn(rTop - 5, cRight, 0, 1, 1, 0);
      const [, , sm4] = placeWire(rTop - 5, cLeft + 1, 0, 1, mb4, 4, 1 - s4);
      const s42 = 1 - sm4;
      put(rTop - 4, cRight, { v: 4, s: s42 });
      put(rTop - 3, cRight, { v: 4, s: 1 - s42 });
      put(rTop - 1, cRight, { v: 4, s: s42 });

      put(rBot, cLeft - 1, { v: 7, s: s7 });
      put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
      put(rBot, cLeft - 4, { v: 7, s: s7 });
      placeTurn(rBot, cLeft - 5, 0, -1, -1, 0);
      const upSpan = rBot - (rTop - 7) - 1;
      let curS;
      [, , curS] = placeWire(rBot - 1, cLeft - 5, -1, 0, "P".repeat((upSpan + 1) / 3), 7, 1 - s7);
      placeTurn(rTop - 7, cLeft - 5, -1, 0, 0, 1);
      const cE1 = cRight + 8;
      const topSpan = cE1 - (cLeft - 5) - 1;
      [, , curS] = placeWire(rTop - 7, cLeft - 4, 0, 1, "P".repeat((topSpan + 1) / 3), 7, 1 - curS);
      placeTurn(rTop - 7, cE1, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 6, cE1, 1, 0, "S", 7, 1 - curS);
      placeTurn(rTop - 5, cE1, 1, 0, 0, 1);
      [, , curS] = placeWire(rTop - 5, cE1 + 1, 0, 1, "P", 7, 1 - curS);
      const cDrop = cE1 + 3;
      placeTurn(rTop - 5, cDrop, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 4, cDrop, 1, 0, "SP", 7, 1 - curS);
      placeTurn(rTop, cDrop, 1, 0, 0, -1);
      placeWire(rTop, cDrop - 1, 0, -1, "PPPS", 7, 1 - curS);
    } else {
      const mb = pick(rng, blocks1Mod3(hSpan));
      put(rTop - 1, cLeft, { v: 4, s: s4 });
      put(rTop - 3, cLeft, { v: 4, s: 1 - s4 });
      put(rTop - 4, cLeft, { v: 4, s: s4 });
      placeTurn(rTop - 5, cLeft, -1, 0, 0, 1);
      placeTurn(rTop - 5, cRight, 0, 1, 1, 0);
      const [, , sm] = placeWire(rTop - 5, cLeft + 1, 0, 1, mb, 4, 1 - s4);
      const s2 = 1 - sm;
      put(rTop - 4, cRight, { v: 4, s: s2 });
      put(rTop - 3, cRight, { v: 4, s: 1 - s2 });
      put(rTop - 1, cRight, { v: 4, s: s2 });

      let es;
      if (sideOffW === 5) {
        put(rBot, cLeft - 1, { v: 7, s: s7 });
        put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
        put(rBot, cLeft - 4, { v: 7, s: s7 });
        es = s7;
      } else {
        [, , es] = placeWire(rBot, cLeft - 1, 0, -1, "PP", 7, s7);
      }
      placeTurn(rBot, cLeft - sideOffW, 0, -1, -1, 0);
      const upSpan = rBot - (rTop - 9) - 1;
      const upB = pick(rng, blocks1Mod3(upSpan));
      let er, ec, curS;
      [er, ec, curS] = placeWire(rBot - 1, cLeft - sideOffW, -1, 0, upB, 7, 1 - es);
      if (er - 1 !== rTop - 9 || ec !== cLeft - sideOffW) throw new Error("Chord up alignment error");
      placeTurn(rTop - 9, cLeft - sideOffW, -1, 0, 0, 1);
      const topSpan = cRight + sideOffW - (cLeft - sideOffW) - 1;
      const topB = sideOffW === 6 ? pick(rng, blocks1Mod3(topSpan)) : "P".repeat((topSpan + 1) / 3);
      [er, ec, curS] = placeWire(rTop - 9, cLeft - sideOffW + 1, 0, 1, topB, 7, 1 - curS);
      if (er !== rTop - 9 || ec + 1 !== cRight + sideOffW) throw new Error("Chord top alignment error");
      placeTurn(rTop - 9, cRight + sideOffW, 0, 1, 1, 0);
      [er, ec, curS] = placeWire(rTop - 8, cRight + sideOffW, 1, 0, "PPP", 7, 1 - curS);
      if (er + 1 !== rTop || ec !== cRight + sideOffW) throw new Error("Chord drop alignment error");
      placeTurn(rTop, cRight + sideOffW, 1, 0, 0, -1);
      if (sideOffW === 5) {
        const s72 = 1 - curS;
        put(rTop, cRight + 4, { v: 7, s: s72 });
        put(rTop, cRight + 3, { v: 7, s: 1 - s72 });
        put(rTop, cRight + 1, { v: 7, s: s72 });
      } else {
        const [er2, ec2] = placeWire(rTop, cRight + sideOffW - 1, 0, -1, "PP", 7, 1 - curS);
        if (er2 !== rTop || ec2 - 1 !== cRight) throw new Error("Chord leg2 alignment error");
      }
    }

    const wirePitches = [];
    if (busPitch === 1) wirePitches.push(1);
    if (busPitch === 2 || useSouthPitch2) wirePitches.push(2);
    return { H, W, g, gateCoords: gates.map(([gr, gc]) => [gr, gc]), wirePitches };
  }

  // Compact Asymmetric SE-Diagonal 5-var Compiler (#1, #2) + Pitch-1 & Pitch-2 Parallel Wire Diversity:
  //   C0 and C2 linked by 10x13 diagonal wire x8 across SE quadrant.
  //   Normal/Hard: North x4 (dxE=13) supports pitch=1 floor dip & pitch=2; East x5 / West x7 support pitch=2.
  //   Evil (st0=1, dyN=13, dyS=10): West x7 & East x5 BOTH support pitch=1 floor dip & pitch=2!
  function build5VarBoardFromSAT(sat, rng, needBidirectional = false) {
    const activeOuterSet = new Set(sat.activeOuter);
    const { oFlip, sInit, st0 = 0 } = sat;

    const bump5E = needBidirectional && activeOuterSet.size === 4 && oFlip[5] === 0;
    const dyN = st0 === 1 ? 13 : 7;
    const dyS = 10;
    const dxW = activeOuterSet.size === 4 || (activeOuterSet.has(4) && needBidirectional) ? 7 : 4;
    const dxE = 13;

    // Choose per-side style ("off5", "pitch2", "pitch1") ensuring >= 1 entry door & compact width
    const sideStyle = ["off5", "off5", "off5", "off5"];
    if (st0 === 0 && activeOuterSet.has(4) && oFlip[4] === 0) {
      const r = rng();
      if (r < 0.55) sideStyle[0] = "pitch1";
      else if (r < 0.85) sideStyle[0] = "pitch2";
    }
    if (st0 === 1 && !bump5E) {
      // Evil: dyN=13, dyS=10 -> both West x7 (C3->C4) and East x5 (C2->C1) can use pitch=1 dip or pitch=2!
      const evilModes = [
        ["pitch1", "pitch2"],
        ["pitch2", "pitch1"],
        ["pitch1", "off5"],
        ["off5", "pitch1"],
        ["pitch2", "pitch2"],
        ["off5", "off5"],
      ];
      const [wSt, eSt] = pick(rng, evilModes);
      if (activeOuterSet.has(7) && oFlip[7] === 0) sideStyle[3] = wSt;
      if (activeOuterSet.has(5) && oFlip[5] === 0) sideStyle[1] = eSt;
    } else {
      const hasDoor = () => {
        for (let si = 0; si < 4; si++) {
          const v = 4 + si;
          if (!activeOuterSet.has(v)) return true;
          if (oFlip[v] === 1 || (v === 5 && bump5E) || v === 6) return true;
          if (sideStyle[si] === "off5") return true;
        }
        return false;
      };
      const order = rng() < 0.5 ? [1, 3] : [3, 1];
      for (const si of order) {
        const v = 4 + si;
        if (!activeOuterSet.has(v) || oFlip[v] === 1 || (v === 5 && bump5E)) continue;
        if (rng() < 0.65) {
          sideStyle[si] = "pitch2";
          if (!hasDoor()) sideStyle[si] = "off5";
        }
      }
    }

    const sidePad = (si) => {
      const v = 4 + si;
      if (!activeOuterSet.has(v)) return 3;
      if (v === 6) return 9; // x6 uses 'PP' legs (off=6) for C2 exterior SW U-corner
      if ((v === 5 && bump5E) || oFlip[v] === 1) return 12;
      if (sideStyle[si] === "pitch1") return 9;
      if (sideStyle[si] === "pitch2") return 5;
      return 8;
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

    // Gate diagonal walls:
    //   C0 (5-var): U=(-1,-1) NW, diag x8 at (+1,+1) SE, M at (-1,+1) and (+1,-1)
    //   C2 (4..5-var): U=(+1,-1) SW (exterior South!), diag x8 at (-1,-1) NW, M at (-1,+1) and (+1,+1)
    //   C1, C3, C4: interior U + 3 diagonal M's
    const gateCoords = [
      [r0, c0],
      [rTop, cRight],
      [rBot, cRight],
      [rBot, cLeft],
      [rTop, cLeft],
    ];
    put(r0 - 1, c0 + 1, "M"); put(r0 + 1, c0 - 1, "M");
    put(rBot - 1, cRight + 1, "M"); put(rBot + 1, cRight + 1, "M");
    for (const [gr, gc, [ur, uc]] of [
      [rTop, cRight, [1, -1]],
      [rBot, cLeft, [-1, 1]],
      [rTop, cLeft, [1, 1]],
    ]) {
      for (const dr of [-1, 1]) {
        for (const dc of [-1, 1]) {
          if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
        }
      }
    }

    function placeInnerStraight(v, dirIdx, sC0, leftSpan, rightSpan) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr;
      const rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);

      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), v, sC0);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((leftSpan - 1) / 3), v, sC0);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rightSpan - 1) / 3), v, sC0);
    }

    if (st0 === 0) {
      placeInnerStraight(0, 0, sInit[0], dxW, dxE);
    } else {
      // x0 North staircase UP-RIGHT from C0(r0, c0) to (r0 - 13, c0 + 6), splitting to C4(c0 - 7) and C1(c0 + 13)
      let s = sInit[0];
      [, , s] = placeWire(r0 - 1, c0, -1, 0, "P", 0, s); placeTurn(r0 - 3, c0, -1, 0, 0, 1);
      [, , s] = placeWire(r0 - 3, c0 + 1, 0, 1, "S", 0, 1 - s); placeTurn(r0 - 3, c0 + 2, 0, 1, -1, 0);
      [, , s] = placeWire(r0 - 4, c0 + 2, -1, 0, "P", 0, 1 - s); placeTurn(r0 - 6, c0 + 2, -1, 0, 0, 1);
      [, , s] = placeWire(r0 - 6, c0 + 3, 0, 1, "S", 0, 1 - s); placeTurn(r0 - 6, c0 + 4, 0, 1, -1, 0);
      [, , s] = placeWire(r0 - 7, c0 + 4, -1, 0, "P", 0, 1 - s); placeTurn(r0 - 9, c0 + 4, -1, 0, 0, 1);
      [, , s] = placeWire(r0 - 9, c0 + 5, 0, 1, "S", 0, 1 - s); placeTurn(r0 - 9, c0 + 6, 0, 1, -1, 0);
      [, , s] = placeWire(r0 - 10, c0 + 6, -1, 0, "P", 0, 1 - s);
      const sr = r0 - 13, sc = c0 + 6;
      put(sr + 1, sc, "M");
      put(sr, sc - 1, "M"); put(sr, sc, "M"); put(sr, sc + 1, "M");
      put(sr - 1, sc - 1, "M"); put(sr - 1, sc + 1, "M");
      placeWire(sr, sc + 2, 0, 1, "PP", 0, 1 - s);
      placeWire(sr, sc - 2, 0, -1, "PPPP", 0, 1 - s);
    }
    placeInnerStraight(1, 1, sInit[1], dyN, dyS);
    placeInnerStraight(2, 2, sInit[2], dxE, dxW);
    placeInnerStraight(3, 3, sInit[3], dyS, dyN);

    const outerCfg = [
      [4, rTop, cLeft, rTop, cRight, -1, 0, 0, 1],
      [5, rTop, cRight, rBot, cRight, 0, 1, 1, 0],
      [6, rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [7, rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ];

    const usedPitches = new Set();
    for (let si = 0; si < 4; si++) {
      let [v, r1, c1, r2, c2, odr, odc, adr, adc] = outerCfg[si];
      if (!activeOuterSet.has(v)) {
        put(r1 + odr, c1 + odc, "M");
        put(r2 + odr, c2 + odc, "M");
        continue;
      }
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      let sStart = sInit[v];
      if (v === 5 && bump5E) {
        const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, "PPP", v, sStart);
        const t1r = r1 + 9 * odr, t1c = c1 + 9 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 9 * odr, t2c = c2 + 9 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const sm = placeStraightOuterMiddle(
          placeWire, placeTurn, t1r, t1c, t2r, t2c, odr, odc, adr, adc, span, v, 1 - es, true, rng
        );
        const [er2, ec2] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - sm);
        if (er2 - odr !== r2 || ec2 - odc !== c2) throw new Error("5var bumped E leg2 error");
      } else if (v === 6 && oFlip[6] === 0) {
        // South x6 uses offset=6 ('PP' legs) so C2's exterior SW U-corner (+1,-1) has zero leak!
        const mb = pick(rng, blocks1Mod3(span));
        const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, "PP", v, sStart);
        const t1r = r1 + 6 * odr, t1c = c1 + 6 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 6 * odr, t2c = c2 + 6 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - es);
        if (er + adr !== t2r || ec + adc !== t2c) throw new Error("5var outer S alignment error");
        const [er2, ec2] = placeWire(t2r - odr, t2c - odc, -odr, -odc, "PP", v, 1 - sm);
        if (er2 - odr !== r2 || ec2 - odc !== c2) throw new Error("5var outer S leg2 error");
      } else if (oFlip[v] === 0 && sideStyle[si] === "pitch1") {
        if (si === 0) {
          placeOuterPitch1Dip(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, dxW, v, sStart);
        } else if (si === 3) {
          // West x7 C3 -> C4 (d1 = dyS = 10, d2 = dyN = 13)
          placeOuterPitch1Dip(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, dyS, v, sStart);
        } else {
          // East x5 C2 -> C1 (reversed: d1 = dyS = 10, d2 = dyN = 13, flip=0 so sStart identical!)
          placeOuterPitch1Dip(put, placeWire, placeTurn, r2, c2, r1, c1, odr, odc, -adr, -adc, dyS, v, sStart);
        }
        usedPitches.add(1);
      } else if (oFlip[v] === 0 && sideStyle[si] === "pitch2") {
        const sAtEnd = si === 0 && dxW === 4 ? true : rng() < 0.5;
        placeOuterPitch2(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, v, sStart, sAtEnd);
        usedPitches.add(2);
      } else if (oFlip[v] === 0) {
        const mb = pick(rng, blocks1Mod3(span));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [er, ec, sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - sStart);
        if (er + adr !== t2r || ec + adc !== t2c) throw new Error("5var outer straight alignment error");
        const s2 = 1 - sm;
        put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
        put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
        put(r2 + odr, c2 + odc, { v, s: s2 });
      } else {
        // Keep North staircase starting at C4 (rev=false) when x0 staircase splitter is at c0 + 6!
        const rev = v === 4 && st0 === 1 ? false : rng() < 0.5;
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

    // Verified 100%-openable diagonal wire x8 across the 10x13 SE quadrant (C0 -> C2, flips sign)
    const L = (dr, dc, val) => put(r0 + dr, c0 + dc, val);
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

    return { H, W, g, gateCoords, wirePitches: Array.from(usedPitches).sort((a, b) => a - b) };
  }

  // 5-var Roof-Sharing Parallel-Chord Compiler (pitch=1 touching OR pitch=2 1-clue-row bus on North + SE diag x8!)
  //   Outer wires: x4 (C4(N)--C1(N)), x6 (C2(S)--C3(S), off=6), and North parallel chord x7 (C3(W)--C1(E))!
  function generateRandomSAT5VarChord(rng, difficulty = "hard") {
    const diff = difficulty === "normal" ? "normal" : "hard";
    const activeOuter = [4, 6, 7];
    const activeVars = [0, 1, 2, 3, 4, 6, 7, 8];
    const nVars = activeVars.length;
    const busPitch = rng() < 0.55 ? 1 : 2;
    const cflip = busPitch === 2 ? 1 : 0;

    for (let tries = 0; tries < 25000; tries++) {
      const sInit = Array.from({ length: 9 }, () => (rng() < 0.5 ? 1 : 0));
      const c0Lits = [0, 1, 2, 3, 8].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 7, s: sInit[7] ^ cflip },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 },
        { v: 6, s: sInit[6] },
        { v: 8, s: sInit[8] ^ 1 },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 },
        { v: 3, s: sInit[3] ^ 1 },
        { v: 6, s: sInit[6] },
        { v: 7, s: sInit[7] },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 4, s: sInit[4] },
      ];

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const ks = gateLits.map((lits) => {
        if (lits.length === 5) return pick(rng, [2, 3]);
        if (lits.length === 4) return pick(rng, [1, 2, 2, 3]);
        return pick(rng, [1, 2]);
      });
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const wireWeights = Array(9).fill(0);
      wireWeights[4] = sInit[4] ? 1 : -1;
      wireWeights[6] = sInit[6] ? 1 : -1;
      wireWeights[7] = cflip ? 0 : (sInit[7] ? 1 : -1);

      const sols = [];
      const totalMasks = 1 << nVars;
      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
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
      if (sols.length !== 1 && sols.length !== 2) continue;

      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;

      const tryIdxs = sols.length === 2 ? (rng() < 0.5 ? [0, 1] : [1, 0]) : [0];
      let chosenIdx = -1;
      let chosenDrops = null;
      for (const si of tryIdxs) {
        const targetWeight = weightOf(sols[si]);
        const dropCounts = [];
        let nonRedundant = 0;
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
                if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
              }
              if (sum !== k) { ok = false; break; }
            }
            if (ok) { cnt++; if (cnt >= 2) break; }
          }
          if (cnt >= 2) nonRedundant++;
          dropCounts.push(cnt);
        }
        if (nonRedundant === 5) {
          chosenIdx = si;
          chosenDrops = dropCounts;
          break;
        }
      }
      if (chosenIdx < 0) continue;

      const pairwiseForced = countPairwiseForced(clauses);
      if (diff === "hard" && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        if (runUnitProp(cnf, new Map([[v, 0]])) === null || runUnitProp(cnf, new Map([[v, 1]])) === null) {
          lookahead1Forced++;
        }
      }

      return {
        circuitKind: "5var-chord",
        numVars: 9,
        difficulty: diff,
        activeOuter,
        activeVars,
        sInit,
        oFlip: { 4: 0, 6: 0, 7: cflip },
        busPitch,
        ks,
        clauses,
        sols,
        solIdx: chosenIdx,
        chosenSol: sols[chosenIdx],
        dropCounts: chosenDrops,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} 5-var chord SAT formula`);
  }

  function build5VarChordBoardFromSAT(sat, rng) {
    const { sInit, busPitch = 1 } = sat;
    const dyN = 7, dyS = 10, dxW = 4, dxE = 13;
    const padN = busPitch === 2 ? 10 : 12;
    const padS = 9;
    const padW = 8;
    const padE = busPitch === 2 ? 14 : 8;

    const H = padN + dyN + dyS + 1 + padS;
    const W = padW + dxW + dxE + 1 + padE;
    const rTop = padN, r0 = padN + dyN, rBot = r0 + dyS;
    const cLeft = padW, c0 = padW + dxW, cRight = c0 + dxE;

    const g = Array.from({ length: H }, () => Array(W).fill("."));
    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`5varChord OOB (${r},${c})`);
      const cur = g[r][c];
      if (cur !== ".") {
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`5varChord collision at (${r},${c})`);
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
          put(r, c, { v, s }); r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s }); er = r; ec = c; es = s; r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s }); put(r + pr, c + pc, "M"); put(r - pr, c - pc, "M");
          er = r; ec = c; es = s; r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }
    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }

    const gateCoords = [[r0, c0], [rTop, cRight], [rBot, cRight], [rBot, cLeft], [rTop, cLeft]];
    put(r0 - 1, c0 + 1, "M"); put(r0 + 1, c0 - 1, "M");
    put(rBot - 1, cRight + 1, "M"); put(rBot + 1, cRight + 1, "M");
    for (const [gr, gc, [ur, uc]] of [
      [rTop, cRight, [1, -1]], [rBot, cLeft, [-1, 1]], [rTop, cLeft, [1, 1]],
    ]) {
      for (const dr of [-1, 1]) for (const dc of [-1, 1]) {
        if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
      }
    }

    for (let dirIdx = 0; dirIdx < 4; dirIdx++) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr, rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const lSpan = [dxW, dyN, dxE, dyS][dirIdx];
      const rSpan = [dxE, dyS, dxW, dyN][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);
      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), dirIdx, sInit[dirIdx]);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((lSpan - 1) / 3), dirIdx, sInit[dirIdx]);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rSpan - 1) / 3), dirIdx, sInit[dirIdx]);
    }

    // Cap unused ports: C4(W) and C2(E)
    put(rTop, cLeft - 1, "M");
    put(rBot, cRight + 1, "M");

    const hSpan = cRight - cLeft - 1;
    // South x6 at offset=6 ("PP" legs for C2 exterior SW U-corner)
    {
      const s6 = sInit[6];
      const [, , es] = placeWire(rBot + 1, cRight, 1, 0, "PP", 6, s6);
      placeTurn(rBot + 6, cRight, 1, 0, 0, -1);
      placeTurn(rBot + 6, cLeft, 0, -1, -1, 0);
      const [, , sm] = placeWire(rBot + 6, cRight - 1, 0, -1, pick(rng, blocks1Mod3(hSpan)), 6, 1 - es);
      placeWire(rBot + 5, cLeft, -1, 0, "PP", 6, 1 - sm);
    }

    // North x4 + Parallel Chord x7 at busPitch (1 = roof-sharing touching, 2 = 1 clue row)
    const s4 = sInit[4], s7 = sInit[7];
    if (busPitch === 1) {
      let curS = s4;
      put(rTop - 1, cLeft, { v: 4, s: s4 });
      put(rTop - 3, cLeft, { v: 4, s: 1 - s4 });
      put(rTop - 4, cLeft, { v: 4, s: s4 });
      placeTurn(rTop - 5, cLeft, -1, 0, 0, 1);
      [, , curS] = placeWire(rTop - 5, cLeft + 1, 0, 1, "PS", 4, 1 - curS);
      placeTurn(rTop - 5, cLeft + 5, 0, 1, -1, 0);
      [, , curS] = placeWire(rTop - 6, cLeft + 5, -1, 0, "P", 4, 1 - curS);
      put(rTop - 8, cLeft + 4, "M");
      const pureLen = cRight - (cLeft + 5) - 1;
      [, , curS] = placeWire(rTop - 8, cLeft + 6, 0, 1, "P".repeat((pureLen + 1) / 3), 4, 1 - curS);
      put(rTop - 8, cRight + 1, "M");
      const [, , esR] = placeWire(rTop - 7, cRight, 1, 0, "PP", 4, 1 - curS);
      put(rTop - 1, cRight, { v: 4, s: 1 - esR });

      put(rBot, cLeft - 1, { v: 7, s: s7 });
      put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
      put(rBot, cLeft - 4, { v: 7, s: s7 });
      placeTurn(rBot, cLeft - 5, 0, -1, -1, 0);
      const upSpan = rBot - (rTop - 9) - 1;
      [, , curS] = placeWire(rBot - 1, cLeft - 5, -1, 0, pick(rng, blocks1Mod3(upSpan)), 7, 1 - s7);
      placeTurn(rTop - 9, cLeft - 5, -1, 0, 0, 1);
      const topSpan = (cRight + 5) - (cLeft - 5) - 1;
      [, , curS] = placeWire(rTop - 9, cLeft - 4, 0, 1, "P".repeat((topSpan + 1) / 3), 7, 1 - curS);
      placeTurn(rTop - 9, cRight + 5, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 8, cRight + 5, 1, 0, "PPP", 7, 1 - curS);
      placeTurn(rTop, cRight + 5, 1, 0, 0, -1);
      const s2 = 1 - curS;
      put(rTop, cRight + 4, { v: 7, s: s2 });
      put(rTop, cRight + 3, { v: 7, s: 1 - s2 });
      put(rTop, cRight + 1, { v: 7, s: s2 });
    } else {
      const p4 = (hSpan - 1) / 3;
      const mb4 = "S" + "P".repeat(p4);
      put(rTop - 1, cLeft, { v: 4, s: s4 });
      put(rTop - 3, cLeft, { v: 4, s: 1 - s4 });
      put(rTop - 4, cLeft, { v: 4, s: s4 });
      placeTurn(rTop - 5, cLeft, -1, 0, 0, 1);
      placeTurn(rTop - 5, cRight, 0, 1, 1, 0);
      const [, , sm4] = placeWire(rTop - 5, cLeft + 1, 0, 1, mb4, 4, 1 - s4);
      const s42 = 1 - sm4;
      put(rTop - 4, cRight, { v: 4, s: s42 });
      put(rTop - 3, cRight, { v: 4, s: 1 - s42 });
      put(rTop - 1, cRight, { v: 4, s: s42 });

      put(rBot, cLeft - 1, { v: 7, s: s7 });
      put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
      put(rBot, cLeft - 4, { v: 7, s: s7 });
      placeTurn(rBot, cLeft - 5, 0, -1, -1, 0);
      const upSpan = rBot - (rTop - 7) - 1;
      let curS;
      [, , curS] = placeWire(rBot - 1, cLeft - 5, -1, 0, "P".repeat((upSpan + 1) / 3), 7, 1 - s7);
      placeTurn(rTop - 7, cLeft - 5, -1, 0, 0, 1);
      const cE1 = cRight + 8;
      const topSpan = cE1 - (cLeft - 5) - 1;
      [, , curS] = placeWire(rTop - 7, cLeft - 4, 0, 1, "P".repeat((topSpan + 1) / 3), 7, 1 - curS);
      placeTurn(rTop - 7, cE1, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 6, cE1, 1, 0, "S", 7, 1 - curS);
      placeTurn(rTop - 5, cE1, 1, 0, 0, 1);
      [, , curS] = placeWire(rTop - 5, cE1 + 1, 0, 1, "P", 7, 1 - curS);
      const cDrop = cE1 + 3;
      placeTurn(rTop - 5, cDrop, 0, 1, 1, 0);
      [, , curS] = placeWire(rTop - 4, cDrop, 1, 0, "SP", 7, 1 - curS);
      placeTurn(rTop, cDrop, 1, 0, 0, -1);
      placeWire(rTop, cDrop - 1, 0, -1, "PPPS", 7, 1 - curS);
    }

    // SE diagonal wire x8 (C0 -> C2)
    const L = (dr, dc, val) => put(r0 + dr, c0 + dc, val);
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

    return { H, W, g, gateCoords, wirePitches: [busPitch] };
  }

  // =========================================================================
  // MILESTONE 3 CIRCUITS:
  //   #4: 6-variable single-cell gate (dual 10x13 SE + NW diagonals into C0)
  //   #6: Weighted / repeated-variable 2*x5 gate (double-entry mirror fork at C1)
  // =========================================================================
  function generateRandomSAT6Var(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const outerPool =
      diff === "evil"
        ? [[4, 5, 6, 7]]
        : diff === "normal"
        ? [[5, 7], [4, 5], [4, 7]]
        : [[5, 7], [4, 5, 7]];

    for (let tries = 0; tries < 25000; tries++) {
      const activeOuter = pick(rng, outerPool);
      const oSet = new Set(activeOuter);
      const activeVars = [0, 1, 2, 3, ...activeOuter, 8, 9];
      const nVars = activeVars.length;
      const oFlip = {};
      for (const v of activeOuter) oFlip[v] = 0;
      const sInit = Array.from({ length: 10 }, () => (rng() < 0.5 ? 1 : 0));

      // Dual 180-deg opposite 10x13 diagonals: x8 SE (C0->C2) and x9 NW (C0->C4)
      const c0Lits = [0, 1, 2, 3, 8, 9].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 },
        { v: 8, s: sInit[8] ^ 1 },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 },
        { v: 3, s: sInit[3] ^ 1 },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 9, s: sInit[9] ^ 1 },
      ];
      if (oSet.has(4)) { c4Lits.push({ v: 4, s: sInit[4] }); c1Lits.push({ v: 4, s: sInit[4] }); }
      if (oSet.has(5)) { c1Lits.push({ v: 5, s: sInit[5] }); c2Lits.push({ v: 5, s: sInit[5] }); }
      if (oSet.has(6)) { c2Lits.push({ v: 6, s: sInit[6] }); c3Lits.push({ v: 6, s: sInit[6] }); }
      if (oSet.has(7)) { c3Lits.push({ v: 7, s: sInit[7] }); c4Lits.push({ v: 7, s: sInit[7] }); }

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const ks = gateLits.map((lits) => {
        if (lits.length === 6) return pick(rng, [2, 3, 3, 4]);
        if (lits.length === 5) return pick(rng, [2, 3]);
        if (lits.length === 4) return pick(rng, [1, 2, 2, 3]);
        if (lits.length === 3) return pick(rng, [1, 2]);
        return 1;
      });
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const wireWeights = Array(10).fill(0);
      for (const v of activeOuter) wireWeights[v] = sInit[v] ? 1 : -1;

      const sols = [];
      const totalMasks = 1 << nVars;
      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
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
      if (sols.length !== 1 && sols.length !== 2) continue;

      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;

      const tryIdxs = sols.length === 2 ? (rng() < 0.5 ? [0, 1] : [1, 0]) : [0];
      let chosenIdx = -1;
      let chosenDrops = null;
      for (const si of tryIdxs) {
        const targetWeight = weightOf(sols[si]);
        const dropCounts = [];
        let nonRedundant = 0;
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
                if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
              }
              if (sum !== k) { ok = false; break; }
            }
            if (ok) { cnt++; if (cnt >= 2) break; }
          }
          if (cnt >= 2) nonRedundant++;
          dropCounts.push(cnt);
        }
        if (nonRedundant === 5) {
          chosenIdx = si;
          chosenDrops = dropCounts;
          break;
        }
      }
      if (chosenIdx < 0) continue;

      const pairwiseForced = countPairwiseForced(clauses);
      if ((diff === "hard" || diff === "evil") && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        if (runUnitProp(cnf, new Map([[v, 0]])) === null || runUnitProp(cnf, new Map([[v, 1]])) === null) {
          lookahead1Forced++;
        }
      }
      if (diff === "evil" && lookahead1Forced > 0) continue;

      return {
        circuitKind: "6var",
        numVars: 10,
        difficulty: diff,
        activeOuter,
        activeVars,
        sInit,
        oFlip,
        ks,
        clauses,
        sols,
        solIdx: chosenIdx,
        chosenSol: sols[chosenIdx],
        dropCounts: chosenDrops,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} 6-variable SAT formula`);
  }

  function build6VarBoardFromSAT(sat, rng, bump5E = false) {
    const { activeOuter, sInit } = sat;
    const activeOuterSet = new Set(activeOuter);
    const dyN = 10, dxE = 13, dyS = 10, dxW = 13;

    // Choose pitch=1 floor dips on North x4 / South x6 and pitch=2 on East x5 / West x7:
    //   - North x4 (dxW=dxE=13) always uses padN=9 ("PP" legs) -> supports pitch=1 floor dip at ZERO size cost!
    //   - South x6 (Evil, dxW=dxE=13) supports pitch=1 floor dip when West x7 is off5 (avoids NW seal when N=off6, S=p1, W=p2).
    //   - East x5 / West x7 support pitch=2 (keeping >= 1 entry door on 4-outer Evil boards).
    const sideStyle = ["off6", "off5", "off6", "off5"];
    if (activeOuterSet.has(4) && rng() < 0.65) sideStyle[0] = "pitch1";
    const is4Outer = activeOuterSet.size === 4;
    if (!bump5E) {
      if (is4Outer) {
        // Keep >= 1 of {E, W} as off5 entry door on Evil!
        const r = rng();
        if (r < 0.4) sideStyle[1] = "pitch2";
        else if (r < 0.8) sideStyle[3] = "pitch2";
      } else {
        const order = rng() < 0.5 ? [1, 3] : [3, 1];
        for (const si of order) {
          const v = 4 + si;
          if (!activeOuterSet.has(v)) continue;
          if (rng() < 0.65) sideStyle[si] = "pitch2";
        }
      }
    }
    if (activeOuterSet.has(6) && (sideStyle[3] !== "pitch2" || sideStyle[0] === "pitch1") && rng() < 0.55) {
      sideStyle[2] = "pitch1";
    }

    const padN = activeOuterSet.has(4) ? 9 : 3;
    const padS = activeOuterSet.has(6) ? 9 : 3;
    const padE = !activeOuterSet.has(5) ? 3 : bump5E ? 12 : sideStyle[1] === "pitch2" ? 5 : 8;
    const padW = !activeOuterSet.has(7) ? 3 : sideStyle[3] === "pitch2" ? 5 : 8;

    const r0 = padN + dyN;
    const c0 = padW + dxW;
    const rTop = r0 - dyN;
    const rBot = r0 + dyS;
    const cLeft = c0 - dxW;
    const cRight = c0 + dxE;
    const H = rBot + padS + 1;
    const W = cRight + padE + 1;

    const g = Array.from({ length: H }, () => Array(W).fill("."));
    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`6var OOB (${r},${c})`);
      if (g[r][c] !== ".") {
        const cur = g[r][c];
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`6var collision at (${r},${c})`);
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
          put(r, c, { v, s }); r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s }); er = r; ec = c; es = s; r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s }); put(r + pr, c + pc, "M"); put(r - pr, c - pc, "M");
          er = r; ec = c; es = s; r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }
    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }

    const gateCoords = [[r0, c0], [rTop, cRight], [rBot, cRight], [rBot, cLeft], [rTop, cLeft]];
    // C0 (6-var): U=(-1,+1) NE, M=(+1,-1) SW, x8=(+1,+1) SE, x9=(-1,-1) NW
    put(r0 + 1, c0 - 1, "M");
    // C2 (up to 5-var): U=(+1,-1) exterior South, x8=(-1,-1) NW, M=(-1,+1) & (+1,+1)
    put(rBot - 1, cRight + 1, "M"); put(rBot + 1, cRight + 1, "M");
    // C4 (up to 5-var): U=(-1,+1) exterior North (180-deg mirror of C2!), x9=(+1,+1) SE, M=(-1,-1) & (+1,-1)
    put(rTop - 1, cLeft - 1, "M"); put(rTop + 1, cLeft - 1, "M");
    // C1, C3: interior U + 3 diagonal M's
    for (const [gr, gc, [ur, uc]] of [[rTop, cRight, [1, -1]], [rBot, cLeft, [-1, 1]]]) {
      for (const dr of [-1, 1]) for (const dc of [-1, 1]) {
        if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
      }
    }

    for (let dirIdx = 0; dirIdx < 4; dirIdx++) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr, rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const lSpan = [dxW, dyN, dxE, dyS][dirIdx];
      const rSpan = [dxE, dyS, dxW, dyN][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);
      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), dirIdx, sInit[dirIdx]);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((lSpan - 1) / 3), dirIdx, sInit[dirIdx]);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rSpan - 1) / 3), dirIdx, sInit[dirIdx]);
    }

    const outerCfg = [
      [4, rTop, cLeft, rTop, cRight, -1, 0, 0, 1],
      [5, rTop, cRight, rBot, cRight, 0, 1, 1, 0],
      [6, rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [7, rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ];
    const usedPitches = new Set();
    for (let si = 0; si < 4; si++) {
      const [v, r1, c1, r2, c2, odr, odc, adr, adc] = outerCfg[si];
      if (!activeOuterSet.has(v)) {
        put(r1 + odr, c1 + odc, "M");
        put(r2 + odr, c2 + odc, "M");
        continue;
      }
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      const sStart = sInit[v];
      if (v === 5 && bump5E) {
        const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, "PPP", v, sStart);
        const t1r = r1 + 9 * odr, t1c = c1 + 9 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 9 * odr, t2c = c2 + 9 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const sm = placeStraightOuterMiddle(
          placeWire, placeTurn, t1r, t1c, t2r, t2c, odr, odc, adr, adc, span, v, 1 - es, true, rng
        );
        placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - sm);
      } else if ((v === 4 || v === 6) && sideStyle[si] === "pitch1") {
        placeOuterPitch1Dip(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, 13, v, sStart);
        usedPitches.add(1);
      } else if (v === 4 || v === 6) {
        // North x4 and South x6 use "PP" legs (offset=6) so C4/C2 exterior U-corners have zero leak!
        const mb = pick(rng, blocks1Mod3(span));
        const [, , es] = placeWire(r1 + odr, c1 + odc, odr, odc, "PP", v, sStart);
        const t1r = r1 + 6 * odr, t1c = c1 + 6 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 6 * odr, t2c = c2 + 6 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [, , sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - es);
        placeWire(t2r - odr, t2c - odc, -odr, -odc, "PP", v, 1 - sm);
      } else if (sideStyle[si] === "pitch2") {
        placeOuterPitch2(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, v, sStart, rng() < 0.5);
        usedPitches.add(2);
      } else {
        const mb = pick(rng, blocks1Mod3(span));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [, , sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - sStart);
        const s2 = 1 - sm;
        put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
        put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
        put(r2 + odr, c2 + odc, { v, s: s2 });
      }
    }

    // Dual 180-deg opposite 10x13 diagonals: x8 SE (+1,+1 -> C2) and x9 NW (-1,-1 -> C4)
    const placeDiag = (rSign, cSign, v, sDiag) => {
      const L = (dr, dc, val) => put(r0 + rSign * dr, c0 + cSign * dc, val);
      L(1, 1, { v, s: sDiag }); L(2, 2, { v, s: 1 - sDiag }); L(1, 3, "M"); L(2, 3, "M");
      L(4, 2, { v, s: sDiag }); L(5, 2, { v, s: 1 - sDiag });
      L(7, 2, "M"); L(6, 1, "M");
      L(6, 3, { v, s: sDiag }); L(5, 3, "M"); L(7, 3, "M");
      L(6, 5, { v, s: 1 - sDiag }); L(6, 6, { v, s: sDiag });
      L(6, 8, "M"); L(5, 7, "M");
      L(7, 7, { v, s: 1 - sDiag }); L(7, 6, "M"); L(7, 8, "M");
      L(9, 7, "M"); L(8, 6, "M");
      L(8, 8, { v, s: sDiag }); L(8, 9, { v, s: 1 - sDiag });
      L(8, 11, { v, s: sDiag }); L(9, 12, { v, s: 1 - sDiag }); L(7, 11, "M"); L(7, 12, "M");
    };
    placeDiag(1, 1, 8, sInit[8]);
    placeDiag(-1, -1, 9, sInit[9]);

    return { H, W, g, gateCoords, wirePitches: Array.from(usedPitches).sort((a, b) => a - b) };
  }

  // 6-var West Roof-Sharing Parallel-Chord Compiler (33x40 tight!):
  //   Outer wires: West x4 (C1(N)--C3(S)) touching West x7 (C3(W)--C4(W)) skin-to-skin (pitch=1),
  //   PLUS East x5 (C1(E)--C2(E)) at pitch=2, PLUS dual 10x13 diagonals x8 (SE) & x9 (NW)!
  function generateRandomSAT6VarChord(rng, difficulty = "hard") {
    const diff = difficulty === "normal" ? "normal" : "hard";
    const activeOuter = [4, 5, 7];
    const activeVars = [0, 1, 2, 3, 4, 5, 7, 8, 9];
    const nVars = activeVars.length;

    for (let tries = 0; tries < 25000; tries++) {
      const sInit = Array.from({ length: 10 }, () => (rng() < 0.5 ? 1 : 0));
      const c0Lits = [0, 1, 2, 3, 8, 9].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 5, s: sInit[5] },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 },
        { v: 5, s: sInit[5] },
        { v: 8, s: sInit[8] ^ 1 },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 },
        { v: 3, s: sInit[3] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 7, s: sInit[7] },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 7, s: sInit[7] },
        { v: 9, s: sInit[9] ^ 1 },
      ];

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const ks = gateLits.map((lits) =>
        lits.length === 6 ? pick(rng, [2, 3, 3, 4]) : pick(rng, [1, 2, 2, 3])
      );
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const wireWeights = Array(10).fill(0);
      for (const v of activeOuter) wireWeights[v] = sInit[v] ? 1 : -1;

      const sols = [];
      const totalMasks = 1 << nVars;
      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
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
      if (sols.length !== 1 && sols.length !== 2) continue;

      const weightOf = (a) => {
        let w = 0;
        for (const v of activeVars) w += wireWeights[v] * a[v];
        return w;
      };
      if (sols.length === 2 && weightOf(sols[0]) === weightOf(sols[1])) continue;

      const tryIdxs = sols.length === 2 ? (rng() < 0.5 ? [0, 1] : [1, 0]) : [0];
      let chosenIdx = -1;
      let chosenDrops = null;
      for (const si of tryIdxs) {
        const targetWeight = weightOf(sols[si]);
        const dropCounts = [];
        let nonRedundant = 0;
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
                if (((mask >> activeVars.indexOf(lits[j].v)) & 1) === lits[j].s) sum++;
              }
              if (sum !== k) { ok = false; break; }
            }
            if (ok) { cnt++; if (cnt >= 2) break; }
          }
          if (cnt >= 2) nonRedundant++;
          dropCounts.push(cnt);
        }
        if (nonRedundant === 5) {
          chosenIdx = si;
          chosenDrops = dropCounts;
          break;
        }
      }
      if (chosenIdx < 0) continue;

      const pairwiseForced = countPairwiseForced(clauses);
      if (diff === "hard" && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        if (runUnitProp(cnf, new Map([[v, 0]])) === null || runUnitProp(cnf, new Map([[v, 1]])) === null) {
          lookahead1Forced++;
        }
      }

      return {
        circuitKind: "6var-chord",
        numVars: 10,
        difficulty: diff,
        activeOuter,
        activeVars,
        sInit,
        oFlip: { 4: 0, 5: 0, 7: 0 },
        ks,
        clauses,
        sols,
        solIdx: chosenIdx,
        chosenSol: sols[chosenIdx],
        dropCounts: chosenDrops,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} 6-var chord SAT formula`);
  }

  function build6VarChordBoardFromSAT(sat, rng) {
    const { sInit } = sat;
    const dyN = 10, dyS = 10, dxW = 13, dxE = 13;
    const useEastPitch2 = rng() < 0.7;
    const padN = 8, padS = 8, padW = 12, padE = useEastPitch2 ? 5 : 8;
    const r0 = padN + dyN, c0 = padW + dxW;
    const rTop = r0 - dyN, rBot = r0 + dyS, cLeft = c0 - dxW, cRight = c0 + dxE;
    const H = rBot + padS + 1, W = cRight + padE + 1;

    const g = Array.from({ length: H }, () => Array(W).fill("."));
    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`6varChord OOB (${r},${c})`);
      const cur = g[r][c];
      if (cur !== ".") {
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`6varChord collision at (${r},${c})`);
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
          put(r, c, { v, s }); r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s }); er = r; ec = c; es = s; r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s }); put(r + pr, c + pc, "M"); put(r - pr, c - pc, "M");
          er = r; ec = c; es = s; r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }
    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }

    const gateCoords = [[r0, c0], [rTop, cRight], [rBot, cRight], [rBot, cLeft], [rTop, cLeft]];
    put(r0 + 1, c0 - 1, "M");
    put(rBot - 1, cRight + 1, "M"); put(rBot + 1, cRight + 1, "M");
    put(rTop - 1, cLeft - 1, "M"); put(rTop + 1, cLeft - 1, "M");
    for (const [gr, gc, [ur, uc]] of [[rTop, cRight, [1, -1]], [rBot, cLeft, [-1, 1]]]) {
      for (const dr of [-1, 1]) for (const dc of [-1, 1]) {
        if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
      }
    }

    for (let dirIdx = 0; dirIdx < 4; dirIdx++) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr, rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const lSpan = [dxW, dyN, dxE, dyS][dirIdx];
      const rSpan = [dxE, dyS, dxW, dyN][dirIdx];
      const ps = (k, p, val) => put(r0 + k * dr + p * rdr, c0 + k * dc + p * rdc, val);
      ps(d, -1, "M"); ps(d, 0, "M"); ps(d, 1, "M");
      ps(d + 1, -1, "M"); ps(d + 1, 1, "M");
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), dirIdx, sInit[dirIdx]);
      ps(d - 1, 0, "M");
      placeWire(r0 + d * dr + 2 * ldr, c0 + d * dc + 2 * ldc, ldr, ldc, "P".repeat((lSpan - 1) / 3), dirIdx, sInit[dirIdx]);
      placeWire(r0 + d * dr + 2 * rdr, c0 + d * dc + 2 * rdc, rdr, rdc, "P".repeat((rSpan - 1) / 3), dirIdx, sInit[dirIdx]);
    }

    put(rTop - 1, cLeft, "M");  // Cap C4(N)
    put(rBot + 1, cRight, "M"); // Cap C2(S)

    // East x5: pitch=2 or off5
    {
      const s5 = sInit[5];
      if (useEastPitch2) {
        placeOuterPitch2(put, placeWire, placeTurn, rTop, cRight, rBot, cRight, 0, 1, 1, 0, 5, s5, rng() < 0.5);
      } else {
        const span = rBot - rTop - 1;
        put(rTop, cRight + 1, { v: 5, s: s5 });
        put(rTop, cRight + 3, { v: 5, s: 1 - s5 });
        put(rTop, cRight + 4, { v: 5, s: s5 });
        placeTurn(rTop, cRight + 5, 0, 1, 1, 0);
        placeTurn(rBot, cRight + 5, 1, 0, 0, -1);
        const [, , sm] = placeWire(rTop + 1, cRight + 5, 1, 0, pick(rng, blocks1Mod3(span)), 5, 1 - s5);
        const s52 = 1 - sm;
        put(rBot, cRight + 4, { v: 5, s: s52 });
        put(rBot, cRight + 3, { v: 5, s: 1 - s52 });
        put(rBot, cRight + 1, { v: 5, s: s52 });
      }
    }

    // West roof-sharing pitch=1 pair: x7 (cLeft-8) literally touching x4 (cLeft-9)!
    {
      const s7 = sInit[7];
      let cs = s7;
      put(rBot, cLeft - 1, { v: 7, s: s7 });
      put(rBot, cLeft - 3, { v: 7, s: 1 - s7 });
      put(rBot, cLeft - 4, { v: 7, s: s7 });
      placeTurn(rBot, cLeft - 5, 0, -1, -1, 0);
      [, , cs] = placeWire(rBot - 1, cLeft - 5, -1, 0, "PS", 7, 1 - cs);
      placeTurn(rBot - 5, cLeft - 5, -1, 0, 0, -1);
      [, , cs] = placeWire(rBot - 5, cLeft - 6, 0, -1, "P", 7, 1 - cs);
      put(rBot - 4, cLeft - 8, "M");
      const pureLen = (rBot - 5) - rTop - 1;
      [, , cs] = placeWire(rBot - 6, cLeft - 8, -1, 0, "P".repeat((pureLen + 1) / 3), 7, 1 - cs);
      put(rTop - 1, cLeft - 8, "M");
      [, , cs] = placeWire(rTop, cLeft - 7, 0, 1, "PP", 7, 1 - cs);
      put(rTop, cLeft - 1, { v: 7, s: 1 - cs });

      const s4 = sInit[4];
      cs = s4;
      put(rTop - 1, cRight, { v: 4, s: s4 });
      put(rTop - 3, cRight, { v: 4, s: 1 - s4 });
      put(rTop - 4, cRight, { v: 4, s: s4 });
      placeTurn(rTop - 5, cRight, -1, 0, 0, -1);
      const topSpan = cRight - (cLeft - 9) - 1;
      [, , cs] = placeWire(rTop - 5, cRight - 1, 0, -1, "P".repeat((topSpan - 1) / 3) + "S", 4, 1 - cs);
      placeTurn(rTop - 5, cLeft - 9, 0, -1, 1, 0);
      const downSpan = (rBot + 5) - (rTop - 5) - 1;
      [, , cs] = placeWire(rTop - 4, cLeft - 9, 1, 0, "P".repeat((downSpan + 1) / 3), 4, 1 - cs);
      placeTurn(rBot + 5, cLeft - 9, 1, 0, 0, 1);
      [, , cs] = placeWire(rBot + 5, cLeft - 8, 0, 1, "PPP", 4, 1 - cs);
      placeTurn(rBot + 5, cLeft, 0, 1, -1, 0);
      const s42 = 1 - cs;
      put(rBot + 4, cLeft, { v: 4, s: s42 });
      put(rBot + 3, cLeft, { v: 4, s: 1 - s42 });
      put(rBot + 1, cLeft, { v: 4, s: s42 });
    }

    const placeDiag = (rSign, cSign, v, sDiag) => {
      const L = (dr, dc, val) => put(r0 + rSign * dr, c0 + cSign * dc, val);
      L(1, 1, { v, s: sDiag }); L(2, 2, { v, s: 1 - sDiag }); L(1, 3, "M"); L(2, 3, "M");
      L(4, 2, { v, s: sDiag }); L(5, 2, { v, s: 1 - sDiag });
      L(7, 2, "M"); L(6, 1, "M");
      L(6, 3, { v, s: sDiag }); L(5, 3, "M"); L(7, 3, "M");
      L(6, 5, { v, s: 1 - sDiag }); L(6, 6, { v, s: sDiag });
      L(6, 8, "M"); L(5, 7, "M");
      L(7, 7, { v, s: 1 - sDiag }); L(7, 6, "M"); L(7, 8, "M");
      L(9, 7, "M"); L(8, 6, "M");
      L(8, 8, { v, s: sDiag }); L(8, 9, { v, s: 1 - sDiag });
      L(8, 11, { v, s: sDiag }); L(9, 12, { v, s: 1 - sDiag }); L(7, 11, "M"); L(7, 12, "M");
    };
    placeDiag(1, 1, 8, sInit[8]);
    placeDiag(-1, -1, 9, sInit[9]);

    const wirePitches = useEastPitch2 ? [1, 2] : [1];
    return { H, W, g, gateCoords, wirePitches };
  }

  function generateRandomSATWeighted(rng, difficulty = "hard") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const activeOuter = [4, 5, 6, 7];
    const activeVars = [0, 1, 2, 3, 4, 5, 6, 7];
    const nVars = activeVars.length;

    for (let tries = 0; tries < 25000; tries++) {
      // On Evil: {6:1,7:1} yields 128/2000 Pure SAT Evil (0 pairwise, 0 lookahead, nonRedundant=4)!
      // On Normal/Hard: {6:1,7:0} keeps tight box at 32x40 -> bad=0 inside 48x52!
      const oFlip =
        diff === "evil"
          ? { 4: 0, 5: 1, 6: 1, 7: 1 }
          : { 4: 0, 5: 1, 6: 1, 7: 0 };
      const sInit = Array.from({ length: 8 }, () => (rng() < 0.5 ? 1 : 0));

      // C1 receives 2*x5 via mirror-symmetric NE+SE double-entry fork; C2 receives ~x5!
      const c0Lits = [0, 1, 2, 3].map((v) => ({ v, s: sInit[v] }));
      const c1Lits = [
        { v: 0, s: sInit[0] ^ 1 },
        { v: 1, s: sInit[1] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 5, s: sInit[5] },
        { v: 5, s: sInit[5] },
      ];
      const c2Lits = [
        { v: 1, s: sInit[1] ^ 1 },
        { v: 2, s: sInit[2] ^ 1 },
        { v: 5, s: sInit[5] ^ 1 },
        { v: 6, s: sInit[6] },
      ];
      const c3Lits = [
        { v: 2, s: sInit[2] ^ 1 },
        { v: 3, s: sInit[3] ^ 1 },
        { v: 6, s: sInit[6] ^ oFlip[6] },
        { v: 7, s: sInit[7] },
      ];
      const c4Lits = [
        { v: 3, s: sInit[3] ^ 1 },
        { v: 0, s: sInit[0] ^ 1 },
        { v: 4, s: sInit[4] },
        { v: 7, s: sInit[7] ^ oFlip[7] },
      ];

      const gateLits = [c0Lits, c1Lits, c2Lits, c3Lits, c4Lits];
      const ks = gateLits.map((lits) =>
        lits.length === 5 ? pick(rng, [2, 3]) : pick(rng, [1, 2, 2, 3])
      );
      const clauses = gateLits.map((lits, i) => ({ k: ks[i], lits }));

      const sols = [];
      const totalMasks = 1 << nVars;
      for (let mask = 0; mask < totalMasks; mask++) {
        let ok = true;
        for (let ci = 0; ci < 5; ci++) {
          const { k, lits } = clauses[ci];
          let sum = 0;
          for (let j = 0; j < lits.length; j++) {
            if (((mask >> lits[j].v) & 1) === lits[j].s) sum++;
          }
          if (sum !== k) { ok = false; break; }
        }
        if (ok) {
          const a = {};
          for (let i = 0; i < nVars; i++) a[i] = (mask >> i) & 1;
          sols.push(a);
          if (sols.length > 2) break;
        }
      }
      if (sols.length !== 1) continue;

      const dropCounts = [];
      let nonRedundant = 0;
      for (let drop = 0; drop < 5; drop++) {
        let cnt = 0;
        for (let mask = 0; mask < totalMasks; mask++) {
          let ok = true;
          for (let ci = 0; ci < 5; ci++) {
            if (ci === drop) continue;
            const { k, lits } = clauses[ci];
            let sum = 0;
            for (let j = 0; j < lits.length; j++) {
              if (((mask >> lits[j].v) & 1) === lits[j].s) sum++;
            }
            if (sum !== k) { ok = false; break; }
          }
          if (ok) { cnt++; if (cnt >= 2) break; }
        }
        if (cnt >= 2) nonRedundant++;
        dropCounts.push(cnt);
      }
      if (nonRedundant < (diff === "evil" ? 4 : 5)) continue;

      const pairwiseForced = countPairwiseForced(clauses);
      if ((diff === "hard" || diff === "evil") && pairwiseForced > 0) continue;

      const cnf = [];
      for (const { k, lits } of clauses) cnf.push(...cnfForClause(k, lits));
      let lookahead1Forced = 0;
      for (const v of activeVars) {
        if (runUnitProp(cnf, new Map([[v, 0]])) === null || runUnitProp(cnf, new Map([[v, 1]])) === null) {
          lookahead1Forced++;
        }
      }
      if (diff === "evil" && lookahead1Forced > 0) continue;

      return {
        circuitKind: "weighted-2x",
        numVars: 8,
        difficulty: diff,
        activeOuter,
        activeVars,
        sInit,
        oFlip,
        ks,
        clauses,
        sols,
        solIdx: 0,
        chosenSol: sols[0],
        dropCounts,
        pairwiseForced,
        lookahead1Forced,
      };
    }
    throw new Error(`Failed to sample a ${diff} weighted-2x SAT formula`);
  }

  function buildWeightedBoardFromSAT(sat, rng, bump4N = false) {
    const { sInit, oFlip } = sat;

    // Choose North x4 style ("off6", "pitch1" floor dip with dxW=4,dxE=13, or "pitch2step" wide stepped pitch=2)
    // and West x7 style ("off5" or "pitch2" when oFlip[7] === 0)!
    let northStyle = "off6";
    let westStyle = "off5";
    if (!bump4N) {
      if (oFlip[7] === 0) {
        // Normal / Hard: West x7 supports pitch=2; North x4 supports pitch=1 floor dip & stepped pitch=2!
        const r = rng();
        if (r < 0.45) { northStyle = "pitch1"; westStyle = "pitch2"; }
        else if (r < 0.70) { northStyle = "pitch1"; westStyle = "off5"; }
        else if (r < 0.88) { northStyle = "off6"; westStyle = "pitch2"; }
        else { northStyle = "pitch2step"; westStyle = "off5"; }
      } else {
        // Evil (oFlip = {4:0, 5:1, 6:1, 7:1}): North x4 supports BOTH pitch=1 floor dip & stepped pitch=2!
        const r = rng();
        if (r < 0.45) northStyle = "pitch1";
        else if (r < 0.85) northStyle = "pitch2step";
        else northStyle = "off6";
      }
    }

    const dyN = 7, dyS = 7;
    const dxW = northStyle === "pitch1" ? 4 : 7;
    const dxE = northStyle === "pitch1" ? 13 : 7;
    const padN = bump4N ? 12 : northStyle === "pitch2step" ? 11 : 9;
    const padS = oFlip[6] ? 12 : 8;
    const padW = oFlip[7] ? 12 : westStyle === "pitch2" ? 5 : 8;
    const padE = 21;

    const r0 = padN + dyN;
    const c0 = padW + dxW;
    const rTop = r0 - dyN, rBot = r0 + dyS, cLeft = c0 - dxW, cRight = c0 + dxE;
    const H = rBot + padS + 1;
    const W = cRight + padE + 1;

    const g = Array.from({ length: H }, () => Array(W).fill("."));
    function put(r, c, val) {
      if (r < 0 || r >= H || c < 0 || c >= W) throw new Error(`W2x OOB (${r},${c})`);
      if (g[r][c] !== ".") {
        const cur = g[r][c];
        const same =
          cur === val ||
          (typeof cur === "object" && typeof val === "object" && cur.v === val.v && cur.s === val.s);
        if (!same) throw new Error(`W2x collision at (${r},${c})`);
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
          put(r, c, { v, s }); r += dr; c += dc; s = 1 - s;
          put(r, c, { v, s }); er = r; ec = c; es = s; r += dr; c += dc;
        } else if (b === "S") {
          put(r, c, { v, s }); put(r + pr, c + pc, "M"); put(r - pr, c - pc, "M");
          er = r; ec = c; es = s; r += dr; c += dc;
        }
      }
      return [er, ec, es];
    }
    function placeTurn(tr, tc, inDr, inDc, outDr, outDc) {
      put(tr + inDr, tc + inDc, "M");
      put(tr - outDr, tc - outDc, "M");
    }
    function placeSplitter(sr, sc, stemDr, stemDc) {
      const pr = -stemDc, pc = stemDr;
      put(sr + stemDr, sc + stemDc, "M");
      put(sr, sc, "M");
      put(sr + pr, sc + pc, "M");
      put(sr - pr, sc - pc, "M");
      put(sr - stemDr + pr, sc - stemDc + pc, "M");
      put(sr - stemDr - pr, sc - stemDc - pc, "M");
    }

    const gateCoords = [[r0, c0], [rTop, cRight], [rBot, cRight], [rBot, cLeft], [rTop, cLeft]];
    // C1 gets 2*x5 at (-1,+1) NE and (+1,+1) SE; C1(E) is M, C1(NW) is M, C1(SW) is U
    put(rTop, cRight + 1, "M");
    put(rTop - 1, cRight - 1, "M");
    for (const [gr, gc, [ur, uc]] of [
      [r0, c0, [-1, -1]], [rBot, cRight, [-1, -1]], [rBot, cLeft, [-1, 1]], [rTop, cLeft, [1, 1]],
    ]) {
      for (const dr of [-1, 1]) for (const dc of [-1, 1]) {
        if (dr !== ur || dc !== uc) put(gr + dr, gc + dc, "M");
      }
    }

    for (let dirIdx = 0; dirIdx < 4; dirIdx++) {
      const [dr, dc] = [[-1, 0], [0, 1], [1, 0], [0, -1]][dirIdx];
      const ldr = -dc, ldc = dr, rdr = dc, rdc = -dr;
      const d = [dyN, dxE, dyS, dxW][dirIdx];
      const lSpan = [dxW, dyN, dxE, dyS][dirIdx];
      const rSpan = [dxE, dyS, dxW, dyN][dirIdx];
      const sr = r0 + d * dr, sc = c0 + d * dc;
      placeSplitter(sr, sc, -dr, -dc);
      placeWire(r0 + dr, c0 + dc, dr, dc, "P".repeat((d - 1) / 3), dirIdx, sInit[dirIdx]);
      placeWire(sr + 2 * ldr, sc + 2 * ldc, ldr, ldc, "P".repeat((lSpan - 1) / 3), dirIdx, sInit[dirIdx]);
      placeWire(sr + 2 * rdr, sc + 2 * rdc, rdr, rdc, "P".repeat((rSpan - 1) / 3), dirIdx, sInit[dirIdx]);
    }

    const usedPitches = new Set();

    // North x4: pitch=1 floor dip, wide stepped pitch=2, or "PP"/"PPP" straight legs!
    {
      const s4 = sInit[4], span = cRight - cLeft - 1;
      if (northStyle === "pitch1") {
        placeOuterPitch1Dip(put, placeWire, placeTurn, rTop, cLeft, rTop, cRight, -1, 0, 0, 1, dxW, 4, s4);
        usedPitches.add(1);
      } else if (northStyle === "pitch2step") {
        // Starts at pitch=2 (rTop-2) from C4(N), steps up via "PP" -> "PP" -> "S" -> "P" -> "PP" into C1(N)
        let curS = s4;
        put(rTop - 1, cLeft, { v: 4, s: curS });
        placeTurn(rTop - 2, cLeft, -1, 0, 0, 1);
        [, , curS] = placeWire(rTop - 2, cLeft + 1, 0, 1, "SP", 4, 1 - curS);
        placeTurn(rTop - 2, cLeft + 5, 0, 1, -1, 0);
        [, , curS] = placeWire(rTop - 3, cLeft + 5, -1, 0, "PP", 4, 1 - curS);
        placeTurn(rTop - 8, cLeft + 5, -1, 0, 0, 1);
        [, , curS] = placeWire(rTop - 8, cLeft + 6, 0, 1, "PP", 4, 1 - curS);
        placeTurn(rTop - 8, cLeft + 11, 0, 1, 1, 0);
        [, , curS] = placeWire(rTop - 7, cLeft + 11, 1, 0, "S", 4, 1 - curS);
        placeTurn(rTop - 6, cLeft + 11, 1, 0, 0, 1);
        [, , curS] = placeWire(rTop - 6, cLeft + 12, 0, 1, "P", 4, 1 - curS);
        placeTurn(rTop - 6, cRight, 0, 1, 1, 0);
        placeWire(rTop - 5, cRight, 1, 0, "PP", 4, 1 - curS);
        usedPitches.add(2);
      } else {
        const legB = bump4N ? "PPP" : "PP";
        const off4 = bump4N ? 9 : 6;
        const [, , es] = placeWire(rTop - 1, cLeft, -1, 0, legB, 4, s4);
        placeTurn(rTop - off4, cLeft, -1, 0, 0, 1);
        placeTurn(rTop - off4, cRight, 0, 1, 1, 0);
        const [, , sm] = placeWire(rTop - off4, cLeft + 1, 0, 1, pick(rng, blocks1Mod3(span)), 4, 1 - es);
        placeWire(rTop - (off4 - 1), cRight, 1, 0, legB, 4, 1 - sm);
      }
    }

    // South x6 and West x7 (pitch=2, straight, or 2-step flip staircase)
    for (let [v, r1, c1, r2, c2, odr, odc, adr, adc] of [
      [6, rBot, cRight, rBot, cLeft, 1, 0, 0, -1],
      [7, rBot, cLeft, rTop, cLeft, 0, -1, -1, 0],
    ]) {
      const span = Math.abs(r2 - r1) + Math.abs(c2 - c1) - 1;
      let sStart = sInit[v];
      if (oFlip[v] === 0 && v === 7 && westStyle === "pitch2") {
        placeOuterPitch2(put, placeWire, placeTurn, r1, c1, r2, c2, odr, odc, adr, adc, v, sStart, rng() < 0.5);
        usedPitches.add(2);
      } else if (oFlip[v] === 0) {
        const mb = pick(rng, blocks1Mod3(span));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        const t1r = r1 + 5 * odr, t1c = c1 + 5 * odc;
        placeTurn(t1r, t1c, odr, odc, adr, adc);
        const t2r = r2 + 5 * odr, t2c = c2 + 5 * odc;
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        const [, , sm] = placeWire(t1r + adr, t1c + adc, adr, adc, mb, v, 1 - sStart);
        const s2 = 1 - sm;
        put(r2 + 4 * odr, c2 + 4 * odc, { v, s: s2 });
        put(r2 + 3 * odr, c2 + 3 * odc, { v, s: 1 - s2 });
        put(r2 + odr, c2 + odc, { v, s: s2 });
      } else {
        const rev = rng() < 0.5;
        if (rev) {
          [r1, c1, r2, c2, adr, adc] = [r2, c2, r1, c1, -adr, -adc];
          sStart = 1 - sStart;
        }
        const seg3 = pick(rng, blocks1Mod3(span - 6));
        put(r1 + odr, c1 + odc, { v, s: sStart });
        put(r1 + 3 * odr, c1 + 3 * odc, { v, s: 1 - sStart });
        put(r1 + 4 * odr, c1 + 4 * odc, { v, s: sStart });
        let curR = r1 + 5 * odr, curC = c1 + 5 * odc, curS = sStart, er, ec;
        placeTurn(curR, curC, odr, odc, adr, adc);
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
        placeTurn(t2r, t2c, adr, adc, -odr, -odc);
        placeWire(t2r - odr, t2c - odc, -odr, -odc, "PPP", v, 1 - curS);
      }
    }

    // Mirror-symmetric double-entry 2*x5 fork into C1(NE, SE) + East stem into C2(E)
    const sr = rTop, sc = cRight + 12;
    const sArm = 1 - sInit[5];
    placeSplitter(sr, sc, 0, 1);
    for (const rSign of [-1, 1]) {
      let [, , cs] = placeWire(sr + 2 * rSign, sc, rSign, 0, "P", 5, sArm);
      placeTurn(sr + 4 * rSign, sc, rSign, 0, 0, -1);
      [, , cs] = placeWire(sr + 4 * rSign, sc - 1, 0, -1, "PP", 5, 1 - cs);
      placeTurn(sr + 4 * rSign, cRight + 6, 0, -1, -rSign, 0);
      [, , cs] = placeWire(sr + 3 * rSign, cRight + 6, -rSign, 0, "P", 5, 1 - cs);
      placeTurn(sr + 1 * rSign, cRight + 6, -rSign, 0, 0, -1);
      placeWire(sr + 1 * rSign, cRight + 5, 0, -1, "PP", 5, 1 - cs);
    }
    const [, eStemC, esStem] = placeWire(sr, sc + 2, 0, 1, "PS", 5, 1 - sArm);
    const cTurn = eStemC + 1;
    placeTurn(sr, cTurn, 0, 1, 1, 0);
    const [, , esV] = placeWire(sr + 1, cTurn, 1, 0, pick(rng, blocks1Mod3(rBot - sr - 1)), 5, 1 - esStem);
    placeTurn(rBot, cTurn, 1, 0, 0, -1);
    // Exact 17-cell pure-P horizontal return into C2(E) (blocks1Mod3 only targets 1 mod 3!)
    placeWire(rBot, cTurn - 1, 0, -1, "PPPPPP", 5, 1 - esV);

    return { H, W, g, gateCoords, wirePitches: Array.from(usedPitches).sort((a, b) => a - b) };
  }

  function orientBoard(raw, flipH, flipV) {
    let { H, W, g, gateCoords, wirePitches = [] } = raw;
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
    return { H, W, g: fg, gateCoords: fGates, wirePitches };
  }

  function getTargetBoardSize(difficulty = "hard", gateMode = "5") {
    const diff = difficulty === "normal" || difficulty === "evil" ? difficulty : "hard";
    const gm =
      gateMode === "4" ||
      gateMode === "6" ||
      gateMode === "weighted" ||
      gateMode === "mixed"
        ? gateMode
        : "5";
    if (gm === "4") {
      if (diff === "normal") return { rows: 27, cols: 30 };
      if (diff === "hard") return { rows: 36, cols: 40 };
      return { rows: 36, cols: 45 };
    }
    if (gm === "6") {
      if (diff === "normal") return { rows: 34, cols: 45 };
      if (diff === "hard") return { rows: 37, cols: 45 };
      return { rows: 41, cols: 45 };
    }
    if (gm === "weighted") {
      if (diff === "evil") return { rows: 38, cols: 51 };
      return { rows: 38, cols: 48 };
    }
    if (gm === "mixed") {
      if (diff === "normal") return { rows: 29, cols: 36 };
      if (diff === "hard") return { rows: 37, cols: 43 };
      return { rows: 41, cols: 46 };
    }
    if (diff === "normal") return { rows: 29, cols: 36 };
    if (diff === "hard") return { rows: 37, cols: 43 };
    return { rows: 38, cols: 46 };
  }

  // Computes which 0-cells of rawBoard yield a 100% deterministic single-click cascade.
  // Tests only 1 representative cell per 0-cell connected component (~1ms total!).
  function computeOkZeroMask(raw, sol) {
    const { H, W, g } = raw;
    const mines = Array.from({ length: H }, (_, r) =>
      Array.from({ length: W }, (_, c) => {
        const x = g[r][c];
        if (x === "M") return 1;
        if (typeof x === "object" && x.v !== undefined) return sol[x.v] === x.s ? 1 : 0;
        return 0;
      })
    );
    const nums = computeNumbers(H, W, mines);
    const vis = Array.from({ length: H }, () => new Uint8Array(W));
    const ok0 = Array.from({ length: H }, () => new Uint8Array(W));
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (g[r][c] === "." && nums[r][c] === 0 && !vis[r][c]) {
          const q = [[r, c]];
          vis[r][c] = 1;
          for (let qi = 0; qi < q.length; qi++) {
            const [cr, cc] = q[qi];
            for (let dr = -1; dr <= 1; dr++) {
              for (let dc = -1; dc <= 1; dc++) {
                if (dr === 0 && dc === 0) continue;
                const nr = cr + dr, nc = cc + dc;
                if (nr >= 0 && nr < H && nc >= 0 && nc < W && !vis[nr][nc] && g[nr][nc] === "." && nums[nr][nc] === 0) {
                  vis[nr][nc] = 1;
                  q.push([nr, nc]);
                }
              }
            }
          }
          let isOk = false;
          try {
            isOk = verifySingleClickCascade(H, W, g, nums, mines, [r, c], false).ok;
          } catch (_e) {
            isOk = false;
          }
          if (isOk) {
            for (let qi = 0; qi < q.length; qi++) ok0[q[qi][0]][q[qi][1]] = 1;
          }
        }
      }
    }
    return ok0;
  }

  // Returns up to maxResults valid (rot, flipH, flipV, offR, offC) embeddings of rawBoard inside
  // targetH x targetW such that startCell [sr, sc] lands in a proven 100%-openable 0-cell (or outer moat)!
  function findEmbeddingsForStartCell(raw, targetH, targetW, startCell, sol, rng, maxResults = 8) {
    const [cr, cc] = startCell;
    // Fast-path: border clicks (within the 2-cell outer moat) always land outside the tight circuit box!
    const isBorderClick = cr < 2 || cr >= targetH - 2 || cc < 2 || cc >= targetW - 2;
    const ok0 = sol && !isBorderClick ? computeOkZeroMask(raw, sol) : null;
    // Build trimmed tight box of rawBoard, and test both (0 deg) and (90 deg transposed) orientations!
    function extractTight(src) {
      const { H, W, g, gateCoords } = src;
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
      const boxG = Array.from({ length: boxH }, (_, r) =>
        Array.from({ length: boxW }, (_, c) => g[minR + r][minC + c])
      );
      const boxGates = gateCoords.map(([gr, gc]) => [gr - minR, gc - minC]);
      const occ = Array.from({ length: boxH }, (_, r) =>
        Array.from({ length: boxW }, (_, c) => {
          const rr = r + minR, cc = c + minC;
          return g[rr][cc] !== "." || gateSet.has(`${rr},${cc}`);
        })
      );
      const boxOk0 = ok0
        ? Array.from({ length: boxH }, (_, r) => Array.from({ length: boxW }, (_, c) => ok0[minR + r][minC + c]))
        : null;
      return { boxH, boxW, boxG, boxGates, occ, boxOk0 };
    }

    const t0 = extractTight(raw);
    const t1 = {
      boxH: t0.boxW,
      boxW: t0.boxH,
      boxG: Array.from({ length: t0.boxW }, (_, r) => Array.from({ length: t0.boxH }, (_, c) => t0.boxG[c][r])),
      boxGates: t0.boxGates.map(([gr, gc]) => [gc, gr]),
      occ: Array.from({ length: t0.boxW }, (_, r) => Array.from({ length: t0.boxH }, (_, c) => t0.occ[c][r])),
      boxOk0: t0.boxOk0
        ? Array.from({ length: t0.boxW }, (_, r) => Array.from({ length: t0.boxH }, (_, c) => t0.boxOk0[c][r]))
        : null,
    };

    const tier1 = []; // Single-click ok0 0-cell (opens 100% alone!)
    const tier2 = []; // Interior 0-cell cavity (3x3 empty) + outer moat corner
    const tier3 = []; // Any safe '.' cell (1x1 non-wire/non-wall) + outer moat corner

    for (const box of [t0, t1]) {
      const { boxH, boxW, occ, boxOk0 } = box;
      // Always keep >= 2 empty border rows/cols around the tight circuit box for unbroken 0-moat!
      if (boxH + 4 > targetH || boxW + 4 > targetW) continue;
      for (const [fh, fv] of [[0, 0], [0, 1], [1, 0], [1, 1]]) {
        for (let offR = 2; offR <= targetH - boxH - 2; offR++) {
          for (let offC = 2; offC <= targetW - boxW - 2; offC++) {
            const cbr = cr - offR, cbc = cc - offC;
            const inBox = cbr >= 0 && cbr < boxH && cbc >= 0 && cbc < boxW;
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
            if (clean3) {
              const isOkSingle =
                !inBox ||
                !boxOk0 ||
                !!boxOk0[fv ? boxH - 1 - cbr : cbr][fh ? boxW - 1 - cbc : cbc];
              if (isOkSingle) tier1.push([box, fh, fv, offR, offC, false]);
              else tier2.push([box, fh, fv, offR, offC, true]);
            } else if (tier1.length === 0 && tier2.length === 0) {
              // Safe 1x1 non-wire/non-wall cell inside compact board
              const isSafeCell =
                !inBox || !occ[fv ? boxH - 1 - cbr : cbr][fh ? boxW - 1 - cbc : cbc];
              if (isSafeCell) tier3.push([box, fh, fv, offR, offC, true]);
            }
          }
        }
      }
    }

    const chosenPool = tier1.length > 0 ? tier1 : tier2.length > 0 ? tier2 : tier3;
    for (let i = chosenPool.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [chosenPool[i], chosenPool[j]] = [chosenPool[j], chosenPool[i]];
    }
    const combined = chosenPool.slice(0, maxResults);

    return combined.map(([box, fh, fv, offR, offC, needsOuterMoat]) => {
      const { boxH, boxW, boxG, boxGates } = box;
      const fg = Array.from({ length: targetH }, () => Array(targetW).fill("."));
      for (let br = 0; br < boxH; br++) {
        for (let bc = 0; bc < boxW; bc++) {
          const or = fv ? boxH - 1 - br : br;
          const oc = fh ? boxW - 1 - bc : bc;
          fg[offR + br][offC + bc] = boxG[or][oc];
        }
      }
      const fGates = boxGates.map(([gr, gc]) => {
        const br = fv ? boxH - 1 - gr : gr;
        const bc = fh ? boxW - 1 - gc : gc;
        return [offR + br, offC + bc];
      });
      // When startCell is deep inside a tight circuit ring, pair it with the farthest outer-moat corner
      let extraStartCells = [];
      if (needsOuterMoat) {
        const corners = [
          [0, 0],
          [0, targetW - 1],
          [targetH - 1, 0],
          [targetH - 1, targetW - 1],
        ];
        corners.sort(
          (a, b) =>
            Math.abs(b[0] - cr) + Math.abs(b[1] - cc) - (Math.abs(a[0] - cr) + Math.abs(a[1] - cc))
        );
        extraStartCells = [corners[0]];
      }
      return {
        H: targetH,
        W: targetW,
        g: fg,
        gateCoords: fGates,
        extraStartCells,
        wirePitches: raw.wirePitches || [],
      };
    });
  }

  // Place 1 or 2 compact 2x4 corner inequality gadgets:
  // Each gadget has 3 covered cells {a, b, c} with clues (a + b = 1) and (b + c = 1),
  // shielded by 3 auto-flagged walls. Valid mine counts are {1, 2} (unique at 1: a=0, b=1, c=0).
  // Combined with the main SAT global mine budget (M_min + n), main imposes <= n while
  // corners impose >= n, pinching both simultaneously to a unique solution!
  function placeCornerInequalityGadgets(H, W, g, gateSet, startCells, wantCount, rng) {
    if (wantCount <= 0) return [];
    const sList = Array.isArray(startCells[0]) ? startCells : [startCells];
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
          if (sList.some(([sr, sc]) => Math.abs(r - sr) <= 1 && Math.abs(c - sc) <= 1)) {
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
    // Keep 3x3 around all start cells mine-free so initial click(s) always open cleanly
    const sList = Array.isArray(startCell[0]) ? startCell : [startCell];
    for (const [sr, sc] of sList) {
      for (let dr = -1; dr <= 1; dr++) {
        for (let dc = -1; dc <= 1; dc++) {
          const nr = sr + dr, nc = sc + dc;
          if (nr >= 0 && nr < H && nc >= 0 && nc < W) prot[nr][nc] = true;
        }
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

    const sList = Array.isArray(startCell[0]) ? startCell : [startCell];
    for (const [sr, sc] of sList) openCell(sr, sc);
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
      if (
        typeof difficulty === "string" &&
        ["4", "5", "6", "weighted", "mixed"].includes(difficulty)
      ) {
        gMode = difficulty;
      }
    }
    diff = diff === "normal" || diff === "evil" ? diff : "hard";
    gMode = ["4", "5", "6", "weighted", "mixed"].includes(gMode) ? gMode : "4";

    const seed =
      typeof seedArg === "number" && Number.isFinite(seedArg)
        ? (seedArg >>> 0)
        : ((Math.floor(Math.random() * 0xffffffff) ^ Date.now()) >>> 0);
    const rng = mulberry32(seed);

    for (let attempt = 0; attempt < 40; attempt++) {
      const defSize = getTargetBoardSize(diff, gMode);
      const tH = reqRows || defSize.rows;
      const tW = reqCols || defSize.cols;
      const isInteriorClick =
        reqStartCell &&
        reqStartCell[0] >= 4 &&
        reqStartCell[0] <= tH - 5 &&
        reqStartCell[1] >= 4 &&
        reqStartCell[1] <= tW - 5;

      let chosenMode = gMode;
      if (gMode === "mixed") {
        chosenMode =
          diff === "evil" ? pick(rng, ["4", "5", "6"]) : pick(rng, ["4", "5"]);
      }
      // On Hard, mix Roof-Sharing Parallel-Chord circuits (pitch=1 touching & pitch=2) with compact asymmetric circuits!
      const use4Chord = chosenMode === "4" && diff === "hard" && rng() < 0.5;
      const use5Chord = chosenMode === "5" && diff === "hard" && rng() < 0.45;
      const use6Chord = chosenMode === "6" && diff === "hard" && rng() < 0.45;
      const chordAllowFlip = true;

      // Stage 1: Generate a random SAT problem at the requested difficulty & topology
      let sat;
      if (use6Chord) sat = generateRandomSAT6VarChord(rng, diff);
      else if (chosenMode === "6") sat = generateRandomSAT6Var(rng, diff);
      else if (chosenMode === "weighted") sat = generateRandomSATWeighted(rng, diff);
      else if (use5Chord) sat = generateRandomSAT5VarChord(rng, diff);
      else if (chosenMode === "5") sat = generateRandomSAT5Var(rng, diff);
      else if (use4Chord) sat = generateRandomSATChord(rng, diff, chordAllowFlip);
      else sat = generateRandomSAT(rng, diff);
      const numVars = sat.numVars || 8;

      // Stage 2: Compile the SAT problem into a compact asymmetric Minesweeper board (no unnecessary bloat!)
      let rawBoard;
      if (use6Chord) rawBoard = build6VarChordBoardFromSAT(sat, rng);
      else if (chosenMode === "6") rawBoard = build6VarBoardFromSAT(sat, rng, false);
      else if (chosenMode === "weighted") rawBoard = buildWeightedBoardFromSAT(sat, rng, false);
      else if (use5Chord) rawBoard = build5VarChordBoardFromSAT(sat, rng);
      else if (chosenMode === "5") rawBoard = build5VarBoardFromSAT(sat, rng, false);
      else if (use4Chord) rawBoard = buildChordParallelBoardFromSAT(sat, rng);
      else rawBoard = buildBoardFromSAT(sat, rng, false);

      let candidates;
      let startCell;
      if (reqStartCell) {
        const sr = Math.max(0, Math.min(tH - 1, reqStartCell[0]));
        const sc = Math.max(0, Math.min(tW - 1, reqStartCell[1]));
        startCell = [sr, sc];
        candidates = findEmbeddingsForStartCell(rawBoard, tH, tW, startCell, sat.chosenSol, rng, 6);
        if (candidates.length === 0) continue;
      } else {
        const flipH = rng() < 0.5;
        const flipV = rng() < 0.5;
        candidates = [orientBoard(rawBoard, flipH, flipV)];
        startCell = [0, 0];
      }

      for (const board of candidates) {
      const { H, W, g, gateCoords } = board;
      const extraStartCells = Array.isArray(board.extraStartCells) ? board.extraStartCells : [];
      const allStartCells = [startCell, ...extraStartCells];
      const gateSet = new Set(gateCoords.map(([r, c]) => `${r},${c}`));

      // Optional Corner Inequality Gadgets (>= n mines, uniquely solved at = n!)
      const wantIneq = enableInequality ? (sat.sols.length === 2 ? (rng() < 0.75 ? 1 : 2) : (rng() < 0.65 ? 1 : 0)) : 0;
      const ineqGadgets = placeCornerInequalityGadgets(H, W, g, gateSet, allStartCells, wantIneq, rng);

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
        for (let v = 0; v < numVars; v++) m += totCoeffs[v] * (a[v] || 0);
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
        compiledLits.sort((a, b) => a.v - b.v || b.s - a.s);
        const expectedLits = sat.clauses[i].lits
          .slice()
          .sort((a, b) => a.v - b.v || b.s - a.s);
        for (let li = 0; li < compiledLits.length; li++) {
          if (compiledLits[li].v !== expectedLits[li].v || compiledLits[li].s !== expectedLits[li].s) {
            gateOk = false;
            break;
          }
        }
        if (!gateOk) break;
        // Group repeated literals (e.g., 2·x5) cleanly for display
        const grouped = [];
        for (const lit of compiledLits) {
          const last = grouped[grouped.length - 1];
          if (last && last.v === lit.v && last.s === lit.s) last.coef++;
          else grouped.push({ v: lit.v, s: lit.s, coef: 1 });
        }
        const expr =
          grouped
            .map((it) => {
              const name = it.s ? `x${it.v}` : `¬x${it.v}`;
              return it.coef > 1 ? `${it.coef}·${name}` : name;
            })
            .join(" + ") + ` = ${k}`;
        gatesOut.push({
          name: `C${i}`,
          r: gr,
          c: gc,
          k,
          deg: compiledLits.length,
          hasRepeatedVar: grouped.some((it) => it.coef > 1),
          clue: baseNumbers[gr][gc],
          expr,
        });
      }
      if (!gateOk) continue;

      let baseCascade;
      try {
        baseCascade = verifySingleClickCascade(H, W, g, baseNumbers, mines, allStartCells, false);
      } catch (_err) {
        continue;
      }
      if (!baseCascade.ok) continue;

      // Sprinkle & verify solvable organic Minesweeper clutter in empty spaces!
      let numbers = baseNumbers;
      let cascade = baseCascade;
      const clutterMines = [];
      if (enableClutter) {
        const clutterRes = addOrganicClutter(H, W, g, gateSet, allStartCells, mines, rng, 0.13 + rng() * 0.04);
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
        wirePitches: Array.isArray(board.wirePitches) ? board.wirePitches : [],
        maxGateDeg,
        title: `Random SAT Minesweeper (${diff}, max ${maxGateDeg}-var gates) #${seed}`,
        rows: H,
        cols: W,
        startCell,
        extraStartCells,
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
