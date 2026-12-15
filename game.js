(() => {
  let P = window.EVIL_PUZZLE || (window.generateEvilPuzzle ? window.generateEvilPuzzle() : null);
  if (!P) {
    throw new Error("EVIL_PUZZLE data not loaded from puzzle.js or generator.js");
  }

  let ROWS = P.rows;
  let COLS = P.cols;
  let TOTAL_MINES = P.totalMines;
  let START_CELL = Array.isArray(P.startCell) ? P.startCell : null;
  const WIRE_COLORS = [
    "#0033cc", // x0 blue
    "#007a2f", // x1 green
    "#c81e4b", // x2 crimson
    "#7c2d12", // x3 brown/rust
    "#6b21a8", // x4 purple
    "#0f766e", // x5 teal
    "#c2410c", // x6 orange
    "#a21caf", // x7 magenta (or crossover a = x4^x5)
    "#b45309", // x8 amber-gold (SE diagonal or carry c1)
    "#0369a1", // x9 deep sky (NW 6-var diagonal or carry c2)
    "#4338ca", // x10 indigo (carry c3)
  ];

  function wireColor(v) {
    return WIRE_COLORS[v % WIRE_COLORS.length] || "#334155";
  }

  function wireLabel(v, circuitKind) {
    if (circuitKind === "crossover-k5") {
      if (v === 7) return "a";
      if (v === 8) return "c1";
      if (v === 9) return "c2";
      if (v === 10) return "c3";
    }
    return `x${v}`;
  }

  let gateMap = new Map();
  let insulationSet = new Set();
  let clutterSet = new Set();
  let ineqMetaMap = {};
  let awaitingFirstClick = false;

  function syncPuzzleDerived() {
    ROWS = P.rows;
    COLS = P.cols;
    TOTAL_MINES = P.totalMines;
    START_CELL = Array.isArray(P.startCell) ? P.startCell : null;
    gateMap = new Map();
    for (const g of P.gates || []) {
      gateMap.set(`${g.r},${g.c}`, g);
    }
    for (const xg of P.xorGates || []) {
      gateMap.set(`${xg.r},${xg.c}`, xg);
    }
    insulationSet = new Set((P.insulationMines || []).map(([r, c]) => `${r},${c}`));
    clutterSet = new Set((P.clutterMines || []).map(([r, c]) => `${r},${c}`));
    ineqMetaMap = P.ineqMeta || {};
  }
  syncPuzzleDerived();

  // Game state
  let revealed = [];
  let flagged = [];
  // hyp[r][c]: null | "?" | "a".."z" | "A".."Z"
  let hyp = [];
  // Active Safe Mode brush: "flag" (?/Flag) or lowercase letter "a".."z"
  let hypBrush = "flag";
  let pendingConfirmAction = null;
  let status = "playing"; // "playing" | "won" | "lost"
  let exploded = null; // [r, c] | null
  let mode = "play"; // "play" | "safe"
  let xray = false;
  let showRemainingClues = false;
  let remainingCluesTimer = null;
  let hoveredCell = null; // [r, c] | null
  let altDown = false;
  let safeModeNotice = null;
  let safeModeNoticeTimer = null;
  let history = [];
  let redoStack = [];
  let startTime = null;
  let elapsedSec = 0;
  let timerId = null;

  function isLetterMark(val) {
    return typeof val === "string" && /^[a-zA-Z]$/.test(val);
  }

  function letterColor(ch) {
    const idx = ch.toLowerCase().charCodeAt(0) - 97;
    if (idx >= 0 && idx < WIRE_COLORS.length) return WIRE_COLORS[idx];
    const hue = (idx * 137.508) % 360;
    return `hsl(${Math.round(hue)}, 75%, 36%)`;
  }

  // DOM refs
  const boardEl = document.getElementById("board");
  const minesLeftEl = document.getElementById("mines-left");
  const safeLeftEl = document.getElementById("safe-left");
  const timerEl = document.getElementById("timer");
  const bannerEl = document.getElementById("status-banner");
  const statusTextEl = document.getElementById("status-text");
  const btnBannerUndo = document.getElementById("btn-banner-undo");
  const hypBarEl = document.getElementById("hyp-bar");
  const hypLabelEl = document.getElementById("hyp-label");
  const hypBrushesEl = document.getElementById("hyp-brushes");
  const hypHintEl = document.getElementById("hyp-hint");
  const hypSummaryEl = document.getElementById("hyp-summary");
  const confirmModalEl = document.getElementById("confirm-modal");
  const confirmTitleEl = document.getElementById("confirm-title");
  const confirmMessageEl = document.getElementById("confirm-message");
  const btnConfirmCancel = document.getElementById("confirm-cancel");
  const btnConfirmOk = document.getElementById("confirm-ok");
  const btnModePlay = document.getElementById("mode-play");
  const btnModeSafe = document.getElementById("mode-safe");
  const btnResolveTrivial = document.getElementById("btn-resolve-trivial");
  const btnClearHyp = document.getElementById("btn-clear-hyp");
  const btnUndo = document.getElementById("btn-undo");
  const btnRedo = document.getElementById("btn-redo");
  const btnReset = document.getElementById("btn-reset");
  const difficultySelect = document.getElementById("difficulty-select");
  const gateModeSelect = document.getElementById("gate-mode-select");
  const btnNewPuzzle = document.getElementById("btn-new-puzzle");
  const chkXray = document.getElementById("chk-xray");
  const circuitCardEl = document.getElementById("circuit-card");
  const gateListEl = document.getElementById("gate-list");
  const globalEqEl = document.getElementById("global-eq");
  const varLegendEl = document.getElementById("var-legend");

  const cellEls = [];

  function neighbors(r, c) {
    const out = [];
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (dr === 0 && dc === 0) continue;
        const nr = r + dr;
        const nc = c + dc;
        if (nr >= 0 && nr < ROWS && nc >= 0 && nc < COLS) {
          out.push([nr, nc]);
        }
      }
    }
    return out;
  }

  function cloneGrid(grid) {
    return grid.map((row) => row.slice());
  }

  function snapshotState() {
    return {
      revealed: cloneGrid(revealed),
      flagged: cloneGrid(flagged),
      hyp: cloneGrid(hyp),
      status,
      exploded: exploded ? exploded.slice() : null,
    };
  }

  function restoreSnapshot(snap) {
    revealed = snap.revealed;
    flagged = snap.flagged;
    hyp = snap.hyp;
    status = snap.status;
    exploded = snap.exploded;
    if (status === "playing") {
      if (startTime !== null && timerId === null) {
        startTime = Date.now() - elapsedSec * 1000;
        timerId = setInterval(() => {
          if (status !== "playing") return;
          elapsedSec = Math.floor((Date.now() - startTime) / 1000);
          renderTimer();
        }, 500);
      }
    } else {
      stopTimer();
    }
  }

  function pushHistory() {
    clearSafeModeNotice();
    history.push(snapshotState());
    if (history.length > 200) {
      history.shift();
    }
    redoStack = [];
  }

  function clearSafeModeNotice() {
    if (safeModeNoticeTimer !== null) {
      clearTimeout(safeModeNoticeTimer);
      safeModeNoticeTimer = null;
    }
    safeModeNotice = null;
  }

  function showSafeModeNotice(msg) {
    clearSafeModeNotice();
    safeModeNotice = msg;
    renderModeBar();
    safeModeNoticeTimer = setTimeout(() => {
      safeModeNoticeTimer = null;
      safeModeNotice = null;
      renderModeBar();
    }, 2500);
  }

  function startTimerIfNeeded() {
    if (startTime !== null || status !== "playing") return;
    startTime = Date.now() - elapsedSec * 1000;
    timerId = setInterval(() => {
      if (status !== "playing") return;
      elapsedSec = Math.floor((Date.now() - startTime) / 1000);
      renderTimer();
    }, 500);
  }

  function stopTimer() {
    if (timerId !== null) {
      clearInterval(timerId);
      timerId = null;
    }
  }

  function renderTimer() {
    const m = String(Math.floor(elapsedSec / 60)).padStart(2, "0");
    const s = String(elapsedSec % 60).padStart(2, "0");
    timerEl.textContent = `${m}:${s}`;
  }

  function initState() {
    stopTimer();
    closeConfirmModal();
    clearSafeModeNotice();
    revealed = P.initialRevealed.map((row) => row.slice());
    flagged = Array.from({ length: ROWS }, () => Array(COLS).fill(false));
    hyp = Array.from({ length: ROWS }, () => Array(COLS).fill(null));
    status = "playing";
    exploded = null;
    history = [];
    redoStack = [];
    startTime = null;
    elapsedSec = 0;
    renderTimer();
    renderAll();
  }

  function closeConfirmModal() {
    pendingConfirmAction = null;
    confirmModalEl.classList.add("hidden");
  }

  function openConfirmModal(title, message, okLabel, onConfirm) {
    pendingConfirmAction = onConfirm;
    confirmTitleEl.textContent = title;
    confirmMessageEl.textContent = message;
    btnConfirmOk.textContent = okLabel;
    confirmModalEl.classList.remove("hidden");
    btnConfirmOk.focus();
  }

  function buildBoardDOM() {
    boardEl.innerHTML = "";
    const tilePx =
      COLS <= 32
        ? "24px"
        : COLS <= 38
        ? "22px"
        : COLS <= 44
        ? "20px"
        : COLS <= 50
        ? "18px"
        : COLS <= 56
        ? "17px"
        : "16px";
    boardEl.style.setProperty("--cell-size", tilePx);
    boardEl.style.gridTemplateColumns = `repeat(${COLS}, var(--cell-size))`;
    boardEl.style.gridTemplateRows = `repeat(${ROWS}, var(--cell-size))`;
    boardEl.setAttribute("aria-label", `${ROWS} by ${COLS} Minesweeper board`);
    cellEls.length = 0;
    for (let r = 0; r < ROWS; r++) {
      const rowEls = [];
      for (let c = 0; c < COLS; c++) {
        const el = document.createElement("div");
        el.className = "cell";
        el.dataset.r = r;
        el.dataset.c = c;
        el.addEventListener("mouseenter", (e) => {
          hoveredCell = [r, c];
          altDown = !!e.altKey;
          renderModeBar();
        });
        el.addEventListener("mousedown", (e) => {
          if (e.button === 0 && revealed[r][c] && P.numbers[r][c] > 0) {
            if (!showRemainingClues && remainingCluesTimer === null) {
              remainingCluesTimer = setTimeout(() => {
                remainingCluesTimer = null;
                showRemainingClues = true;
                renderAll();
              }, 180);
            }
          }
        });
        el.addEventListener("click", (e) => handleCellClick(r, c, e));
        el.addEventListener("dblclick", (e) => handleCellDblClick(r, c, e));
        el.addEventListener("contextmenu", (e) => {
          e.preventDefault();
          handleCellRightClick(r, c, e);
        });
        el.addEventListener("auxclick", (e) => {
          if (e.button === 1) {
            e.preventDefault();
            handleClueAction(r, c);
          }
        });
        boardEl.appendChild(el);
        rowEls.push(el);
      }
      cellEls.push(rowEls);
    }

    // Populate circuit inspector metadata
    const activeVars = Array.isArray(P.activeVars) ? P.activeVars : [0, 1, 2, 3, 4, 5, 6, 7];
    const localSols = P.localSolutionsCount != null ? P.localSolutionsCount : 2;
    const diffRaw = P.difficulty || (difficultySelect ? difficultySelect.value : "hard");
    const diffLabel = diffRaw.charAt(0).toUpperCase() + diffRaw.slice(1);
    const circuitDescEl = document.getElementById("circuit-desc");
    const subtitleEl = document.getElementById("subtitle");
    const factsSeedEl = document.getElementById("facts-seed");
    const factsSatEl = document.getElementById("facts-sat");
    const factsGridEl = document.getElementById("facts-grid");
    const factsStartEl = document.getElementById("facts-start");
    const factsMinesEl = document.getElementById("facts-mines");
    const factsWiresEl = document.getElementById("facts-wires");
    const factsDiffEl = document.getElementById("facts-diff");
    const howGlobalEl = document.getElementById("how-global-counts");

    if (awaitingFirstClick) {
      const gmLabel = gateModeSelect ? gateModeSelect.options[gateModeSelect.selectedIndex]?.text || "" : "";
      if (circuitDescEl) circuitDescEl.textContent = "Click any square on the board to generate a verified SAT circuit.";
      gateListEl.innerHTML = "";
      globalEqEl.textContent = "";
      varLegendEl.innerHTML = "";
      if (subtitleEl) {
        subtitleEl.textContent = `${diffLabel}${gmLabel ? ` · ${gmLabel}` : ""} · ${ROWS}×${COLS} · Click ANY square to generate a verified no-guess SAT puzzle`;
      }
      if (factsSeedEl) factsSeedEl.textContent = "Waiting for first click";
      if (factsSatEl) factsSatEl.textContent = `${diffLabel} · ${gmLabel || "SAT"} (click any cell)`;
      if (factsGridEl) factsGridEl.textContent = `${ROWS} × ${COLS} (${(ROWS * COLS).toLocaleString()} cells)`;
      if (factsStartEl) factsStartEl.textContent = "Any square you click!";
      if (factsMinesEl) factsMinesEl.textContent = "—";
      if (factsWiresEl) factsWiresEl.textContent = "—";
      if (factsDiffEl) factsDiffEl.textContent = `${diffLabel} (verified on first click)`;
      if (howGlobalEl) {
        howGlobalEl.textContent = "click any square on the board to generate a fresh verified SAT circuit + organic Minesweeper layout";
      }
      return;
    }

    if (circuitDescEl) {
      circuitDescEl.textContent = `${P.gates.length} openable exact-cardinality SAT gates over ${activeVars.length} variables (${diffLabel}):`;
    }
    gateListEl.innerHTML = "";
    for (const g of P.gates) {
      const li = document.createElement("li");
      const clueTag = g.clue != null ? ` [clue ${g.clue}]` : "";
      li.textContent = `${g.name} (${g.r},${g.c})${clueTag}: ${g.expr}`;
      gateListEl.appendChild(li);
    }
    const xorList = Array.isArray(P.xorGates) ? P.xorGates : [];
    for (const xg of xorList) {
      const li = document.createElement("li");
      const clueTag = xg.clue != null ? ` [clue ${xg.clue}]` : "";
      li.textContent = `${xg.name} (${xg.r},${xg.c})${clueTag}: ${xg.expr}`;
      gateListEl.appendChild(li);
    }
    const ineqList = Array.isArray(P.ineqGadgets) ? P.ineqGadgets : [];
    for (const ig of ineqList) {
      const li = document.createElement("li");
      li.textContent = `Ineq #${ig.id + 1} (${ig.corner}): >=${ig.minMines} mine (unique at ${ig.minMines}, alt ${ig.altMines})`;
      gateListEl.appendChild(li);
    }
    const terms = [];
    P.globalConstraint.coeffs.forEach((coef, i) => {
      const vn = wireLabel(i, P.circuitKind);
      if (coef === 1) terms.push(`+${vn}`);
      else if (coef === -1) terms.push(`-${vn}`);
      else if (coef > 1) terms.push(`+${coef}${vn}`);
      else if (coef < -1) terms.push(`${coef}${vn}`);
    });
    const ineqNote =
      ineqList.length > 0
        ? ` + ${ineqList.length} corner ineq (>=${P.ineqMinMines}, unique at ${P.ineqMinMines})`
        : "";
    if (localSols === 1 && ineqList.length === 0) {
      globalEqEl.textContent = `Pure SAT: unique local solution (global mine count = ${P.globalConstraint.target}, not even required!).`;
    } else if (localSols === 1) {
      globalEqEl.textContent = `Pure SAT + Corner Inequality: SAT forces corner <= ${P.ineqMinMines}, corner forces >= ${P.ineqMinMines} (total = ${P.globalConstraint.target}).`;
    } else {
      globalEqEl.textContent = `Global mine count: ${P.globalConstraint.const} ${terms.join(" ")}${ineqNote} = ${P.globalConstraint.target} (other SAT sol = ${P.altLocalMines})`;
    }

    varLegendEl.innerHTML = "";
    const legendVars =
      P.circuitKind === "crossover-k5" ? [...activeVars, 7, 8, 9, 10] : activeVars;
    for (const v of legendVars) {
      const chip = document.createElement("span");
      chip.className = "var-chip";
      chip.style.setProperty("--chip-color", wireColor(v));
      chip.textContent = wireLabel(v, P.circuitKind);
      varLegendEl.appendChild(chip);
    }
    if (ineqList.length > 0) {
      const chip = document.createElement("span");
      chip.className = "var-chip";
      chip.style.setProperty("--chip-color", "#d97706");
      chip.textContent = `≥${P.ineqMinMines} ineq`;
      varLegendEl.appendChild(chip);
    }

    // Populate dynamic puzzle metadata in header & sidebar
    const maxGateDeg =
      P.maxGateDeg != null
        ? P.maxGateDeg
        : Math.max(...P.gates.map((g) => (g.deg != null ? g.deg : 4)));
    const kindTag =
      P.circuitKind === "crossover-k5"
        ? " · K5 crossover"
        : P.circuitKind === "weighted-2x"
        ? " · weighted 2x gate"
        : P.circuitKind === "chord-parallel"
        ? " · parallel wires"
        : maxGateDeg >= 5
        ? ` · ${maxGateDeg}-var gates`
        : "";
    const ineqTag = ineqList.length > 0 ? ` · ≥${P.ineqMinMines} corner ineq` : "";
    const satModeLabel = localSols === 1 ? "Pure SAT" : "SAT + global mine count";
    if (subtitleEl && START_CELL) {
      const seedTag = P.seed != null ? `Seed #${P.seed} · ` : "";
      subtitleEl.textContent = `${diffLabel} · ${seedTag}${ROWS}×${COLS} · ${activeVars.length}-var ${satModeLabel}${kindTag}${ineqTag}`;
    }
    if (factsSeedEl) {
      factsSeedEl.textContent = P.seed != null ? `Seed #${P.seed}` : "#1 (default)";
    }
    if (factsSatEl) {
      const tag = localSols === 1 ? "Pure SAT" : "2 local SAT sols";
      const extraKind =
        P.circuitKind === "crossover-k5"
          ? "K5 3-XOR crossover"
          : P.circuitKind === "weighted-2x"
          ? "weighted 2·x5"
          : `max ${maxGateDeg}-var`;
      const iq = ineqList.length > 0 ? ` + ≥${P.ineqMinMines} ineq` : "";
      factsSatEl.textContent = `${activeVars.length} vars · ${extraKind} · ${tag}${iq}`;
    }
    if (factsGridEl) {
      factsGridEl.textContent = `${ROWS} × ${COLS} (${(ROWS * COLS).toLocaleString()} cells)`;
    }
    if (factsStartEl && START_CELL) {
      factsStartEl.textContent = `(${START_CELL[0]}, ${START_CELL[1]}) → ${P.firstClickOpened} cells`;
    }
    if (factsMinesEl) {
      const wireMines = P.wireMines != null ? P.wireMines : TOTAL_MINES - P.insulationCount;
      const clutterC = P.clutterCount || 0;
      const ineqM = P.ineqMinMines || 0;
      const extra = [];
      if (clutterC > 0) extra.push(`${clutterC} organic`);
      if (ineqM > 0) extra.push(`${ineqM} ineq`);
      const extraStr = extra.length > 0 ? ` + ${extra.join(" + ")}` : "";
      factsMinesEl.textContent = `${TOTAL_MINES} (${P.insulationCount} walls + ${wireMines} wire${extraStr})`;
    }
    if (factsWiresEl) {
      const wireMines = P.wireMines != null ? P.wireMines : TOTAL_MINES - P.insulationCount;
      const wireSafe = P.wireSafe != null ? P.wireSafe : P.wireCount - wireMines;
      factsWiresEl.textContent = `${P.wireCount} (${wireMines} mines, ${wireSafe} safe)`;
    }
    if (factsDiffEl) {
      const pw = P.pairwiseForced != null ? P.pairwiseForced : 0;
      const la1 = P.lookahead1Forced != null ? P.lookahead1Forced : 0;
      factsDiffEl.textContent = `${diffLabel} (${pw} pairwise, ${la1} lookahead)`;
    }
    if (howGlobalEl) {
      if (ineqList.length > 0 && localSols === 2) {
        howGlobalEl.innerHTML = `corner inequality requires <code>≥${P.ineqMinMines}</code> mine${P.ineqMinMines > 1 ? "s" : ""} (unique at <code>${P.ineqMinMines}</code>), pinching the SAT circuit (<code>${TOTAL_MINES} vs ${P.altLocalMines}</code>) and corner simultaneously`;
      } else if (ineqList.length > 0) {
        howGlobalEl.innerHTML = `solving the SAT circuit leaves <code>≤${P.ineqMinMines}</code> mine${P.ineqMinMines > 1 ? "s" : ""} for the corner inequality (which needs <code>≥${P.ineqMinMines}</code>, uniquely solvable at <code>${P.ineqMinMines}</code>)`;
      } else if (localSols === 1) {
        howGlobalEl.textContent = `this random SAT problem is uniquely solvable from its local gate clauses alone (total = ${TOTAL_MINES} mines)`;
      } else {
        howGlobalEl.innerHTML = `without it, this circuit has two valid mine layouts (<code>${TOTAL_MINES} vs ${P.altLocalMines}</code> mines)`;
      }
    }
  }

  function revealCell(r, c) {
    if (revealed[r][c] || flagged[r][c]) return false;
    hyp[r][c] = null;
    if (P.mines[r][c] === 1) {
      status = "lost";
      exploded = [r, c];
      stopTimer();
      return true;
    }
    // BFS flood-fill if a 0 is ever revealed
    const queue = [[r, c]];
    revealed[r][c] = true;
    while (queue.length > 0) {
      const [cr, cc] = queue.shift();
      if (P.numbers[cr][cc] === 0) {
        for (const [nr, nc] of neighbors(cr, cc)) {
          if (!revealed[nr][nc] && !flagged[nr][nc] && P.mines[nr][nc] === 0) {
            revealed[nr][nc] = true;
            hyp[nr][nc] = null;
            queue.push([nr, nc]);
          }
        }
      }
    }
    return true;
  }

  function checkWin() {
    if (status !== "playing") return;
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (P.mines[r][c] === 0 && !revealed[r][c]) {
          return;
        }
      }
    }
    status = "won";
    stopTimer();
    // Auto-flag all remaining mines cleanly on win
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (P.mines[r][c] === 1) {
          flagged[r][c] = true;
          hyp[r][c] = null;
        }
      }
    }
  }

  function toggleFlag(r, c) {
    if (revealed[r][c]) return false;
    flagged[r][c] = !flagged[r][c];
    if (flagged[r][c]) hyp[r][c] = null;
    return true;
  }

  function toggleQuestionMark(r, c) {
    if (revealed[r][c]) return false;
    if (flagged[r][c]) {
      flagged[r][c] = false;
      hyp[r][c] = "?";
    } else {
      hyp[r][c] = hyp[r][c] === "?" ? null : "?";
    }
    return true;
  }

  function setHypothesis(r, c, val) {
    if (revealed[r][c] || flagged[r][c]) return false;
    hyp[r][c] = hyp[r][c] === val ? null : val;
    return true;
  }

  function applySafeBrushToCell(r, c, isRight) {
    if (hypBrush === "flag") {
      if (isRight) toggleFlag(r, c);
      else toggleQuestionMark(r, c);
    } else {
      const mark = isRight ? hypBrush.toUpperCase() : hypBrush.toLowerCase();
      setHypothesis(r, c, mark);
    }
  }

  function handleClueAction(r, c) {
    if (status !== "playing" || !revealed[r][c]) return;
    const clue = P.numbers[r][c];
    if (clue === 0) return;
    const nbrs = neighbors(r, c);
    let coveredCount = 0;
    let flagCount = 0;
    const unflaggedCovered = [];
    for (const [nr, nc] of nbrs) {
      if (!revealed[nr][nc]) {
        coveredCount++;
        if (flagged[nr][nc]) flagCount++;
        else unflaggedCovered.push([nr, nc]);
      }
    }
    if (unflaggedCovered.length === 0) return;

    // 1. If clue === number of covered neighbors, flag all neighbors (in both modes)
    if (coveredCount === clue) {
      startTimerIfNeeded();
      pushHistory();
      for (const [nr, nc] of unflaggedCovered) {
        flagged[nr][nc] = true;
        hyp[nr][nc] = null;
      }
      renderAll();
      return;
    }

    // 2. If clue is dimmed (flagCount === clue), uncover all unflagged neighbors (Play Mode only)
    if (flagCount === clue) {
      if (mode !== "play") {
        showSafeModeNotice("Can't autoreveal in Safe Mode");
        return;
      }
      startTimerIfNeeded();
      pushHistory();
      for (const [nr, nc] of unflaggedCovered) {
        revealCell(nr, nc);
        if (status === "lost") break;
      }
      checkWin();
      renderAll();
    }
  }

  function getCellsWithLetter(letter) {
    const coords = [];
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (!revealed[r][c] && !flagged[r][c] && hyp[r][c] === letter) {
          coords.push([r, c]);
        }
      }
    }
    return coords;
  }

  function performRevealCells(coords) {
    if (status !== "playing" || coords.length === 0) return;
    startTimerIfNeeded();
    pushHistory();
    for (const [r, c] of coords) {
      revealCell(r, c);
      if (status === "lost") break;
    }
    checkWin();
    renderAll();
  }

  function handleCellDblClick(r, c, e) {
    e.preventDefault();
    if (status !== "playing" || pendingConfirmAction) return;
    if (revealed[r][c]) {
      handleClueAction(r, c);
    }
  }

  function handleCellClick(r, c, e) {
    if (status !== "playing" || pendingConfirmAction) return;
    if (revealed[r][c]) return;

    const letter = e.altKey && !flagged[r][c] && isLetterMark(hyp[r][c]) ? hyp[r][c] : null;
    const batchTargets = letter ? getCellsWithLetter(letter) : [];
    const isBatch = batchTargets.length > 1;
    const targets = isBatch ? batchTargets : [[r, c]];

    if (mode === "safe") {
      startTimerIfNeeded();
      pushHistory();
      for (const [tr, tc] of targets) {
        applySafeBrushToCell(tr, tc, e.shiftKey);
      }
      renderAll();
      return;
    }

    if (e.shiftKey) {
      startTimerIfNeeded();
      pushHistory();
      for (const [tr, tc] of targets) {
        toggleFlag(tr, tc);
      }
      renderAll();
      return;
    }

    if (flagged[r][c]) return;

    // Arbitrary first-click generation: generate a verified puzzle solvable from (r, c)!
    if (awaitingFirstClick && typeof window.generateEvilPuzzle === "function") {
      generateFromFirstClick(r, c, true);
      return;
    }

    if (isBatch) {
      const n = targets.length;
      openConfirmModal(
        `Open all ${n} '${letter}' cells?`,
        `You are about to open all ${n} '${letter}' cells. If any of them contains a mine, you will hit it (you can still Undo).`,
        `Open ${n} Cells`,
        () => performRevealCells(targets)
      );
      return;
    }

    // In Play Mode, clicking a cell with a mark (?, letter) removes the mark without revealing
    if (hyp[r][c] !== null) {
      startTimerIfNeeded();
      pushHistory();
      hyp[r][c] = null;
      renderAll();
      return;
    }

    performRevealCells([[r, c]]);
  }

  function handleCellRightClick(r, c, e) {
    if (status !== "playing" || pendingConfirmAction || revealed[r][c]) return;

    const letter = e && e.altKey && !flagged[r][c] && isLetterMark(hyp[r][c]) ? hyp[r][c] : null;
    const batchTargets = letter ? getCellsWithLetter(letter) : [];
    const targets = batchTargets.length > 1 ? batchTargets : [[r, c]];

    startTimerIfNeeded();
    pushHistory();
    for (const [tr, tc] of targets) {
      if (mode === "safe") {
        applySafeBrushToCell(tr, tc, true);
      } else {
        toggleFlag(tr, tc);
      }
    }
    renderAll();
  }

  function setMode(newMode) {
    clearSafeModeNotice();
    mode = newMode;
    btnModePlay.classList.toggle("active", mode === "play");
    btnModeSafe.classList.toggle("active", mode === "safe");
    renderAll();
  }

  function setHypBrush(brush) {
    clearSafeModeNotice();
    hypBrush = brush;
    renderAll();
  }

  function hasAnyHyp() {
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (hyp[r][c] !== null) return true;
      }
    }
    return false;
  }

  function renderModeBar() {
    let hoveredLetter = null;
    let hoveredCount = 0;
    if (altDown && hoveredCell && status === "playing") {
      const [hr, hc] = hoveredCell;
      if (!revealed[hr][hc] && !flagged[hr][hc] && isLetterMark(hyp[hr][hc])) {
        const cnt = getCellsWithLetter(hyp[hr][hc]).length;
        if (cnt > 1) {
          hoveredLetter = hyp[hr][hc];
          hoveredCount = cnt;
        }
      }
    }

    if (mode === "play") {
      hypLabelEl.innerHTML = "<strong>Play Mode:</strong>";
      hypBrushesEl.classList.add("hidden");
      if (hoveredLetter) {
        const col = letterColor(hoveredLetter);
        const tag = `<strong style="color:${col}">'${hoveredLetter}'</strong>`;
        hypHintEl.innerHTML =
          `Left = <span class="badge-safe">Open all ${hoveredCount} ${tag} cells</span> · Right = <span class="badge-mine">Flag all ${hoveredCount} ${tag} cells</span>`;
      } else {
        hypHintEl.innerHTML =
          `Left = <span class="badge-safe">Open</span> · Right = <span class="badge-mine">Flag</span> · Double-click clue = <strong>Auto-flag / Auto-uncover</strong> · Hold = <strong>Show remaining</strong> · A-Z/? = <strong>Safe Mode</strong>`;
      }
      return;
    }

    hypLabelEl.innerHTML = "<strong>Safe Mode:</strong>";
    hypBrushesEl.classList.remove("hidden");
    const quick = ["flag", "a", "b", "c", "d", "e", "f", "g", "h"];
    if (!quick.includes(hypBrush)) {
      quick.push(hypBrush);
    }
    hypBrushesEl.innerHTML = "";
    for (const b of quick) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "brush-btn" + (hypBrush === b ? " active" : "");
      if (b === "flag") {
        btn.textContent = "?/Flag";
        btn.style.setProperty("--brush-color", "#000080");
      } else {
        btn.textContent = `${b}/${b.toUpperCase()}`;
        btn.style.setProperty("--brush-color", letterColor(b));
      }
      btn.addEventListener("click", () => {
        if (mode !== "safe") setMode("safe");
        setHypBrush(b);
      });
      hypBrushesEl.appendChild(btn);
    }

    if (safeModeNotice) {
      hypHintEl.innerHTML = `<span class="hyp-notice">${safeModeNotice}</span>`;
    } else if (hoveredLetter) {
      const hCol = letterColor(hoveredLetter);
      const hTag = `<strong style="color:${hCol}">'${hoveredLetter}'</strong>`;
      if (hypBrush === "flag") {
        hypHintEl.innerHTML =
          `Left = <strong>Mark all ${hoveredCount} ${hTag} cells as ?</strong> · Right = <span class="badge-mine">Flag all ${hoveredCount} ${hTag} cells</span>`;
      } else {
        const lo = hypBrush.toLowerCase();
        const hi = hypBrush.toUpperCase();
        const bCol = letterColor(lo);
        const loAct = hoveredLetter === lo
          ? `Clear all ${hoveredCount} ${hTag} cells`
          : `Set all ${hoveredCount} ${hTag} cells to <strong style="color:${bCol}">'${lo}'</strong>`;
        const hiAct = hoveredLetter === hi
          ? `Clear all ${hoveredCount} ${hTag} cells`
          : `Set all ${hoveredCount} ${hTag} cells to <strong style="color:${bCol}">'${hi}'</strong>`;
        hypHintEl.innerHTML = `Left = ${loAct} · Right = ${hiAct}`;
      }
    } else if (hypBrush === "flag") {
      hypHintEl.innerHTML =
        `Left = <strong>?</strong> · Right = <span class="badge-mine">Flag</span> · A-Z/? = brush · Space = Play · Alt+Click = all same`;
    } else {
      const lo = hypBrush.toLowerCase();
      const hi = hypBrush.toUpperCase();
      const col = letterColor(lo);
      hypHintEl.innerHTML =
        `Left = <strong style="color:${col}">${lo}</strong> · Right = <strong style="color:${col}">${hi}</strong> · A-Z/? = brush · Space = Play · Alt+Click = all same`;
    }
  }

  function renderAll() {
    let flagCount = 0;
    let safeLeft = 0;
    let hypQmarks = 0;
    let hypLetters = 0;

    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (flagged[r][c]) flagCount++;
        if (P.mines[r][c] === 0 && !revealed[r][c]) safeLeft++;
        const h = hyp[r][c];
        if (h === "?") hypQmarks++;
        else if (h !== null) hypLetters++;
      }
    }

    minesLeftEl.textContent = awaitingFirstClick ? "---" : String(TOTAL_MINES - flagCount);
    safeLeftEl.textContent = awaitingFirstClick ? "---" : String(safeLeft);
    btnUndo.disabled = history.length === 0;
    btnRedo.disabled = redoStack.length === 0;
    boardEl.classList.toggle("remaining-mode", showRemainingClues);

    let conflicts = 0;
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        const el = cellEls[r][c];
        const key = `${r},${c}`;
        el.className = "cell";
        el.textContent = "";
        el.removeAttribute("data-hyp");
        el.style.removeProperty("--wire-color");
        el.style.removeProperty("--hyp-color");

        if (revealed[r][c]) {
          el.classList.add("open");
          const num = P.numbers[r][c];
          if (num > 0) {
            // Check satisfaction and over-flagging conflicts
            const nbrs = neighbors(r, c);
            let adjFlags = 0;
            let adjCovered = 0;
            for (const [nr, nc] of nbrs) {
              if (!revealed[nr][nc]) {
                adjCovered++;
                if (flagged[nr][nc]) adjFlags++;
              }
            }
            const displayNum = showRemainingClues ? num - adjFlags : num;
            if (displayNum === 0) {
              el.textContent = "";
            } else {
              el.textContent = String(displayNum);
              if (displayNum >= 1 && displayNum <= 8) {
                el.classList.add(`n${displayNum}`);
              } else {
                el.classList.add("n-neg");
              }
            }
            const isConflict = adjFlags > num;
            if (isConflict) {
              el.classList.add("conflict");
              conflicts++;
            } else if (adjFlags === num) {
              if (!showRemainingClues) {
                el.classList.add("satisfied");
              }
              if (mode === "play" && adjCovered > adjFlags) {
                el.classList.add("clickable-chord");
              }
            } else if (adjCovered === num && adjCovered > adjFlags) {
              el.classList.add("clickable-chord");
            }
          }
          if (xray && gateMap.has(key)) {
            el.classList.add("xray-gate");
            el.title = `${gateMap.get(key).name}: ${gateMap.get(key).expr}`;
          } else {
            el.removeAttribute("title");
          }
        } else {
          // Covered cell
          if (status === "lost") {
            const isExploded = exploded && exploded[0] === r && exploded[1] === c;
            if (isExploded) {
              el.classList.add("mine-exploded");
              el.textContent = "✹";
            } else if (P.mines[r][c] === 1 && !flagged[r][c]) {
              el.classList.add("mine-revealed");
              el.textContent = "•";
            } else if (P.mines[r][c] === 0 && flagged[r][c]) {
              el.classList.add("covered", "wrong-flag");
            } else {
              el.classList.add("covered");
              if (flagged[r][c]) el.classList.add("flagged");
            }
          } else {
            el.classList.add("covered");
            const isStartCell =
              START_CELL && START_CELL[0] === r && START_CELL[1] === c;
            const h = hyp[r][c];
            if (flagged[r][c]) {
              el.classList.add("flagged");
              el.removeAttribute("title");
            } else if (h === "?") {
              el.classList.add("hyp-qmark");
              el.removeAttribute("title");
            } else if (h !== null) {
              const isUpper = h === h.toUpperCase();
              el.classList.add(isUpper ? "hyp-letter-upper" : "hyp-letter-lower");
              el.dataset.hyp = h;
              el.style.setProperty("--hyp-color", letterColor(h));
              el.removeAttribute("title");
            } else if (isStartCell && !awaitingFirstClick) {
              el.classList.add("start-cell");
              el.title = "Start here — click to reveal the opening region";
            } else {
              el.removeAttribute("title");
            }
          }

          if (xray && !awaitingFirstClick) {
            if (P.wireMeta[key]) {
              const { var: v, sign } = P.wireMeta[key];
              el.classList.add("xray-wire");
              el.style.setProperty("--wire-color", wireColor(v));
              const tag = document.createElement("span");
              tag.className = "wire-tag";
              const shortV =
                P.circuitKind === "crossover-k5" && v >= 7
                  ? wireLabel(v, P.circuitKind)
                  : String(v);
              tag.textContent = sign ? `+${shortV}` : `-${shortV}`;
              el.appendChild(tag);
            } else if (ineqMetaMap[key]) {
              el.classList.add("xray-ineq");
              const tag = document.createElement("span");
              tag.className = "wire-tag ineq-tag";
              tag.textContent = "≥1";
              el.appendChild(tag);
            } else if (insulationSet.has(key)) {
              el.classList.add("xray-wall");
            } else if (clutterSet.has(key)) {
              el.classList.add("xray-clutter");
            }
          }
        }
      }
    }

    // Mode bar (always visible with consistent size in Play Mode and Safe Mode)
    renderModeBar();
    if (conflicts > 0) {
      hypSummaryEl.textContent = `${conflicts} OVER-FLAGGED!`;
      hypSummaryEl.classList.remove("hidden");
    } else {
      hypSummaryEl.textContent = "";
      hypSummaryEl.classList.add("hidden");
    }

    // Win / loss banner
    if (status === "won") {
      const nVars = Array.isArray(P.activeVars) ? P.activeVars.length : 8;
      bannerEl.className = "banner win";
      statusTextEl.textContent = `Solved! You cracked this ${nVars}-variable SAT Minesweeper in ${timerEl.textContent}!`;
      btnBannerUndo.classList.add("hidden");
    } else if (status === "lost") {
      bannerEl.className = "banner loss";
      statusTextEl.textContent = "Boom — you hit a mine! You can undo that click or reset the puzzle.";
      btnBannerUndo.classList.remove("hidden");
    } else {
      bannerEl.className = "banner hidden";
      btnBannerUndo.classList.add("hidden");
    }

    circuitCardEl.classList.toggle("hidden", !xray && status !== "won");
  }

  function undo() {
    if (history.length === 0) return;
    closeConfirmModal();
    clearSafeModeNotice();
    redoStack.push(snapshotState());
    restoreSnapshot(history.pop());
    renderAll();
  }

  function redo() {
    if (redoStack.length === 0) return;
    closeConfirmModal();
    clearSafeModeNotice();
    history.push(snapshotState());
    restoreSnapshot(redoStack.pop());
    renderAll();
  }

  // Event bindings
  btnModePlay.addEventListener("click", () => setMode("play"));
  btnModeSafe.addEventListener("click", () => setMode("safe"));

  btnConfirmCancel.addEventListener("click", closeConfirmModal);
  confirmModalEl.addEventListener("click", (e) => {
    if (e.target === confirmModalEl) closeConfirmModal();
  });
  btnConfirmOk.addEventListener("click", () => {
    const action = pendingConfirmAction;
    closeConfirmModal();
    if (action) action();
  });

  btnResolveTrivial.addEventListener("click", () => {
    if (status !== "playing") return;
    if (awaitingFirstClick && typeof window.generateEvilPuzzle === "function") {
      generateFromFirstClick(Math.floor(ROWS / 2), Math.floor(COLS / 2), false);
    }
    let anyChange = false;
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        const key = `${r},${c}`;
        if (P.mines[r][c] === 0 && !P.wireMeta[key] && !ineqMetaMap[key] && !revealed[r][c]) {
          anyChange = true;
          break;
        }
        if ((insulationSet.has(key) || clutterSet.has(key)) && !flagged[r][c]) {
          anyChange = true;
          break;
        }
      }
      if (anyChange) break;
    }
    if (!anyChange) return;
    startTimerIfNeeded();
    pushHistory();
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        const key = `${r},${c}`;
        if (P.mines[r][c] === 0 && !P.wireMeta[key] && !ineqMetaMap[key]) {
          revealed[r][c] = true;
          flagged[r][c] = false;
          hyp[r][c] = null;
        } else if (insulationSet.has(key) || clutterSet.has(key)) {
          flagged[r][c] = true;
          hyp[r][c] = null;
        }
      }
    }
    checkWin();
    renderAll();
  });

  btnClearHyp.addEventListener("click", () => {
    if (!hasAnyHyp()) return;
    pushHistory();
    hyp = Array.from({ length: ROWS }, () => Array(COLS).fill(null));
    renderAll();
  });

  function loadPuzzle(nextPuzzle) {
    awaitingFirstClick = false;
    P = nextPuzzle;
    window.EVIL_PUZZLE = nextPuzzle;
    hoveredCell = null;
    syncPuzzleDerived();
    buildBoardDOM();
    initState();
  }

  function prepareBlankBoard() {
    if (typeof window.getTargetBoardSize !== "function") return;
    const diff = difficultySelect ? difficultySelect.value : "hard";
    const gateMode = gateModeSelect ? gateModeSelect.value : "5";
    const { rows, cols } = window.getTargetBoardSize(diff, gateMode);
    awaitingFirstClick = true;
    P = {
      id: "pending",
      seed: null,
      difficulty: diff,
      rows,
      cols,
      startCell: null,
      totalMines: 0,
      mines: Array.from({ length: rows }, () => Array(cols).fill(0)),
      numbers: Array.from({ length: rows }, () => Array(cols).fill(0)),
      initialRevealed: Array.from({ length: rows }, () => Array(cols).fill(false)),
      insulationMines: [],
      clutterMines: [],
      gates: [],
      wireMeta: {},
      ineqMeta: {},
      ineqGadgets: [],
      globalConstraint: { const: 0, coeffs: [], target: 0 },
    };
    hoveredCell = null;
    syncPuzzleDerived();
    buildBoardDOM();
    initState();
  }

  function generateFromFirstClick(r, c, autoReveal = true) {
    if (typeof window.generateEvilPuzzle !== "function") return;
    const diff = difficultySelect ? difficultySelect.value : "hard";
    const gateMode = gateModeSelect ? gateModeSelect.value : "5";
    const next = window.generateEvilPuzzle({
      difficulty: diff,
      gateMode,
      startCell: [r, c],
      targetRows: ROWS,
      targetCols: COLS,
    });
    loadPuzzle(next);
    if (autoReveal) {
      startTimerIfNeeded();
      pushHistory();
      revealCell(r, c);
      if (Array.isArray(next.extraStartCells)) {
        for (const [er, ec] of next.extraStartCells) {
          revealCell(er, ec);
        }
      }
      checkWin();
      renderAll();
    }
  }

  function startNewPuzzle() {
    if (typeof window.generateEvilPuzzle !== "function") return;
    prepareBlankBoard();
  }

  if (difficultySelect) {
    difficultySelect.addEventListener("change", () => {
      difficultySelect.blur();
      if (awaitingFirstClick) prepareBlankBoard();
    });
  }
  if (gateModeSelect) {
    gateModeSelect.addEventListener("change", () => {
      gateModeSelect.blur();
      if (awaitingFirstClick) prepareBlankBoard();
    });
  }

  boardEl.addEventListener("mouseleave", () => {
    hoveredCell = null;
    renderModeBar();
  });

  btnUndo.addEventListener("click", undo);
  btnRedo.addEventListener("click", redo);
  btnBannerUndo.addEventListener("click", undo);
  btnReset.addEventListener("click", initState);
  if (btnNewPuzzle) {
    btnNewPuzzle.addEventListener("click", () => {
      if (history.length > 0 && status === "playing") {
        openConfirmModal(
          "Generate a new SAT puzzle?",
          "Your current progress will be replaced by a newly generated random SAT problem compiled into a verified single-click Minesweeper board.",
          "New Puzzle",
          startNewPuzzle
        );
      } else {
        startNewPuzzle();
      }
    });
  }

  chkXray.addEventListener("change", () => {
    xray = chkXray.checked;
    renderAll();
  });

  // Keyboard shortcuts: 1=Play, 2=Safe Mode, Cmd/Ctrl+Z=Undo,
  // and in Safe Mode: A-Z picks letter brush, Space/0 picks ?/Flag brush.
  window.addEventListener("keydown", (e) => {
    if (e.key === "Alt" || e.altKey) {
      if (!altDown) {
        altDown = true;
        renderModeBar();
      }
    }
    if (
      e.target &&
      (e.target.tagName === "INPUT" ||
        e.target.tagName === "TEXTAREA" ||
        e.target.tagName === "SELECT")
    ) {
      return;
    }

    if (pendingConfirmAction) {
      if (e.key === "Escape") {
        e.preventDefault();
        closeConfirmModal();
      } else if (e.key === "Enter") {
        e.preventDefault();
        const action = pendingConfirmAction;
        closeConfirmModal();
        if (action) action();
      }
      return;
    }

    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "z") {
      e.preventDefault();
      if (e.shiftKey) redo();
      else undo();
      return;
    }
    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "y") {
      e.preventDefault();
      redo();
      return;
    }
    if (e.metaKey || e.ctrlKey || e.altKey) return;

    if (e.key === " ") {
      e.preventDefault();
      if (document.activeElement && document.activeElement.tagName === "BUTTON") {
        document.activeElement.blur();
      }
      setMode("play");
    } else if (e.key === "1") {
      setMode("play");
    } else if (e.key === "2") {
      setMode("safe");
    } else if (e.key === "?") {
      e.preventDefault();
      hypBrush = "flag";
      setMode("safe");
    } else if (mode === "safe" && e.key === "0") {
      setHypBrush("flag");
    } else if (/^[a-zA-Z]$/.test(e.key)) {
      hypBrush = e.key.toLowerCase();
      setMode("safe");
    }
  });

  window.addEventListener("keyup", (e) => {
    if (e.key === "Alt" || (!e.altKey && altDown)) {
      altDown = false;
      renderModeBar();
    }
  });

  function endRemainingClues() {
    if (remainingCluesTimer !== null) {
      clearTimeout(remainingCluesTimer);
      remainingCluesTimer = null;
    }
    if (showRemainingClues) {
      showRemainingClues = false;
      renderAll();
    }
  }
  window.addEventListener("mouseup", endRemainingClues);
  window.addEventListener("blur", () => {
    endRemainingClues();
    if (altDown) {
      altDown = false;
      renderModeBar();
    }
  });

  if (typeof window.generateEvilPuzzle === "function" && typeof window.getTargetBoardSize === "function") {
    prepareBlankBoard();
  } else {
    buildBoardDOM();
    initState();
  }
})();
