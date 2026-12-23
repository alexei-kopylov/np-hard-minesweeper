// Shared UI shell for Normal Mode (index.html) and Developer Mode (dev.html).
// Edit controls, text, or Options here once and both pages stay 100% in sync.
(() => {
  const ABOUT_URL = "https://github.com/alexei-kopylov/np-hard-minesweeper#readme";

  function buildAppMarkup(isDev) {
    const titleHtml = isDev
      ? `NP-Hard Minesweeper <span style="font-size:0.78rem;font-weight:600;opacity:0.9;">(Developer Mode)</span>`
      : `NP-Hard Minesweeper`;

    const subtitleText = isDev
      ? `Single-Click Compact SAT Inspector · Click any square to generate a verified SAT puzzle`
      : `Normal · 18×29 · Click any square to start`;

    const minesTitle = isDev
      ? `Remaining unflagged mines (global mine count is required to solve!)`
      : `Remaining unflagged mines`;

    const safeTitle = isDev
      ? `Covered safe cells left to reveal`
      : `Covered safe squares left to reveal`;

    const resolveTrivialBtn = isDev
      ? `
        <button id="btn-resolve-trivial" class="btn" title="Auto-play the deterministic local Minesweeper cascade to reveal all non-wire safe cells &amp; gates and flag all wall mines (touches 0 wire cells)">
          Resolve Trivial
        </button>`
      : "";

    const newGameControlsHtml = isDev
      ? `
        <select id="difficulty-select" class="select-ctrl" aria-label="Puzzle difficulty" title="Difficulty for New Puzzle: Normal (no extra filters), Hard (0 pairwise 2-gate shortcuts), Evil (depth-2: 0 pairwise &amp; 0 single-var lookahead)">
          <option value="normal">Normal</option>
          <option value="hard" selected>Hard</option>
          <option value="evil">Evil</option>
        </select>
        <select id="gate-mode-select" class="select-ctrl" aria-label="Circuit topology" title="Gate circuit topology: 4-var Gates, 5-var Gates (diagonal x8), 6-var Gates (dual diagonals x8+x9), Weighted (2x repeated variable gate), or Mixed">
          <option value="4">4-var Gates</option>
          <option value="5" selected>5-var Gates</option>
          <option value="6">6-var Gates</option>
          <option value="weighted">Weighted (2x)</option>
          <option value="mixed">Mixed (4–6)</option>
        </select>
        <button id="btn-new-puzzle" class="btn btn-new" title="Generate a fresh random SAT problem and compile it into a verified single-click Minesweeper board">
          New Puzzle
        </button>`
      : `
        <button id="btn-diff-easy" class="btn btn-new btn-diff" type="button" data-diff="easy" title="Start a new Easy puzzle (16×26)">
          Easy
        </button>
        <button id="btn-diff-normal" class="btn btn-new btn-diff active" type="button" data-diff="normal" title="Start a new Normal puzzle (18×29)">
          Normal
        </button>
        <button id="btn-diff-hard" class="btn btn-new btn-diff" type="button" data-diff="hard" title="Start a new Hard puzzle (20×30)">
          Hard
        </button>`;

    const xrayGroupHtml = isDev
      ? `
      <div class="tool-group">
        <label class="toggle-check" title="Highlights the SAT gates and color-codes all variable wires">
          <input type="checkbox" id="chk-xray" />
          <span>Circuit X-Ray</span>
        </label>
      </div>`
      : "";

    const bannerUndoHtml = isDev
      ? `
      <button id="btn-banner-undo" class="btn btn-small hidden">Undo Fatal Click</button>`
      : "";

    const devSidebarHtml = isDev
      ? `
      <aside class="sidebar">
        <div class="card">
          <h2>Puzzle Properties</h2>
          <dl class="facts">
            <div><dt>Puzzle</dt><dd id="facts-seed">Waiting for first click</dd></div>
            <div><dt>SAT Problem</dt><dd id="facts-sat">—</dd></div>
            <div><dt>Grid</dt><dd id="facts-grid">—</dd></div>
            <div><dt>Start Cell</dt><dd id="facts-start">Any square you click!</dd></div>
            <div><dt>Total Mines</dt><dd id="facts-mines">—</dd></div>
            <div><dt>Wire Cells</dt><dd id="facts-wires">—</dd></div>
            <div><dt>Local Cascade</dt><dd id="facts-cascade">100% walls/gates, 0% wires</dd></div>
            <div><dt>Difficulty</dt><dd id="facts-diff">—</dd></div>
            <div><dt>Unique Solution</dt><dd>Verified (exact solver)</dd></div>
          </dl>
        </div>

        <div id="circuit-card" class="card hidden">
          <h2>Encoded SAT Circuit</h2>
          <p id="circuit-desc" class="muted">Openable exact-cardinality SAT gates:</p>
          <ul id="gate-list" class="gate-list"></ul>
          <p class="muted small" id="global-eq"></p>
          <div id="var-legend" class="var-legend"></div>
        </div>
      </aside>`
      : "";

    return `
  <div class="app">
    <header class="topbar">
      <div class="title-block">
        <h1>${titleHtml}</h1>
        <p id="subtitle" class="subtitle">${subtitleText}</p>
      </div>
      <div class="hud">
        <div class="stat-pill" title="${minesTitle}">
          <span class="stat-label">Mines Left</span>
          <span id="mines-left" class="stat-value">---</span>
        </div>
        <div class="stat-pill" title="${safeTitle}">
          <span class="stat-label">Safe Left</span>
          <span id="safe-left" class="stat-value">---</span>
        </div>
        <div class="stat-pill">
          <span class="stat-label">Time</span>
          <span id="timer" class="stat-value">00:00</span>
        </div>
      </div>
    </header>

    <section class="toolbar">
      <div class="tool-group">
        <button id="mode-play" class="btn btn-toggle active" title="Sweep mode: Left-click reveals · Right-click or Shift+Click flags · Double-click clue auto-flags or reveals">
          Sweep
        </button>
        <button id="mode-safe" class="btn btn-toggle" title="Notes mode (no risk): mark ?/Flag or any letter A–Z (Left = lowercase, Right = UPPERCASE)">
          Notes
        </button>
      </div>

      <div class="tool-group">${resolveTrivialBtn}
        <button id="btn-clear-hyp" class="btn" title="Clear all ? and letter marks">
          Clear Marks
        </button>
        <button id="btn-undo" class="btn" disabled title="Undo last move (Cmd/Ctrl+Z)">
          Undo
        </button>
        <button id="btn-redo" class="btn" disabled title="Redo last undone move (Cmd/Ctrl+Shift+Z or Cmd/Ctrl+Y)">
          Redo
        </button>${newGameControlsHtml}
        <button id="btn-options" class="btn" type="button" title="Game rules and control options">
          Options
        </button>
        <a id="btn-about" class="btn btn-link" href="${ABOUT_URL}" target="_blank" rel="noopener noreferrer" title="About NP-Hard Minesweeper &amp; Controls">
          About
        </a>
      </div>${xrayGroupHtml}
    </section>

    <div id="status-banner" class="banner hidden" role="status">
      <span id="status-text"></span>${bannerUndoHtml}
    </div>

    <div id="hyp-bar" class="hyp-bar">
      <div class="hyp-left">
        <span id="hyp-label" class="hyp-label"><strong>Sweep:</strong></span>
        <div id="hyp-brushes" class="hyp-brushes"></div>
        <span id="hyp-hint" class="hyp-hint"></span>
      </div>
      <div class="hyp-right">
        <span id="hyp-summary" class="hyp-summary hidden"></span>
        <button id="btn-reveal-all" class="btn btn-small btn-reveal-all hidden" type="button" title="All mines are flagged — reveal every remaining unflagged square">
          Reveal All Unflagged
        </button>
      </div>
    </div>

    <main class="workspace">
      <div class="board-frame">
        <div id="board" class="board" aria-label="Minesweeper board"></div>
      </div>${devSidebarHtml}
    </main>
  </div>

  <div id="options-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="options-title">
    <div class="modal-card options-modal-card">
      <h3 id="options-title">Options</h3>
      <div class="options-list">
        <label class="option-item">
          <input type="checkbox" id="opt-guardian-angel" checked />
          <span class="option-text">
            <span class="option-title">Guardian Angel</span>
            <span class="option-desc">Ensures your first move is safe and the entire board can be solved without guessing after the first move.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-devil" checked />
          <span class="option-text">
            <span class="option-title">Devil</span>
            <span class="option-desc">Bad luck after the first click: anything that can go wrong <i>will</i> go wrong.</span>
          </span>
        </label>

        <hr class="option-divider" />

        <label class="option-item">
          <input type="checkbox" id="opt-dim-clues" checked />
          <span class="option-text">
            <span class="option-title">Dim satisfied clues</span>
            <span class="option-desc">Dims clue numbers once they have enough adjacent flags.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-highlight-conflicts" checked />
          <span class="option-text">
            <span class="option-title">Highlight over-flagged clues</span>
            <span class="option-desc">Highlights clues in red when too many adjacent cells are flagged.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-chord-reveal" checked />
          <span class="option-text">
            <span class="option-title">Double-click a satisfied clue to reveal neighbors</span>
            <span class="option-desc">In Sweep mode, double-clicking a clue with enough adjacent flags reveals all unflagged neighbors (you may lose if a flag is misplaced).</span>
          </span>
        </label>

        <label class="option-item option-sub" id="opt-chord-reveal-safe-row">
          <input type="checkbox" id="opt-chord-reveal-safe" />
          <span class="option-text">
            <span class="option-title">Allow in Notes mode too</span>
            <span class="option-desc">Also reveals unflagged neighbors when double-clicking a satisfied clue in Notes mode.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-chord-flag" checked />
          <span class="option-text">
            <span class="option-title">Double-click a full clue to flag neighbors</span>
            <span class="option-desc">Double-clicking a clue <code>n</code> that has exactly <code>n</code> covered neighbors flags all of them (always safe).</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-hold-remaining" checked />
          <span class="option-text">
            <span class="option-title">Hold a clue to show remaining mines</span>
            <span class="option-desc">Holding down on a clue temporarily displays <code>clue − adjacent flags</code> on all clues and dims flagged cells.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-alt-batch" checked />
          <span class="option-text">
            <span class="option-title">Alt/Option + Click acts on all cells with the same letter</span>
            <span class="option-desc">Left- or right-clicking a letter-marked cell while holding Alt/Option applies that action to every cell with the same letter.</span>
          </span>
        </label>

        <label class="option-item option-sub" id="opt-alt-batch-confirm-row">
          <input type="checkbox" id="opt-alt-batch-confirm" checked />
          <span class="option-text">
            <span class="option-title">Ask to confirm before revealing</span>
            <span class="option-desc">Shows a confirmation dialog before opening multiple letter-marked cells at once.</span>
          </span>
        </label>

        <label class="option-item">
          <input type="checkbox" id="opt-show-reveal-all" checked />
          <span class="option-text">
            <span class="option-title">Show "Reveal All Unflagged" button</span>
            <span class="option-desc">Displays a one-click button to reveal every remaining unflagged cell once your flag count matches the total mine count.</span>
          </span>
        </label>
      </div>
      <div class="modal-actions">
        <button id="options-reset" class="btn" type="button">Reset Defaults</button>
        <button id="options-close" class="btn btn-open" type="button">Close</button>
      </div>
    </div>
  </div>

  <div id="confirm-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="confirm-title">
    <div class="modal-card">
      <h3 id="confirm-title">Confirm Opening Multiple Cells</h3>
      <p id="confirm-message"></p>
      <div class="modal-actions">
        <button id="confirm-cancel" class="btn">Cancel</button>
        <button id="confirm-ok" class="btn btn-open">Open Cells</button>
      </div>
    </div>
  </div>`;
  }

  window.buildAppMarkup = buildAppMarkup;

  if (typeof document !== "undefined") {
    const root = document.getElementById("app-root");
    if (root) {
      const isDev =
        window.APP_MODE === "dev" ||
        (document.body && document.body.dataset && document.body.dataset.mode === "dev");
      root.innerHTML = buildAppMarkup(isDev);
    }
  }
})();
