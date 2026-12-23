# NP-Hard Minesweeper

A no-guess, globally coupled Minesweeper puzzle game built in pure HTML, CSS, and JavaScript. Every generated board has a **unique logical solution** that can be solved strictly from your first click—no guessing required, and guessing after the first move is punished.

## Play Online

Play directly in your browser on GitHub Pages:

- **Play Game:** [https://alexei-kopylov.github.io/np-hard-minesweeper/](https://alexei-kopylov.github.io/np-hard-minesweeper/)
- **Developer Mode:** [https://alexei-kopylov.github.io/np-hard-minesweeper/dev.html](https://alexei-kopylov.github.io/np-hard-minesweeper/dev.html)

## Features

- **Guardian Angel (default ON):** Your first click always opens a `0` and the entire board is guaranteed solvable with pure logic from that single click.
- **Devil (default ON):** Bad luck after the first move—if any square you open could legally contain a mine given your revealed clues and total mine count, it will be a mine and a consistent mine layout is shown.
- **Three Difficulty Levels:**
  - **Easy** (`16 × 26`)
  - **Normal** (`18 × 29`)
  - **Hard** (`20 × 30`)
- **Sweep & Notes Modes:** Switch between **Sweep** (reveal/flag) and **Notes** (zero-risk `?`, flags, and color-coded letter marks `a/A`–`z/Z` for tracking coupled deductions).
- **Quality-of-Life Controls & Options Menu:**
  - Double-click a full clue (`n` covered neighbors) to flag all of them.
  - Double-click a satisfied clue to reveal all unflagged neighbors.
  - Click and hold any clue to display `clue − adjacent flags` across the board (flagged cells dim).
  - `Alt/Option + Click` on a letter-marked square acts on all squares with the same letter.
  - One-click **Reveal All Unflagged** button once all mines are flagged.
  - Unlimited **Undo / Redo** history (fatal clicks cannot be undone in Normal mode).
  - All rules and helper behaviors are configurable in the **Options** menu.
- **Developer Mode (`dev.html`):** Includes a full SAT circuit inspector, **Circuit X-Ray** overlay, **Resolve Trivial**, topology selector (`4-var`, `5-var`, `6-var`, `Weighted 2x`, `Mixed`), detailed puzzle properties, and **Undo Fatal Click**.

## Controls

| Action | Sweep Mode | Notes Mode |
| --- | --- | --- |
| **Left-click covered square** | Reveal (or clear mark) | Place `?` or lowercase letter (`a`–`z`) |
| **Right-click / Shift+Click** | Toggle flag | Toggle flag or UPPERCASE letter (`A`–`Z`) |
| **Double-click clue** | Auto-flag full clue / reveal satisfied clue | Auto-flag full clue (optional reveal) |
| **Hold clue** | Show `clue − adjacent flags` | Show `clue − adjacent flags` |
| **Alt/Option + Click** | Open / flag all matching letter marks | Mark / flag all matching letter marks |
| **Keys `A–Z` / `?`** | Switch to Notes with that brush | Switch brush |
| **Key `Space` / `1`** | Sweep mode | Switch back to Sweep mode |
| **Key `2`** | Switch to Notes mode | Notes mode |
| **`Cmd/Ctrl + Z` / `Shift+Z`** | Undo / Redo | Undo / Redo |

## Run Locally

No build step or dependencies required—open `index.html` directly in any modern browser, or start a local static server:

```bash
python3 -m http.server 8000
```

Then open [http://localhost:8000](http://localhost:8000) (or [http://localhost:8000/dev.html](http://localhost:8000/dev.html) for Developer Mode).

## Project Files

- `index.html` — Normal player mode
- `dev.html` — Developer mode with SAT circuit inspector
- `generator.js` — Client-side puzzle generator, exact cell-level uniqueness verifier, and Devil anti-guess solver
- `game.js` — Game logic, Sweep/Notes controls, and Options menu
- `style.css` — Classic Minesweeper UI styling
- `puzzle.js` — Fallback pre-generated puzzle data
