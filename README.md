# NP-Hard Minesweeper

A no-guess, hard Minesweeper. In this game, you start with a **Guardian Angel** who ensures your first click is safe and the entire board is solvable with pure logic from that single click. After the first click, however, the angel leaves you to the **Devil**—and anything that can go wrong *will* go wrong. Be warned: these puzzles cannot be solved by local pattern recognition alone. They can be hard. In fact, **NP-hard**.

## Play Online

Play directly in your browser on GitHub Pages:

- [https://alexei-kopylov.github.io/np-hard-minesweeper/](https://alexei-kopylov.github.io/np-hard-minesweeper/)

## Features

To help you tackle hard, non-local deductions, the board comes with built-in solving aids:

- **Dimmed clues & double-click shortcuts:** Clues that already have enough adjacent flags are dimmed. You can double-click a satisfied clue to reveal all of its unflagged neighbors (careful—you may lose if your flags are wrong!). You can also double-click any clue `n` that has exactly `n` covered neighbors to flag all of them at once (this is always safe).
- **Hold to see remaining mines:** Press and hold any clue to temporarily dim flagged cells and see how many extra flags each clue still needs.
- **Notes mode & letter marking:** You may want to put notes on cells. Switch to **Notes** mode (or press any letter), then left- or right-click to place lowercase or uppercase letters.
- **Batch actions:** You can apply any action to *all* cells carrying the same letter mark by holding `Alt/Option` while clicking. For example, you can flag or reveal every cell marked `a` by `Alt`-clicking any one of them. Similarly, in **Notes** mode, you can replace every `a` with `b` (or clear them all) in a single click.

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

Built in pure HTML, CSS, and JavaScript with no build step or dependencies—open `index.html` directly in any modern browser, or start a local static server:

```bash
python3 -m http.server 8000
```

Then open [http://localhost:8000](http://localhost:8000) (or [http://localhost:8000/dev.html](http://localhost:8000/dev.html) for Developer Mode).

## Project Files

- `index.html` — Normal player mode
- `dev.html` — Developer mode: peek under the hood with a SAT circuit inspector, **Circuit X-Ray**, **Resolve Trivial**, topology controls, and **Undo Fatal Click**
- `ui.js` — Shared UI layout and Options menu rendered by both `index.html` and `dev.html`
- `generator.js` — Client-side puzzle generator, exact cell-level uniqueness verifier, and Devil anti-guess solver
- `game.js` — Game logic, Sweep/Notes controls, and Options menu
- `style.css` — Classic Minesweeper UI styling
- `puzzle.js` — Fallback pre-generated puzzle data
