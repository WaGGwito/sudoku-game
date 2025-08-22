// ----- Elements
const boardEl = document.getElementById("board");
const newGameBtn = document.getElementById("newGameBtn");
const difficultyEl = document.getElementById("difficulty");
const notesToggleBtn = document.getElementById("notesToggle");
const undoBtn = document.getElementById("undoBtn");
const redoBtn = document.getElementById("redoBtn");
const mistakesEl = document.getElementById("mistakes");
const timerEl = document.getElementById("timer");
const statusEl = document.getElementById("status");
const themeToggleBtn = document.getElementById("themeToggle");

// ----- Theme (Night/Day)
function applyTheme(theme) {
  document.documentElement.setAttribute("data-theme", theme);
  const isLight = theme === "light";
  themeToggleBtn.textContent = isLight ? "🌞 Day" : "🌙 Night";
  themeToggleBtn.setAttribute("aria-pressed", String(isLight));
}
function initTheme() {
  const saved = localStorage.getItem("sudokuTheme");
  const prefersLight =
    window.matchMedia &&
    window.matchMedia("(prefers-color-scheme: light)").matches;
  const theme = saved || (prefersLight ? "light" : "dark");
  applyTheme(theme);
}
themeToggleBtn.addEventListener("click", () => {
  const current = document.documentElement.getAttribute("data-theme") || "dark";
  const next = current === "dark" ? "light" : "dark";
  applyTheme(next);
  localStorage.setItem("sudokuTheme", next);
});

// ----- State
let selected = null; // 0..80
let notesMode = false;
let startTime = null,
  timerId = null;
let gameLocked = false;

let givens = new Array(81).fill(0); // fixed cells from puzzle
let values = new Array(81).fill(0); // player entries
let notes = Array.from({ length: 81 }, () => new Set());
let wrongSet = new Set(); // cells wrong vs solution (for "Check")

let solution = new Array(81).fill(0); // solved grid for current puzzle
let mistakes = 0;
const MAX_MISTAKES = 3;

// Undo/Redo stacks
let undoStack = [];
let redoStack = [];

// (Optional) small fallback bank if generator ever fails
const FALLBACK = {
  easy: [
    {
      puzzle:
        "000260701680070090190004500820100040004602900050003028009300074040050036703018000",
      solution:
        "435269781682571493197834562826195347374682915951743628518326974249957836763418259",
    },
  ],
  medium: [
    {
      puzzle:
        "009000000000060030800907000000000504006050700203000000000709006090020000000000200",
      solution:
        "569341872947862135832957461718296534496153728253478619325719846491628357876534293",
    },
  ],
  hard: [
    {
      puzzle:
        "000000907000420180000705026100904000050000040000507009920108000034059000507000000",
      solution:
        "413682957795423186268715326176934825952871643843567219629148573134259768587396412",
    },
  ],
};

// ----- Helpers
const id = (r, c) => r * 9 + c;
const row = (i) => Math.floor(i / 9);
const col = (i) => i % 9;

function cloneArray(arr) {
  return arr.slice();
}
function arrayFromString81(s) {
  const out = new Array(81).fill(0);
  for (let i = 0; i < 81; i++) {
    const d = parseInt(s[i], 10);
    out[i] = isNaN(d) ? 0 : d;
  }
  return out;
}
function stringFromArray81(a) {
  return a.map((n) => String(n || 0)).join("");
}

// ---------- Solver (backtracking) ----------
function solveGrid(input) {
  const grid = input.slice();
  function isSafeAt(pos, n) {
    const r = row(pos),
      c = col(pos);
    for (let cc = 0; cc < 9; cc++) if (grid[id(r, cc)] === n) return false;
    for (let rr = 0; rr < 9; rr++) if (grid[id(rr, c)] === n) return false;
    const br = Math.floor(r / 3) * 3,
      bc = Math.floor(c / 3) * 3;
    for (let rr = br; rr < br + 3; rr++) {
      for (let cc = bc; cc < bc + 3; cc++) {
        if (grid[id(rr, cc)] === n) return false;
      }
    }
    return true;
  }
  function findEmpty() {
    for (let i = 0; i < 81; i++) if (grid[i] === 0) return i;
    return -1;
  }
  function backtrack() {
    const i = findEmpty();
    if (i === -1) return true;
    const nums = [1, 2, 3, 4, 5, 6, 7, 8, 9].sort(() => Math.random() - 0.5);
    for (const n of nums) {
      if (isSafeAt(i, n)) {
        grid[i] = n;
        if (backtrack()) return true;
        grid[i] = 0;
      }
    }
    return false;
  }
  const ok = backtrack();
  return ok ? grid : null;
}

// Count solutions up to 'limit' (for uniqueness test)
function countSolutions(input, limit = 2) {
  let count = 0;
  const grid = input.slice();
  function isSafeAt(pos, n) {
    const r = row(pos),
      c = col(pos);
    for (let cc = 0; cc < 9; cc++) if (grid[id(r, cc)] === n) return false;
    for (let rr = 0; rr < 9; rr++) if (grid[id(rr, c)] === n) return false;
    const br = Math.floor(r / 3) * 3,
      bc = Math.floor(c / 3) * 3;
    for (let rr = br; rr < br + 3; rr++) {
      for (let cc = bc; cc < bc + 3; cc++) {
        if (grid[id(rr, cc)] === n) return false;
      }
    }
    return true;
  }
  function findEmpty() {
    for (let i = 0; i < 81; i++) if (grid[i] === 0) return i;
    return -1;
  }
  function backtrack() {
    if (count >= limit) return; // early stop
    const i = findEmpty();
    if (i === -1) {
      count++;
      return;
    }
    for (let n = 1; n <= 9; n++) {
      if (isSafeAt(i, n)) {
        grid[i] = n;
        backtrack();
        grid[i] = 0;
        if (count >= limit) return;
      }
    }
  }
  backtrack();
  return count;
}

// ---------- Generator ----------
function generateSolvedGrid() {
  return solveGrid(new Array(81).fill(0));
}

function targetCluesFor(diff) {
  if (diff === "easy") return 36; // ~36 clues (45 holes)
  if (diff === "hard") return 28; // ~28 clues (53 holes)
  return 32; // medium
}

function makePuzzleFromSolution(sol, diff) {
  const puzzle = sol.slice();
  const positions = [...Array(81).keys()].sort(() => Math.random() - 0.5);
  const deadline = Date.now() + 1500; // ~1.5s budget
  const targetClues = targetCluesFor(diff);

  let clues = 81;
  for (const pos of positions) {
    if (clues <= targetClues) break;
    if (Date.now() > deadline) break;

    const saved = puzzle[pos];
    if (saved === 0) continue;
    puzzle[pos] = 0;

    const solutions = countSolutions(puzzle, 2);
    if (solutions !== 1) {
      puzzle[pos] = saved; // revert
    } else {
      clues--;
    }
  }

  return { puzzle, solution: sol };
}

function generatePuzzle(diff) {
  const sol = generateSolvedGrid();
  if (!sol) return null;
  const { puzzle, solution } = makePuzzleFromSolution(sol, diff);
  return {
    puzzleStr: stringFromArray81(puzzle),
    solutionStr: stringFromArray81(solution),
  };
}

// ----- Rendering (with row/col/box highlights) -----
function indicesForRow(r) {
  return Array.from({ length: 9 }, (_, c) => id(r, c));
}
function indicesForCol(c) {
  return Array.from({ length: 9 }, (_, r) => id(r, c));
}
function indicesForBoxOf(i) {
  const r = row(i),
    c = col(i);
  const br = Math.floor(r / 3) * 3,
    bc = Math.floor(c / 3) * 3;
  const arr = [];
  for (let rr = br; rr < br + 3; rr++) {
    for (let cc = bc; cc < bc + 3; cc++) {
      arr.push(id(rr, cc));
    }
  }
  return arr;
}

function renderBoard() {
  boardEl.innerHTML = "";

  // Compute highlight peers for selected
  const peerSet = new Set();
  if (selected != null) {
    indicesForRow(row(selected)).forEach((i) => peerSet.add(i));
    indicesForCol(col(selected)).forEach((i) => peerSet.add(i));
    indicesForBoxOf(selected).forEach((i) => peerSet.add(i));
    peerSet.delete(selected);
  }

  for (let i = 0; i < 81; i++) {
    const cell = document.createElement("div");
    cell.className = "cell";
    cell.setAttribute("role", "gridcell");
    cell.setAttribute("tabindex", "0");
    cell.dataset.index = i;

    if (peerSet.has(i)) cell.classList.add("peer");
    if (i === selected) cell.classList.add("selected");

    // content
    if (givens[i] !== 0) {
      cell.classList.add("fixed");
      cell.textContent = givens[i];
    } else if (values[i] !== 0) {
      cell.textContent = values[i];
      cell.classList.add("pop");
      setTimeout(() => cell.classList.remove("pop"), 120);
    } else if (notes[i].size) {
      const n = document.createElement("div");
      n.className = "note";
      for (let k = 1; k <= 9; k++) {
        const s = document.createElement("span");
        s.textContent = notes[i].has(k) ? k : "";
        n.appendChild(s);
      }
      cell.appendChild(n);
    }

    // rule conflicts
    const v = values[i] || givens[i];
    if (v && hasConflict(i, v)) cell.classList.add("conflict");
    if (wrongSet.has(i)) cell.classList.add("conflict");

    // interactions
    cell.addEventListener("click", () => selectCell(i));
    cell.addEventListener("keydown", (e) => {
      if (gameLocked) return;
      if (e.key >= "1" && e.key <= "9") placeNumber(parseInt(e.key, 10));
      if (e.key === "Backspace" || e.key === "Delete") eraseCell();
      if (e.key === "ArrowUp") moveSelect(-9);
      if (e.key === "ArrowDown") moveSelect(9);
      if (e.key === "ArrowLeft") moveSelect(-1);
      if (e.key === "ArrowRight") moveSelect(1);
      if (e.key.toLowerCase() === "n") toggleNotes();
      if (e.ctrlKey && e.key.toLowerCase() === "z") undo();
      if (e.ctrlKey && e.key.toLowerCase() === "y") redo();
    });

    boardEl.appendChild(cell);
  }

  // UI bits
  mistakesEl.textContent = `Mistakes: ${mistakes}/${MAX_MISTAKES}`;
  undoBtn.disabled = undoStack.length === 0;
  redoBtn.disabled = redoStack.length === 0;
}

function selectCell(i) {
  selected = i;
  renderBoard();
}
function moveSelect(delta) {
  if (selected == null) {
    selected = 0;
    renderBoard();
    return;
  }
  const next = selected + delta;
  if (next >= 0 && next < 81) {
    selected = next;
    renderBoard();
  }
}

// ----- Rule checks
function hasConflict(i, n) {
  const r = row(i),
    c = col(i);

  // Row
  for (let cc = 0; cc < 9; cc++) {
    const j = id(r, cc);
    if (j !== i && (values[j] || givens[j]) === n) return true;
  }
  // Col
  for (let rr = 0; rr < 9; rr++) {
    const j = id(rr, c);
    if (j !== i && (values[j] || givens[j]) === n) return true;
  }
  // Box
  const br = Math.floor(r / 3) * 3;
  const bc = Math.floor(c / 3) * 3;
  for (let rr = br; rr < br + 3; rr++) {
    for (let cc = bc; cc < bc + 3; cc++) {
      const j = id(rr, cc);
      if (j !== i && (values[j] || givens[j]) === n) return true;
    }
  }
  return false;
}

// ----- Input handlers
function placeNumber(n) {
  if (selected == null || gameLocked) return;
  if (givens[selected] !== 0) return;

  const prev = values[selected];

  if (notesMode) {
    const existed = notes[selected].has(n);
    notes[selected][existed ? "delete" : "add"](n);
    pushUndo({ type: "noteToggle", index: selected, note: n, added: !existed });
  } else {
    values[selected] = n;
    notes[selected].clear();
    wrongSet.delete(selected);

    // mistake logic (compare to solution)
    if (solution[selected] !== 0 && n !== solution[selected]) {
      mistakes++;
      if (mistakes >= MAX_MISTAKES) {
        statusEl.textContent = "Game over — too many mistakes.";
        gameLocked = true;
      } else {
        statusEl.textContent = "Oops — that's not correct.";
      }
    } else {
      statusEl.textContent = "";
    }

    pushUndo({ type: "value", index: selected, prev, next: n });
    redoStack.length = 0;

    checkWin();
  }

  renderBoard();
}

function eraseCell() {
  if (selected == null || gameLocked) return;
  if (givens[selected] !== 0) return;
  const prev = values[selected];
  if (prev === 0 && notes[selected].size === 0) return;

  values[selected] = 0;
  notes[selected].clear();
  wrongSet.delete(selected);
  pushUndo({ type: "value", index: selected, prev, next: 0 });
  redoStack.length = 0;

  statusEl.textContent = "";
  renderBoard();
}

// ----- Undo/Redo
function pushUndo(action) {
  undoStack.push(action);
  if (undoStack.length > 500) undoStack.shift();
}
function undo() {
  if (!undoStack.length || gameLocked) return;
  const a = undoStack.pop();
  applyInverse(a);
  redoStack.push(a);
  renderBoard();
}
function redo() {
  if (!redoStack.length || gameLocked) return;
  const a = redoStack.pop();
  applyForward(a);
  undoStack.push(a);
  renderBoard();
}

function applyInverse(a) {
  if (a.type === "value") {
    values[a.index] = a.prev;
    notes[a.index].clear();
  } else if (a.type === "noteToggle") {
    if (a.added) notes[a.index].delete(a.note);
    else notes[a.index].add(a.note);
  }
  statusEl.textContent = "";
}
function applyForward(a) {
  if (a.type === "value") {
    values[a.index] = a.next;
    notes[a.index].clear();
  } else if (a.type === "noteToggle") {
    if (a.added) notes[a.index].add(a.note);
    else notes[a.index].delete(a.note);
  }
  statusEl.textContent = "";
}

undoBtn.addEventListener("click", undo);
redoBtn.addEventListener("click", redo);

// ----- Hint & Check
function giveHint() {
  if (gameLocked) return;
  const candidates = [];
  for (let i = 0; i < 81; i++) {
    if (givens[i] !== 0) continue;
    const correct = solution[i];
    if (values[i] !== correct) candidates.push(i);
  }
  if (!candidates.length) return;
  const i = candidates[Math.floor(Math.random() * candidates.length)];
  const prev = values[i];
  values[i] = solution[i];
  notes[i].clear();
  wrongSet.delete(i);
  pushUndo({ type: "value", index: i, prev, next: values[i] });
  redoStack.length = 0;
  renderBoard();
  checkWin();
}

function checkBoard() {
  wrongSet.clear();
  for (let i = 0; i < 81; i++) {
    if (givens[i] !== 0) continue;
    const v = values[i];
    if (v !== 0 && v !== solution[i]) wrongSet.add(i);
  }
  statusEl.textContent = wrongSet.size
    ? "Some entries are incorrect."
    : "Looks good so far!";
  renderBoard();
}

// Keypad
document.querySelectorAll(".keypad .key").forEach((btn) => {
  btn.addEventListener("click", () => {
    if (gameLocked) return;
    const key = btn.dataset.key;
    if (key >= "1" && key <= "9") placeNumber(parseInt(key, 10));
    if (key === "erase") eraseCell();
    if (key === "check") checkBoard();
    if (key === "hint") giveHint();
  });
});

// Notes toggle
function toggleNotes() {
  notesMode = !notesMode;
  notesToggleBtn.setAttribute("aria-pressed", String(notesMode));
  notesToggleBtn.textContent = notesMode ? "Notes On" : "Notes Off";
}
notesToggleBtn.addEventListener("click", toggleNotes);

// ----- Timer
function startTimer() {
  stopTimer();
  startTime = Date.now();
  timerId = setInterval(() => {
    const s = Math.floor((Date.now() - startTime) / 1000);
    const mm = String(Math.floor(s / 60)).padStart(2, "0");
    const ss = String(s % 60).padStart(2, "0");
    timerEl.textContent = `${mm}:${ss}`;
  }, 500);
}
function stopTimer() {
  if (timerId) {
    clearInterval(timerId);
    timerId = null;
  }
}

// ----- New game & difficulty
newGameBtn.addEventListener("click", () => startNewGame(difficultyEl.value));
difficultyEl.addEventListener("change", () => {
  statusEl.textContent = `Difficulty: ${difficultyEl.value}`;
});

async function startNewGame(diff) {
  gameLocked = false;
  mistakes = 0;
  wrongSet.clear();
  undoStack.length = 0;
  redoStack.length = 0;
  statusEl.textContent = "";

  // Prefer generator
  let generated = null;
  try {
    generated = generatePuzzle(diff);
  } catch (e) {
    generated = null;
  }

  if (generated && generated.puzzleStr && generated.solutionStr) {
    loadPuzzleString(generated.puzzleStr);
    solution = arrayFromString81(generated.solutionStr);
    statusEl.textContent = `Difficulty: ${diff} • Generated`;
  } else {
    // Fallback to embedded bank
    const list = FALLBACK[diff] || FALLBACK.easy;
    const pick = list[Math.floor(Math.random() * list.length)];
    loadPuzzleString(pick.puzzle);
    solution = arrayFromString81(pick.solution);
    statusEl.textContent = `Difficulty: ${diff} • From bank`;
  }

  startTimer();
  renderBoard();
}

// Load puzzle from 81-char string
function loadPuzzleString(s81) {
  givens.fill(0);
  values.fill(0);
  notes = Array.from({ length: 81 }, () => new Set());
  selected = null;

  for (let i = 0; i < 81; i++) {
    const d = parseInt(s81[i], 10);
    if (!isNaN(d) && d > 0) givens[i] = d;
  }
  renderBoard();
}

// ----- Win check
function checkWin() {
  for (let i = 0; i < 81; i++) {
    const need = solution[i];
    const cur = givens[i] || values[i];
    if (need === 0 || cur !== need) return false;
  }
  stopTimer();
  statusEl.textContent = "✔︎ Completed! Nice.";
  gameLocked = true;
  return true;
}

// ----- Init
initTheme();
startNewGame(difficultyEl.value);
