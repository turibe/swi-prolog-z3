// The sudoku page. The grid is a string of 81 characters, each a digit, or a dot for an empty cell. Cells go from 0 to 80.

const empty = ".".repeat(81);
const digits = "123456789";

let grid = empty;
let past = [];                            // the grids before, for Undo
let selected = 0;
let puzzles = [];
let answered = null;                      // {grid, possible} of the last answer that had solutions
const cells = [], keys = {};

const ask = asker(show, () => { byId("answer").classList.add("stale"); showSource(null); showChecking(); });

const row = i => Math.floor(i / 9), column = i => i % 9;
const box = i => Math.floor(row(i) / 3) * 3 + Math.floor(column(i) / 3);
const together = (i, j) => row(i) === row(j) || column(i) === column(j) || box(i) === box(j);
// The digits that no cell in the same row, column or box has.
const fitting = i => [...digits].filter(d => ![...grid].some((c, j) => c === d && j !== i && together(i, j)));
const place = i => `row ${row(i) + 1}, column ${column(i) + 1}`;

// ------------------------------------------ Changing the grid

function setGrid(next, delay = 0) {
  if (next === grid) return;
  past.push(grid);
  grid = next;
  update(delay);
}

const withDigit = (g, i, d) => g.slice(0, i) + d + g.slice(i + 1);
const type = d => setGrid(withDigit(grid, selected, d), 150);

function update(delay = 0) {
  // Until there is an answer, the digits typed are shown over the old marks.
  cells.forEach((cell, i) => {
    if (grid[i] !== ".") {
      cell.className = "cell given";
      cell.textContent = grid[i];
    } else if (cell.classList.contains("given") || cell.classList.contains("clash")) {
      cell.className = "cell";
      cell.textContent = "";
    }
  });
  select(selected, false);
  showButtons();
  ask({op: "sudoku", rows: Array.from({length: 9}, (_, r) => grid.slice(9 * r, 9 * r + 9))}, delay);
}

const chosenPuzzle = () => puzzles[byId("puzzles").value].rows.join("");
const missing = () => [...chosenPuzzle()].flatMap((d, i) => d !== "." && grid[i] !== d ? [i] : []);

function showButtons() {
  byId("undo").disabled = past.length === 0;
  byId("none").disabled = grid === empty;
  byId("next").disabled = byId("all").disabled = missing().length === 0;
}

function addDigits(places) {
  const puzzle = chosenPuzzle();
  setGrid(places.reduce((g, i) => withDigit(g, i, puzzle[i]), grid));
  if (places.length === 1) select(places[0], false);
}

// ------------------------------------------ Selecting a cell

function select(i, focus = true) {
  cells[selected].classList.remove("selected");
  cells[selected].tabIndex = -1;
  selected = i;
  cells[i].classList.add("selected");
  cells[i].tabIndex = 0;
  if (focus) cells[i].focus();
  byId("where").textContent = `Digit for ${place(i)}`;
  const possible = answered && answered.grid === grid && grid[i] === "." ? answered.possible[i] : digits;
  for (const d of digits) {
    keys[d].classList.toggle("unavailable", !possible.includes(d));
    keys[d].title = possible.includes(d) ? "" : "No solution has this digit here. Choose it to see why.";
  }
  keys.erase.disabled = grid[i] === ".";
}

function onKey(event) {
  if (event.ctrlKey || event.metaKey || event.altKey) return;
  const r = row(selected), c = column(selected);
  const to = {ArrowUp: [r - 1, c], ArrowDown: [r + 1, c], ArrowLeft: [r, c - 1], ArrowRight: [r, c + 1]}[event.key];
  if (to) select((to[0] + 9) % 9 * 9 + (to[1] + 9) % 9);
  else if (event.key.length === 1 && digits.includes(event.key)) type(event.key);
  else if (["Backspace", "Delete", "0", "."].includes(event.key)) type(".");
  else return;
  event.preventDefault();
}

function build() {
  for (let i = 0; i < 81; i++) {
    cells.push(el("button", {type: "button", class: "cell", tabindex: -1, onclick: () => select(i)}));
  }
  byId("grid").append(...cells);
  byId("grid").addEventListener("keydown", onKey);
  for (const d of digits) keys[d] = el("button", {type: "button", "aria-label": `Digit ${d}`, onclick: () => type(d)}, d);
  keys.erase = el("button", {type: "button", class: "erase", onclick: () => type(".")}, "Erase");
  byId("pad").append(...digits.split("").map(d => keys[d]), keys.erase);
  byId("puzzles").addEventListener("change", showButtons);
  byId("next").addEventListener("click", () => addDigits(missing().slice(0, 1)));
  byId("all").addEventListener("click", () => addDigits(missing()));
  byId("none").addEventListener("click", () => setGrid(empty));
  byId("undo").addEventListener("click", () => { grid = past.pop(); update(); });
}

// Nothing on the page can be used before the puzzles are there: the buttons are disabled in the HTML, and there are no cells.
function start(answer) {
  if (answer.error) { showStatus(answer); return; }
  puzzles = answer.puzzles;
  build();
  byId("puzzles").append(...puzzles.map((p, i) => el("option", {value: i}, p.title)));
  update();
}

// ------------------------------------------ Answers

function show(answer) {
  showStatus(answer);
  if (answer.error) {
    byId("count").textContent = "Not known";
    byId("count").className = "";
    byId("change").textContent = "";
    return;
  }
  byId("answer").classList.remove("stale");
  showSource(answer.source);
  const none = answer.count === 0;
  byId("count").className = none ? "none" : "";
  byId("count").textContent = none ? "No solution"
    : answer.more ? `More than ${answer.count} solution${answer.count === 1 ? "" : "s"}` : answer.count === 1 ? "1 solution" : `${answer.count} solutions`;
  if (none) showConflict(answer.conflict); else showPossible(answer);
  select(selected, false);
}

function showConflict(conflict) {
  cells.forEach((cell, i) => {
    const clash = conflict !== null && conflict.includes(i);
    cell.className = "cell" + (grid[i] === "." ? "" : clash ? " given clash" : " given");
    cell.textContent = grid[i] === "." ? "" : grid[i];
    cell.setAttribute("aria-label", `${place(i)}: ${grid[i] === "." ? "empty" : grid[i]}${clash ? ", in the conflict" : ""}`);
  });
  byId("change").textContent = conflict === null ? "There was not enough time to find which digits conflict."
    : "The digits in red cannot all be there. Remove any one of them, and the rest of them can.";
}

function showPossible({possible, undecided}) {
  // What a cell showed before: its digit, or the ones it could have.
  const before = answered;
  let changed = 0;
  cells.forEach((cell, i) => {
    const now = possible[i], given = grid[i] !== ".";
    const differs = before !== null && before.possible[i] !== now;
    if (differs) changed += 1;
    cell.className = "cell" + (given ? " given" : now.length === 1 ? " settled" : "") + (differs ? " changed" : "");
    cell.setAttribute("aria-label", `${place(i)}: ${given ? now : now.length === 1 ? `only ${now}` : `can be ${list([...now], "or")}`}`);
    if (given || now.length === 1) {
      cell.textContent = now;
    } else {
      const fits = fitting(i);
      cell.replaceChildren(el("span", {class: "marks"}, [...digits].map(d =>
        now.includes(d) ? el("span", {}, d) : fits.includes(d) ? el("span", {class: "out"}, d) : el("span"))));
    }
  });
  const added = before === null ? [] : [...grid].flatMap((d, i) => d !== "." && d !== before.grid[i] ? [i] : []);
  byId("change").textContent = undecided ? "There was not enough time to check every digit, so some of those shown may be impossible."
    : added.length === 1 && changed === 0 ? "That digit already followed from the others."
    : changed > 0 ? `${changed} ${changed === 1 ? "cell" : "cells"} changed.` : "";
  answered = {grid, possible};
}

asker(start, showChecking)({op: "sudokus"});
