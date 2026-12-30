// The puzzle page. The clues come from the server, and are known by their number, from 0.

const sorts = [                           // the rooms of each house, from the top
  {id: "color", title: "Color", values: ["red", "green", "white", "yellow", "blue"]},
  {id: "person", title: "Person", values: ["brit", "swede", "dane", "norwegian", "german"]},
  {id: "drink", title: "Drink", values: ["tea", "coffee", "milk", "beer", "water"]},
  {id: "smoke", title: "Smoke", values: ["pallmall", "dunhill", "blends", "bluemaster", "prince"]},
  {id: "pet", title: "Pet", values: ["dogs", "birds", "cats", "horses", "fish"]}
];
const names = {pallmall: "Pall Mall", bluemaster: "BlueMaster"};
const nameOf = value => names[value] || value[0].toUpperCase() + value.slice(1);

let boxes = [], notes = [];               // of each clue
const houses = [];                        // for each house, {roof, rooms}, with the elements of the values
let before = null;                        // the clues, the count and the houses of the last answer

const ask = asker(show, () => { byId("answer").classList.add("stale"); showSource(null); showChecking(); });
const checked = () => boxes.flatMap((box, i) => box.checked ? [i] : []);

function update() {
  const clues = checked();
  byId("next").disabled = byId("all").disabled = clues.length === boxes.length;
  byId("none").disabled = clues.length === 0;
  ask({op: "puzzle", clues});
}

function checkAll(value) {
  for (const box of boxes) box.checked = value;
  update();
}

function build() {
  for (let h = 1; h <= 5; h++) {
    const stripes = {}, rooms = {};
    const roof = el("div", {class: "roof", "aria-hidden": "true"}, sorts[0].values.map(v => stripes[v] = el("span", {class: v})));
    const walls = sorts.map(({id, title, values}) => {
      const items = {};
      const list = el("ul", {class: "room", "aria-label": title}, values.map(v => items[v] = el("li", {}, nameOf(v))));
      rooms[id] = {list, items};
      return list;
    });
    houses.push({stripes, rooms});
    byId("houses").append(el("section", {class: "house", "aria-label": `House ${h}`},
                             roof, el("div", {class: "walls"}, walls), el("h3", {}, h)));
  }
  byId("next").addEventListener("click", () => { boxes.find(box => !box.checked).checked = true; update(); });
  byId("all").addEventListener("click", () => checkAll(true));
  byId("none").addEventListener("click", () => checkAll(false));
}

function start(answer) {
  if (answer.error) { showStatus(answer); return; }
  byId("clues").append(...answer.clues.map((text, i) => {
    boxes[i] = el("input", {type: "checkbox", onchange: update});
    notes[i] = el("span", {class: "note"});
    return el("li", {}, el("label", {}, boxes[i], el("span", {}, text), notes[i]));
  }));
  update();
}

function show(answer) {
  showStatus(answer);
  if (answer.error) return;
  byId("answer").classList.remove("stale");
  showSource(answer.source);
  byId("count").textContent = answer.count === 1 ? "1 solution" : `${answer.count.toLocaleString("en-US")} solutions`;
  byId("fish").textContent = answer.fish.length === 5 ? "Anyone could own the fish."
    : `The fish ${answer.fish.length === 1 ? "belongs" : "could belong"} to ${list(answer.fish.map(p => "the " + nameOf(p)), "or")}.`;
  notes.forEach((note, i) => { note.textContent = answer.implied.includes(i) ? "Follows from the clues you checked" : ""; });
  let changed = 0;
  answer.houses.forEach((possible, h) => {
    const {stripes, rooms} = houses[h];
    for (const {id, values} of sorts) {
      rooms[id].list.classList.toggle("known", possible[id].length === 1);
      const differs = before !== null && values.some(v => possible[id].includes(v) !== before.houses[h][id].includes(v));
      rooms[id].list.classList.toggle("changed", differs);
      if (differs) changed += 1;
      for (const v of values) {
        const out = !possible[id].includes(v);
        rooms[id].items[v].classList.toggle("out", out);
        if (id === "color") stripes[v].classList.toggle("out", out);
      }
    }
  });
  showChange(answer, changed);
}

// What one more clue did, and what the red outlines are, if there are any.
function showChange({count, houses}, changed) {
  const clues = checked();
  const one = before && clues.length === before.clues.length + 1 && before.clues.every(i => clues.includes(i));
  const times = one ? before.count / count : 0;
  const effect = !one ? "" : times === 1 ? "That clue ruled out nothing new."
    : `That clue left about 1 solution in ${times.toLocaleString("en-US", {maximumFractionDigits: 0})}.`;
  byId("change").textContent = effect + (changed ? " Outlined in red: what changed." : "");
  before = {clues, count, houses};
}

build();
asker(start)({op: "clues"});
