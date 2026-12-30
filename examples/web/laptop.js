// The laptop page. The choices made are kept in the order they were made; the server gets the last one first, as the
// most important: if they conflict, the older ones give way.

const parts = [
  {id: "cpu", title: "Processor", options: [["basic", "Basic"], ["fast", "Fast"], ["workstation", "Workstation"]]},
  {id: "graphics", title: "Graphics",
   options: [["integrated", "Integrated"], ["small", "Small chip"], ["large", "Large chip"], ["titan", "Titan chip"]]},
  {id: "memory", title: "Memory", options: [[16, "16 GB"], [32, "32 GB"], [64, "64 GB"]]},
  {id: "screen", title: "Screen", options: [["standard", "Standard"], ["oled", "OLED"]]}
];
const extras = [["modem", "Modem"], ["card_reader", "Card reader"], ["second_disk", "Second disk"]];
const limits = [
  {id: "price", before: "Costs at most $", after: "", step: 50, name: v => `a price of at most $${v}`},
  {id: "weight", before: "Weighs at most", after: "kg", step: 0.1, name: v => `a weight of at most ${v} kg`},
  {id: "battery", before: "Battery lasts at least", after: "hours", step: 0.5, name: v => `a battery that lasts at least ${v} hours`}
];
const goals = [["cheapest", "Cheapest"], ["lightest", "Lightest"], ["battery", "Longest battery"], ["equipped", "Best equipped"]];

let chosen = [];                          // [{id, value}], the oldest first
let goal = "cheapest";
const buttons = [];                       // [{id, value, button}]

const result = document.querySelector(".result");
const ask = asker(show, () => { result.classList.add("stale"); showSource(null); showChecking(); });
const update = delay => ask({op: "laptop", goal, choices: [...chosen].reverse()}, delay);

const isChosen = (id, value) => chosen.some(c => c.id === id && c.value === value);

function choose(id, value, delay) {
  chosen = chosen.filter(c => c.id !== id);
  if (value !== null) chosen.push({id, value});
  mark();
  update(delay);
}

function drop(ids) {
  chosen = chosen.filter(c => !ids.includes(c.id));
  for (const limit of limits) {
    if (ids.includes(limit.id)) {
      byId(limit.id).value = "";
      checkLimit(byId(limit.id));
    }
  }
  mark();
  update();
}

// The number in the field of a limit, or null if there is none. For text that is not a number, which some browsers allow,
// the field's value is empty, as if nothing had been typed.
function checkLimit(input) {
  const value = Number(input.value);
  const wrong = input.validity.badInput || value < 0 || value > 100000;
  input.classList.toggle("invalid", wrong);
  byId(input.id + "-error").hidden = !wrong;
  return wrong || input.value === "" ? null : value;
}

function mark() {
  for (const b of buttons) b.button.setAttribute("aria-pressed", isChosen(b.id, b.value));
  for (const [value] of goals) byId("goal-" + value).setAttribute("aria-pressed", value === goal);
  byId("clear").hidden = chosen.length === 0;
}

function optionButton(id, value, label) {
  const button = el("button", {type: "button", class: "option",
                               onclick: () => choose(id, isChosen(id, value) ? null : value)}, label);
  buttons.push({id, value, button});
  return button;
}

function nameOf({id, value}) {
  const limit = limits.find(l => l.id === id);
  if (limit) return limit.name(value);
  const extra = extras.find(e => e[0] === id);
  if (extra) return "a " + extra[1].toLowerCase();
  const label = parts.find(p => p.id === id).options.find(o => o[0] === value)[1];
  return {cpu: `the ${label.toLowerCase()} processor`, memory: `${label} of memory`,
          screen: value === "oled" ? "the OLED screen" : "the standard screen",
          graphics: value === "integrated" ? "integrated graphics" : `the ${label.replace("Small", "small").replace("Large", "large")}`}[id];
}

function build() {
  const group = (title, ...content) => el("fieldset", {}, el("legend", {}, title), el("div", {class: "options"}, content));
  byId("choices").append(
    ...parts.map(p => group(p.title, p.options.map(([value, label]) => optionButton(p.id, value, label)))),
    group("Extras, in two slots", extras.map(([id, label]) => optionButton(id, true, label))),
    el("fieldset", {}, el("legend", {}, "Limits"), limits.map(l =>
      el("label", {class: "limit"}, l.before, " ",
         el("input", {id: l.id, type: "number", min: 0, max: 100000, step: "any", "aria-describedby": l.id + "-error",
                      oninput: e => choose(l.id, checkLimit(e.target), 250)}), " ", l.after,
         el("span", {id: l.id + "-error", class: "field-error", hidden: true},
            "Write this limit as a plain number, such as 1200. Until then, it is not used.")))));
  byId("goals").append(el("span", {}, "Make the rest"), ...goals.map(([value, label]) =>
    el("button", {type: "button", class: "option", id: "goal-" + value, onclick: () => { goal = value; mark(); update(); }},
       label)));
  byId("clear").addEventListener("click", () => drop(chosen.map(c => c.id)));
  mark();
}

function show(answer) {
  showStatus(answer);
  if (answer.error) return;
  result.classList.remove("stale");
  showSource(answer.source);
  for (const {id, value, button} of buttons) {
    const available = answer.options.find(o => o.id === id && o.value === value).available;
    button.classList.toggle("unavailable", !available);
    button.title = available ? "" : "Does not go with your other choices. Choose it to see why.";
  }
  showConflict(answer);
  byId("drawing").replaceChildren(draw(answer.laptop));
  byId("summary").textContent = summary(answer);
}

function showConflict({conflict, give_up}) {
  const box = byId("conflict");
  box.hidden = conflict.length === 0;
  if (box.hidden) return;
  const names = ids => ids.map(id => chosen.find(c => c.id === id)).filter(Boolean).map(nameOf);
  const [first, ...others] = names(conflict);
  box.replaceChildren(
    el("p", {}, others.length === 0 ? `No laptop can have ${first}.`
                                    : `No laptop can have all of these: ${list([first, ...others])}.`),
    el("p", {}, `The laptop shown does without ${list(names(give_up))}.`),
    el("button", {type: "button", onclick: () => drop(give_up)}, `Drop ${list(names(give_up))}`));
}

const round = (x, digits) => Number(x.toFixed(digits)).toString();

function summary({laptop, count}) {
  const label = (id, value) => parts.find(p => p.id === id).options.find(o => o[0] === value)[1].toLowerCase();
  const graphics = laptop.graphics === "integrated" ? "integrated graphics" : `a ${label("graphics", laptop.graphics)}`;
  const screen = laptop.screen === "oled" ? "an OLED screen" : "a standard screen";
  const added = laptop.extras.map(e => "a " + extras.find(x => x[0] === e)[1].toLowerCase());
  const things = [`a ${label("cpu", laptop.cpu)} processor`, graphics, `${laptop.memory} GB of memory`, screen, ...added];
  const all = list(things);
  return `It has ${all}. ` +
    (count === 1 ? "Only this combination of parts fits." : `${count} combinations of parts fit, not counting extras.`);
}

// The laptop, opened: the screen has the figures, and the board below has the parts.
function draw(laptop) {
  const text = (x, y, content, attributes = {}) => svg("text", {x, y, ...attributes}, content);
  const chip = (x, y, size, name, kind) => {
    const pins = [];
    for (let i = 10; i <= size - 14; i += 14) {
      pins.push(svg("rect", {x: x + i, y: y - 6, width: 5, height: size + 12, class: "contact"}),
                svg("rect", {x: x - 6, y: y + i, width: size + 12, height: 5, class: "contact"}));
    }
    return svg("g", {}, pins, svg("rect", {x, y, width: size, height: size, rx: 4, class: "chip " + kind}),
               text(x + size / 2, y + size / 2 + 5, name, {class: "on-chip"}));
  };
  const caption = (x, y, content) => text(x, y, content, {class: "caption"});
  const sizes = {small: 66, large: 88, titan: 110};
  const cpu = {basic: ["Basic", 74], fast: ["Fast", 92], workstation: ["Workstation", 110]}[laptop.cpu];
  const sticks = [0, 1, 2, 3].map(i => {
    const used = i < laptop.memory / 16, y = 362 + i * 29;
    return svg("g", {},
      svg("rect", {x: 372, y, width: 196, height: 20, rx: 2, class: used ? "chip" : "empty"}),
      used && [0, 1, 2, 3, 4, 5, 6, 7].map(j => svg("rect", {x: 380 + j * 23.5, y: y + 15, width: 14, height: 5, class: "contact"})));
  });
  const slots = [0, 1].map(i => {
    const extra = laptop.extras[i], x = 372 + i * 103;
    return svg("g", {}, svg("rect", {x, y: 526, width: 93, height: 62, rx: 4, class: extra ? "chip" : "empty"}),
               extra ? text(x + 46, 562, {modem: "Modem", card_reader: "Cards", second_disk: "Disk"}[extra], {class: "on-chip"})
                     : text(x + 46, 562, "Free", {class: "caption middle"}));
  });
  const charge = Math.min(1, laptop.hours / 5);
  return svg("svg", {viewBox: "0 0 640 606", class: "laptop", "aria-hidden": "true"},
    svg("path", {d: "M42 292V22Q42 4 60 4H580Q598 4 598 22V292Z", class: "lid"}),
    svg("rect", {x: 56, y: 18, width: 528, height: 258, rx: 5, class: "display " + laptop.screen}),
    svg("g", {class: "figures " + laptop.screen},
      text(320, 146, "$" + round(laptop.price, 2), {class: "price"}),
      text(320, 198, `${round(laptop.weight, 2)} kg`, {class: "figure"}),
      text(320, 232, `${round(laptop.hours, 1)} hours of battery`, {class: "figure"})),
    svg("rect", {x: 92, y: 292, width: 456, height: 8, class: "hinge"}),
    svg("rect", {x: 26, y: 300, width: 588, height: 306, rx: 18, class: "board"}),
    caption(66, 342, "Processor"), chip(72, 360, cpu[1], cpu[0], ""),
    caption(210, 342, "Graphics"),
    laptop.graphics === "integrated"
      ? svg("g", {}, svg("rect", {x: 214, y: 360, width: 110, height: 110, rx: 4, class: "empty"}),
            text(269, 411, "In the", {class: "caption middle"}), text(269, 431, "processor", {class: "caption middle"}))
      : chip(214, 360, sizes[laptop.graphics], {small: "Small", large: "Large", titan: "Titan"}[laptop.graphics], ""),
    caption(372, 342, `Memory, ${laptop.memory} GB`), sticks,
    caption(66, 512, "Battery"),
    svg("rect", {x: 66, y: 526, width: 258, height: 62, rx: 8, class: "empty"}),
    svg("rect", {x: 71, y: 531, width: 248 * charge, height: 52, rx: 5, class: "charge"}),
    caption(372, 512, "Slots"), slots);
}

build();
update();
