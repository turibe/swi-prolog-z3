// The policy page. The rules are kept as the server gives them:
//   {name, effect, who: {kind, departments or pattern}, actions, path, from}
// and what should never happen has the same form.

const departments = ["engineering", "finance", "contractor"];
const actions = ["read", "write", "delete"];

let original = null, fixed = null;
let rules = [];
let never = {effect: "deny", who: {kind: "employees", departments: ["engineering", "contractor"]},
             actions: ["read"], path: "/projects/payroll/.*", from: "anywhere"};
let request = {who: {kind: "employee", department: "contractor"}, action: "write",
               path: "/projects/apollo/docs/plan.txt", ip: "203.0.113.9"};
let rows = [];                            // the table row of each rule
let added = 0;

const copy = value => JSON.parse(JSON.stringify(value));
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

const askPolicy = asker(showPolicy, policyChecking), askRequest = asker(showRequest, requestChecking);

const policyChanged = (delay = 250) => askPolicy({op: "policy", rules, original, never}, delay);
const requestChanged = (delay = 250) => askRequest({op: "request", rules, request}, delay);

function changed(delay) {
  policyChanged(delay);
  requestChanged(delay);
}

// ------------------------------------------ Editing

function select(label, options, value, onchange) {
  return el("select", {"aria-label": label, onchange: e => onchange(e.target.value)},
            options.map(([v, text]) => el("option", {value: v, selected: v === value}, text)));
}

function textInput(label, field, value, onchange) {
  return el("input", {type: "text", "aria-label": label, "data-field": field, value, spellcheck: "false", autocapitalize: "off",
                      maxlength: 200, oninput: e => onchange(e.target.value)});
}

function checks(label, field, all, chosen, onchange) {
  let now = chosen;
  return el("span", {class: "checks", role: "group", "aria-label": label, "data-field": field}, all.map(value =>
    el("label", {}, el("input", {type: "checkbox", checked: now.includes(value), onchange: e => {
      now = all.filter(v => v === value ? e.target.checked : now.includes(v));
      onchange(now);
    }}), value)));
}

// Who a rule is about. The second part depends on the first, so it is made again when that changes.
function whoEditor(rule, onchange) {
  const box = el("span", {class: "who"});
  const make = () => box.replaceChildren(...[
    select("Who", [["anyone", "Anyone"], ["employees", "Employees in"], ["services", "Services called"]], rule.who.kind, kind => {
      rule.who = {anyone: {kind}, employees: {kind, departments: [...departments]}, services: {kind, pattern: ".*"}}[kind];
      make();
      onchange();
    }),
    rule.who.kind === "employees" &&
      checks("Departments", "who", departments, rule.who.departments, v => { rule.who.departments = v; onchange(); }),
    rule.who.kind === "services" &&
      textInput("Name of the service, a regular expression", "who", rule.who.pattern, v => { rule.who.pattern = v; onchange(); })
  ].filter(Boolean));
  make();
  return box;
}

const actionsEditor = (rule, onchange) =>
  checks("Actions", "actions", actions, rule.actions, v => { rule.actions = v; onchange(); });
const pathEditor = (rule, onchange) =>
  textInput("Path, a regular expression", "path", rule.path, v => { rule.path = v; onchange(); });
const fromEditor = (rule, onchange) =>
  textInput("From: anywhere, or a block such as 10.0.0.0/8", "from", rule.from, v => { rule.from = v; onchange(); });

function showRules() {
  rows = rules.map((rule, i) => {
    const row = el("tr", {class: rule.effect},
      el("th", {scope: "row"}, rule.name, el("span", {class: "note"})),
      el("td", {}, select("Effect", [["allow", "Allow"], ["deny", "Deny"]], rule.effect, v => {
        rule.effect = v;
        row.className = v;
        changed();
      })),
      el("td", {}, whoEditor(rule, changed)),
      el("td", {}, actionsEditor(rule, changed)),
      el("td", {}, pathEditor(rule, changed)),
      el("td", {}, fromEditor(rule, changed)),
      el("td", {}, el("button", {type: "button", class: "plain", "aria-label": `Remove the rule ${rule.name}`, onclick: () => {
        rules.splice(i, 1);
        showRules();
        changed(0);
      }}, "Remove")));
    return row;
  });
  byId("rules").replaceChildren(...rows);
  byId("add").disabled = rules.length >= 20;
}

function load(policy) {
  rules = copy(policy);
  showRules();
  changed(0);
}

function showRequestForm() {
  const who = request.who;
  const value = who.kind === "employee" ? who.department : who.kind;
  byId("request").replaceChildren(...[
    select("Who", [...departments.map(d => [d, employee(d)]), ["service", "The service called"], ["anonymous", "Someone not signed in"]],
           value, v => {
             request.who = departments.includes(v) ? {kind: "employee", department: v}
                         : v === "service" ? {kind: "service", name: "backup-7"} : {kind: "anonymous"};
             showRequestForm();
             requestChanged(0);
           }),
    who.kind === "service" && textInput("Name of the service", "who", who.name, v => { who.name = v; requestChanged(); }),
    select("Action", actions.map(a => [a, "wants to " + a]), request.action, v => { request.action = v; requestChanged(0); }),
    textInput("Path", "path", request.path, v => { request.path = v; requestChanged(); }),
    el("span", {class: "from"}, "from ", textInput("Address", "ip", request.ip, v => { request.ip = v; requestChanged(); }))
  ].filter(Boolean));
}

// ------------------------------------------ Answers in words

function employee(department) {
  return {engineering: "An engineer", finance: "Someone in finance", contractor: "A contractor"}[department];
}

function whoName(who) {
  return who.kind === "employee" ? employee(who.department)
       : who.kind === "service" ? `The service called “${who.name}”` : "Someone not signed in";
}

const describe = r => [whoName(r.who), ` can ${r.action} `, el("code", {}, r.path === "" ? "(an empty path)" : r.path), ` from ${r.ip}`];

// "The rule “lab” allows it", for the rules with this effect.
function ruled(ids, effect) {
  const names = ids.filter(i => rules[i].effect === effect).map(i => `“${rules[i].name}”`);
  return names.length === 0 ? "" : names.length === 1 ? `The rule ${names[0]} ${effect === "deny" ? "denies" : "allows"} it.`
       : `The rules ${list(names)} ${effect} it.`;
}

function clearErrors(place) {
  for (const input of place.querySelectorAll(".invalid")) input.classList.remove("invalid");
  for (const note of place.querySelectorAll(".field-error")) note.remove();
}

// An error about something typed goes next to it.
function showError(answer, place) {
  const input = place && place.querySelector(`[data-field="${answer.field}"]`);
  if (!input) return false;
  input.classList.add("invalid");
  input.after(el("span", {class: "field-error"}, answer.error));
  return true;
}

// An answer about the old rules must not stay next to the new ones.
function policyChecking() {
  showSource(null);
  showChecking();
  byId("verdict").className = "verdict";
  byId("verdict").replaceChildren(el("p", {}, "Checking…"));
  byId("compared").replaceChildren(el("p", {}, "Checking…"));
  clearMarks();
}

function requestChecking() {
  byId("tried").className = "";
  byId("tried").replaceChildren(el("p", {}, "Checking…"));
}

function clearMarks() {
  rows.forEach(row => { row.querySelector(".note").textContent = ""; row.classList.remove("culprit"); });
}

function showPolicy(answer) {
  clearErrors(byId("never"));
  clearErrors(byId("rules"));
  showStatus(answer);
  const verdict = byId("verdict"), compared = byId("compared");
  if (answer.error) {
    const marked = showError(answer, answer.rule === "never" ? byId("never") : rows[answer.rule]);
    if (marked) byId("status").textContent = "";
    verdict.className = "verdict";
    verdict.replaceChildren(el("p", {}, !marked ? answer.error : answer.rule === "never" ? "Correct the error above to get an answer."
                                                               : "Correct the error marked in the rules to get an answer."));
    compared.replaceChildren();
    return;
  }
  showSource(answer.source);
  const {leak} = answer;
  verdict.className = "verdict " + {true: "leaks", false: "safe", unknown: ""}[leak.found];
  verdict.replaceChildren(...(leak.found === true
    ? [el("strong", {}, "It can happen"),
       el("p", {}, describe(leak.request), ". ", ruled(leak.rules, "allow"))]
    : leak.found === false
    ? [el("strong", {}, "It cannot happen"), el("p", {}, "Z3 has proved that no request gets through, whatever the path or the address.")]
    : [el("strong", {}, "Z3 could not decide"), el("p", {}, "It ran out of time. Simpler patterns can help.")]));
  if (leak.found === true) leak.rules.forEach(i => rows[i].classList.add("culprit"));
  answer.useless.forEach(i => {
    rows[i].querySelector(".note").textContent = "Has no effect";
    rows[i].querySelector(".note").title = "Without this rule, the policy would allow the same requests.";
  });
  answer.undecided.forEach(i => {
    rows[i].querySelector(".note").textContent = "Effect not known";
    rows[i].querySelector(".note").title = "There was not enough time to check if the policy needs this rule.";
  });
  showCompared(answer, compared);
}

function showCompared({more, less}, box) {
  const known = more.found !== "unknown" && less.found !== "unknown";
  const verdict = !known ? "Z3 could not decide in time how they differ."
    : more.found && less.found ? "Your policy allows some requests that the original refuses, and the other way around."
    : more.found ? "Your policy is looser: it allows all that the original does, and more."
    : less.found ? "Your policy is stricter: it only takes permissions away."
    : same(rules, original) ? "You have not changed any rule."
    : "Your policy allows exactly the same requests, although the rules differ.";
  box.replaceChildren(...[
    el("p", {}, verdict),
    more.found === true && el("p", {}, "Now allowed: ", describe(more.request), "."),
    less.found === true && el("p", {}, "No longer allowed: ", describe(less.request), ".")
  ].filter(Boolean));
}

function showRequest(answer) {
  const box = byId("tried");
  box.className = "";
  for (const note of byId("request").querySelectorAll(".field-error")) note.remove();
  for (const input of byId("request").querySelectorAll(".invalid")) input.classList.remove("invalid");
  if (answer.error) {
    box.replaceChildren();
    if (answer.rule === null) showError(answer, byId("request"));
    else if (answer.rule === undefined) box.replaceChildren(el("p", {}, answer.error));
    return;
  }
  if (answer.allowed) {
    box.className = "allowed";
    box.replaceChildren(el("p", {}, el("strong", {}, "Allowed."), " ", ruled(answer.rules, "allow")));
    return;
  }
  const fact = {who: whoName(request.who).replace(/^./, c => c.toLowerCase()) + " is asking", action: `the action is ${request.action}`,
                path: "the path is this one", ip: `it comes from ${request.ip}`};
  const change = ({id, value}) =>
    id === "who" ? [`${whoName(value).replace(/^./, c => c.toLowerCase())} asked`]
    : id === "path" ? ["the path were ", el("code", {}, value)]
    : id === "ip" ? [`it came from ${value}`] : [`the action were ${value}`];
  box.className = "refused";
  box.replaceChildren(...[
    el("p", {}, el("strong", {}, "Refused."), " ", ruled(answer.rules, "deny") || "No rule allows it."),
    answer.blame.length === 0 ? el("p", {}, "This policy does not allow anything.")
      : answer.blame.length < 4 && el("p", {}, `This is enough to refuse it, whatever the rest: ${list(["who", "action", "path", "ip"].filter(id => answer.blame.includes(id)).map(id => fact[id]))}.`),
    answer.changes.length > 0 && el("p", {}, "It would be allowed if ",
      answer.changes.flatMap((c, i) => [i > 0 ? " and " : "", ...change(c)]), ".")
  ].filter(Boolean));
}

// ------------------------------------------ Start

function start(answer) {
  if (answer.error) { showStatus(answer); return; }
  original = answer.first;
  fixed = answer.fixed;
  byId("never").append(whoEditor(never, policyChanged), el("span", {}, "can"), actionsEditor(never, policyChanged),
                       pathEditor(never, policyChanged), el("span", {class: "from"}, "from ", fromEditor(never, policyChanged)));
  showRequestForm();
  byId("add").addEventListener("click", () => {
    added += 1;
    rules.push({name: `new ${added}`, effect: "allow", who: {kind: "employees", departments: ["engineering"]}, actions: ["read"],
                path: "/projects/.*", from: "anywhere"});
    showRules();
    changed(0);
  });
  byId("fixed").addEventListener("click", () => load(fixed));
  byId("original").addEventListener("click", () => load(original));
  load(original);
}

asker(start)({op: "policies"});
