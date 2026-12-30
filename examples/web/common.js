// What both pages use: making elements, and asking the server.

// el("p", {class: "note"}, "text", otherElement): text is never read as HTML.
function el(tag, attributes = {}, ...children) {
  return fill(document.createElement(tag), attributes, children);
}

function svg(tag, attributes = {}, ...children) {
  return fill(document.createElementNS("http://www.w3.org/2000/svg", tag), attributes, children);
}

function fill(element, attributes, children) {
  for (const [name, value] of Object.entries(attributes)) {
    if (name.startsWith("on")) element.addEventListener(name.slice(2), value);
    else if (value === true) element.setAttribute(name, "");
    else if (value !== false && value != null) element.setAttribute(name, value);
  }
  element.append(...children.flat(Infinity).filter(child => child != null && child !== false));
  return element;
}

const byId = id => document.getElementById(id);

// asker(show) gives a function that asks a question, and calls show with the answer. While one question is being answered,
// only the last of the new ones waits, so that the answers keep up with someone typing.
function asker(show) {
  let busy = false, next = null, timer = null;
  async function send() {
    if (busy || !next) return;
    const question = next;
    next = null;
    busy = true;
    let answer;
    try {
      const response = await fetch("/ask", {
        method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(question)
      });
      answer = await response.json();
    } catch (error) {
      answer = {error: "The server does not answer. Is examples/web.pl still running?"};
    }
    busy = false;
    if (next) send(); else show(answer);
  }
  return function ask(question, delay = 0) {
    clearTimeout(timer);
    timer = setTimeout(() => { next = question; send(); }, delay);
  };
}

function showStatus(answer) {
  const status = byId("status");
  status.classList.toggle("error", Boolean(answer.error));
  status.textContent = answer.error || `Z3 answered in ${answer.ms} ms.`;
}

function list(items, last = "and") {
  if (items.length < 2) return items.join("");
  return items.slice(0, -1).join(", ") + ` ${last} ` + items[items.length - 1];
}
