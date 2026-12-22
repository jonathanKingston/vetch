import * as single from "./controlled.mjs";
import * as pair from "./sequence.mjs";
import { afterTimer, fetchLength, fromPromise, fromSequence } from "./browser.mjs";

const start = document.querySelector("#start");
const cancel = document.querySelector("#cancel");
const status = document.querySelector("#status");

function show(id, result, wakes, life) {
  const row = document.getElementById(id);
  while (row.cells.length < 5) row.insertCell();
  const values = [result, wakes, life?.suspensionDrops, life?.frameDrops];
  values.forEach((value, i) => { row.cells[i + 1].textContent = value ?? "–"; });
}

async function run(id, launch, kernel = single, wake = "controlled_wake") {
  // Observe the compiled wake decision without scheduling a poll ourselves.
  let wakes = 0;
  const task = launch({
    ...kernel,
    [wake](phase, event) {
      const requested = kernel[wake](phase, event);
      if (requested) wakes++;
      return requested;
    },
  });
  show(id, "Waiting", wakes, task.lifecycle);
  try {
    const result = await task.result;
    show(id, result, wakes, task.lifecycle);
    return result;
  } catch (error) {
    if (error?.name !== "AbortError") {
      show(id, "Failed", wakes, task.lifecycle);
      throw error;
    }
    show(id, "Cancelled", wakes, task.lifecycle);
  }
}

function failed(error) {
  status.textContent = "Task failed. " + error;
}

start.onclick = async () => {
  start.disabled = true;
  status.textContent = "The timer is waiting. Cancel it or let it finish.";
  try {
    const result = await run("long", kernel => {
      const timer = afterTimer(kernel, 30000, 9);
      cancel.onclick = () => timer.cancel();
      cancel.disabled = false;
      cancel.focus();
      return timer;
    });
    status.textContent = result === undefined ? "Timer cancelled." : "Timer finished with result " + result + ".";
  } catch (error) {
    failed(error);
  } finally {
    cancel.onclick = null;
    start.disabled = false;
    if (document.activeElement === cancel) start.focus();
    cancel.disabled = true;
  }
};

show("long", "Idle");
Promise.all([
  run("promise", kernel => fromPromise(kernel, () => Promise.resolve(41))),
  run("fetch", kernel => fetchLength(kernel, "./message.txt")),
  run("short", kernel => afterTimer(kernel, 250, 6)),
  run("pair", kernel => fromSequence(kernel, () => 11, () => 31), pair, "sequence_wake"),
]).then(() => {
  start.disabled = false;
  status.textContent = "Four tasks finished. Try cancelling the longer timer.";
}, failed);
