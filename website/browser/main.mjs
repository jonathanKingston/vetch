import { render } from "../dist/host.mjs";
const mode = document.querySelector('#counter-mode');
const status = document.querySelector('#counter-status');
const buttons = [['increment', true], ['decrement', false]].map(([id,direction])=>[document.getElementById(id),direction]);
let count = 0, update, generation = 0;
let direct;
const labels = {js: 'emitted JavaScript', wasm: 'direct Rust → Wasm', 'js-vm': 'JavaScript bytecode interpreter', 'wasm-vm': 'Wasm bytecode interpreter'};
const vmLoaders = {
  'js-vm': () => import('./counter-js-vm.mjs').then(module=>module.loadCounter()),
  'wasm-vm': () => import('./counter-wasm-vm.mjs').then(module=>module.loadCounter()),
};
const vmKernels = Object.create(null);
async function choose() {
  const selection = mode.value;
  const request = ++generation;
  for (const [button] of buttons) button.disabled = true;
  status.textContent = 'Loading counter kernel…';
  try {
    let kernel;
    if (selection === 'wasm') {
      direct ??= WebAssembly.instantiateStreaming(fetch(new URL('./counter.wasm', import.meta.url))).catch(error=>{direct=undefined;throw error;});
      const { instance } = await direct;
      kernel = (value, increase) => instance.exports.update_count(value, Number(increase)) >>> 0;
    } else if (Object.hasOwn(vmLoaders, selection)) {
      const pending = vmKernels[selection] ??= vmLoaders[selection]();
      try { kernel = await pending; } catch (error) {
        if (vmKernels[selection] === pending) delete vmKernels[selection];
        throw error;
      }
    } else {
      kernel = (await import('../dist/counter.mjs')).update_mut;
    }
    if (request !== generation) return;
    update = kernel;
    status.textContent = 'Counter kernel: ' + labels[selection] + '.';
    for (const [button] of buttons) button.disabled = false;
  } catch {
    if (request === generation) status.textContent = 'Could not load that kernel. Choose another mode to continue.';
  }
}
render(count);
for (const [button,increase] of buttons) button.addEventListener('click',()=>{count=update(count,increase);render(count);});
mode.addEventListener('change',()=>{
  const url = new URL(location.href);
  if (mode.value !== 'js') url.searchParams.set('mode',mode.value);
  else url.searchParams.delete('mode');
  history.replaceState(null,'',url);
  choose();
});
const requestedMode = new URL(location.href).searchParams.get('mode');
mode.value = Object.hasOwn(labels, requestedMode) ? requestedMode : 'js';
choose();
