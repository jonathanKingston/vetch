import bind from './memory.mjs';
export default bytes => bind(new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports);
