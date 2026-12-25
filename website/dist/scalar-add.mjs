function a(x,y){const value=x+y;if(value>4294967295)throw new Error("Rust panic");return value}export{a as addU32};
