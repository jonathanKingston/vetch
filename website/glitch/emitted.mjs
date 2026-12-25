
function panic(){throw Error("Rust panic")}
function read(b,i){if(i>=b.length)panic();return b[i]}
function add(x,y){const n=x+y;if(n>4294967295)panic();return n}
function slice(b){if(!(b instanceof Uint8Array)||b.length>4294967295)throw TypeError("Expected a Rust byte slice")}
function word(x){if(!Number.isInteger(x)||x<0||x>4294967295)throw RangeError("Expected a Rust u32");return x}
function flag(x){if(typeof x!=="boolean")throw TypeError("Expected a Rust bool");return +x}
function sub(x,y){if(x<y)panic();return x-y}
function rem(x,y){if(!y)panic();return x%y||0}
function mul(x,y){const n=x*y;if(n>4294967295)panic();return n}
const table=[];
function f20(b,x17,x18,x19,x20,x21,x22){
let x23;
let x25;
let x48;
let x69;
let x89;
let x96;
let x110;
let x115;
let x131;
let x176;
let x236;
let x240;
x23=rem(x17,1024);
x25=sub(x23,rem(x23,4));
if((+(x19>7))){
x25=sub(x23,rem(x23,8));
}
else{
}
if((+(x19>15))){
x25=sub(x23,rem(x23,16));
}
else{
}
if((+(x19>31))){
x25=sub(x23,rem(x23,32));
}
else{
}
x48=add(add(rem(x18,4096),x25),add(add(rem(x22,4),rem(x22,4)),rem(x22,4)));
x69=mul(x48,4);
x89=add(mul(x69,18),x48);
x96=rem(add(add(rem(x89,512),rem(x89,64)),rem(x69,512)),512);
if((+(x20>100))){
x20=100;
}
else{
}
x110=120;
if((+(rem(x96,128)<x20))){
x115=rem(add(rem(x96,64),x20),64);
if((+(rem(x96,2)===0))){
x110=sub(x110,x115);
}
else{
x110=add(x110,x115);
}
}
else{
}
if((+(x21>40))){
x21=40;
}
else{
}
x131=rem(add(add(add(add(add(x89,x23),x23),x23),x96),x96),256);
x176=mul(x21,256);
x236=mul(x131,32768);
x240=add(x236,x236);
return add(add(x110,x176),x240);
}
function f21(b,x4,x5,x6,x7,x8,x9){
let x2;
slice(b);
word(x4);
word(x5);
word(x6);
word(x7);
word(x8);
word(x9);
x2=f20(b,x4,x5,x6,x7,x8,x9);
return x2;
}
export {f21 as "stream"};
