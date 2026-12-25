import { sample, workload } from "./inputs.mjs";
export const cases = [
  ["empty", "", []],
  ["literal BOM", "\uFEFF\uFEFFx,\uFEFF", [["\uFEFFx", "\uFEFF"]]],
  ["blank", "\n", [[""]]],
  ["empty fields", ",,\n\n", [["", "", ""], [""]], ["2:Width"]],
  [
    "terminal comma",
    "a,b\n1,",
    [
      ["a", "b"],
      ["1", ""],
    ],
  ],
  [
    "BOM",
    "\uFEFFα,🍇\r\nQuébec,β\r\n",
    [
      ["α", "🍇"],
      ["Québec", "β"],
    ],
  ],
  [
    "escapes",
    '"a,b","""",""\r\n"☕\r\nx",z,y\n',
    [
      ["a,b", '"', ""],
      ["☕\nx", "z", "y"],
    ],
  ],
  ["width", "x,y\n1\n2,3,4", [["x", "y"], ["1"], ["2", "3", "4"]], ["2:Width", "3:Width"]],
  [
    "bare",
    'a,b\n1,x"y',
    [
      ["a", "b"],
      ["1", 'x"y'],
    ],
    ["2:StrayQuote"],
    [true, false],
  ],
  ["unclosed", 'x,"👋\n', [["x", '"👋\n']], ["1:MissingQuotes"], [false, true]],
  [
    "suffix",
    'x,"a"b\n2,z\n',
    [
      ["x", '"a"b'],
      ["2", "z"],
    ],
    ["1:InvalidQuotes"],
    [false, false],
  ],
  ["space", '"x" ,2', [['"x" ', "2"]], ["1:InvalidQuotes"], [false, false]],
  ["sample", sample, undefined, ["4:Width", "6:Width", "7:StrayQuote", "10:InvalidQuotes"], [false, false]],
  ["boundary", "x".repeat(4095) + '🍇,"ab""c"', [["x".repeat(4095) + "🍇", 'ab"c']]],
  ["timed", workload()],
];
