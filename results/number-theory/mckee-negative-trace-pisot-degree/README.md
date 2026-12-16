# The least degree of a negative-trace Pisot number (2000)

**Answer:** 16. The exhaustive proof rules out degrees 3 through 15, and degrees 1 and 2 are elementary. McKee and Smyth's known degree-16 example attains the bound. The original minimum-degree question is in [McKee (2000), pp. 373–374](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9345.pdf#page=1).

- [Article PDF](note.pdf), [LaTeX source](note.tex), and [proof in Markdown](solution.md)
- [Exact replay](replay.jsonl), [verifier](verify.js), and [replay checker](check-run.js)

To replay with Node.js, run `node verify.js > run.jsonl && node check-run.js run.jsonl`. The full run enumerates all five degree-15 trace classes, excludes 324,036 compatible pairs, and certifies the degree-16 witness. It uses dyadic enclosures and exact integer arithmetic when an enclosure is inconclusive. This is not a Lean formalization.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.
