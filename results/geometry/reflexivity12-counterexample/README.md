# Twelve points can require four reflex vertices (2007; TOPP 66)

The exact worst-case value of the reflexivity at twelve points is \(\rho(12)=4\). This refutes the upper bound \(\rho(n)\le\lceil n/4\rceil\) in [Ackerman–Aichholzer–Keszegh's 2007 conjecture](https://cccg.ca/proceedings/2007/01b1.pdf#page=3). Their [published general upper bound](https://doi.org/10.1016/j.comgeo.2008.05.004) supplies the reverse inequality at \(n=12\).

The twelve integer points are listed in the note. Two exact implementations each exhaust all \(11!\) orders with a fixed first vertex. They agree on 12,187 simple counterclockwise cycles, of which 4,650 have four reflex vertices, 6,694 have five, 843 have six, and none has fewer than four. The [pentagonal-hull theorem](../reflexivity12-pentagonal/) remains valid: the example here has a quadrangular hull.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [C++ verifier](verify.cpp) · [Independent JavaScript verifier](verify-independent.js) · [Exact output](replay.log)

Replay: compile with `c++ -std=c++17 -O3 verify.cpp -o verify` and run `./verify`; the second checker runs with `node verify-independent.js`.

## Thirteen points

Adding the point \((-18,-14)\) to the 12-point set also gives reflexivity four. A complete enumeration of \(12!\) orders and an independent exact prefix search found no counterclockwise simple polygon with at most three reflex vertices. The published upper bound of four gives \(\rho(13)=4\).

[Proof (PDF)](thirteen-points.pdf) · [LaTeX](thirteen-points.tex) · [Full JavaScript enumeration](verify13-full.js) · [Independent C++ prefix verifier](verify13.cpp) · [Full replay](replay13.json)

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) found and screened the order type. OpenAI Dot reduced the coordinates and independently exhaustively verified them. **AI reviewers:** both implementations agree on the displayed coordinates.

The [C++17 exact verifier](verify.cpp) uses integer determinants and signed areas; no optimizer or geometric library is needed.
