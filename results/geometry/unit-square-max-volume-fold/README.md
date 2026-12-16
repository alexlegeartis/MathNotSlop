# The Maximum Volume Folded from a Square (2002)

**Status:** Exact proof for the fixed unit square. The square is also optimal among regular sheets by [the full regular-polygon theorem](../akiyama-nakamura-volume-conjecture/). The problem over arbitrary convex sheets remains open, and a [rectangular fold](../topp62-rectangle-volume-lower-bound/) has larger volume than the square, so the regular-polygon restriction is necessary.

Among all Alexandrov perimeter gluings of the unit square, one fold maximizes volume up to the square's symmetries. It is the octahedron that Alexander, Dyson and O'Rourke found numerically. Its exact folding parameter is an isolated root of a degree-23 polynomial, and its volume lies between 0.05584679309 and 0.05584679310.

- [Note (PDF)](note.pdf)
- [Proof](solution.md)
- [Original square classification and numerical optimum](https://www.science.smith.edu/~jorourke/Papers/sq.pdf)
- [TOPP #62: varying-sheet formulation](https://topp.openproblem.net/p62)

With Python 3 and SymPy installed, run `python3 verify.py` for perimeter halving and `python3 verify_y.py` for Y-shaped gluings. The independent check `python3 verify_y_independent.py` verifies the latter via 47 polynomial sign tests, with no root isolation.

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** GPT-6.3 Astra (Max) assisted with the proof and code. **AI reviewers:** Two independent GPT-6.3 Astra (Max) runs reviewed the perimeter-halving and remaining gluing arguments; the second also produced a different exact check of the Y-shaped cases.
