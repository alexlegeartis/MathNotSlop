# Five-coordinate counterexamples to the balanced-shell conjectures

[Original multiply-union conjecture (2015)](https://arxiv.org/pdf/1511.03828v1#page=2) · [Related q-ary conjectures](https://real.mtak.hu/44388/7/44388.pdf#page=4)

Balanced shells are not extremal for pairwise union in five coordinates. At nonuniform union bound 74, the explicit caps (24,33,41,50) give 2,276,723 vectors, whereas the largest proposed template has 2,276,434. In the weight-10 layer at union bound 16, the caps (6,7,9,10) give 376 vectors versus 371. These also refute both clauses of the finite-alphabet conjecture. A separate analytic argument proves nonuniform failures for every sufficiently large union bound.

[Source](note.tex) · [Bibliography](refs.bib) · [Exact verifier](verify.py) · [Citation](CITATION.bib)

Run the finite checks with `python3 verify.py`. The proof does not claim the actual general extremal maximum or the smallest counterexample. The fixed-weight intersection statement is the equivalent reformulation, not a separate construction.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[PDF](note.pdf)

AI Usage: OpenAI Dot (Astra 6.2) developed the counterexamples and analytic proof. Independent root AI review checked both original statements, exact counts, shell equivalence and first variation; no external peer review or formal verification.

The independent finite check replayed all 1001 uniform rank vectors and nine template counts in Python.
