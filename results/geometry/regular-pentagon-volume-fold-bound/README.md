# A Volume Bound for Folds of the Regular Pentagon (2007)

Every convex Alexandrov perimeter gluing of a unit-area regular pentagon has volume less than 0.054. This is below the square's maximum. The proof covers both branched gluings and the full continuous family of perimeter-halving gluings; it does not determine the exact pentagon maximum.

This settles the pentagon case of the comparison reported in [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5).

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Complete perimeter-halving coverage checker](verify_pentagon_coverage.js)

With Node.js and Python 3 with SymPy installed, replay:

    python3 verify_pentagon_endpoints.py
    python3 verify_pentagon_flip.py
    python3 verify_pentagon_bounds.py
    node verify_pentagon_coverage.js

The independently replayed cover has 151 accepted ordinary intervals for the four-ring case, 3,390 for the five-ring case, and four endpoint or transition checks. Numerical proposals do not enter the proof tests.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
