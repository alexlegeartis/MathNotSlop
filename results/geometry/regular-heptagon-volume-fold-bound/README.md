# A Volume Bound for Folds of the Regular Heptagon (2007)

Every convex Alexandrov perimeter gluing of a unit-area regular heptagon has volume less than 0.033. This settles its comparison with the square in the Akiyama–Nakamura conjecture reported by [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). The result is a strict upper bound, not an exact heptagon optimum.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Table generator](generate_heptagon_tables.py) and [interval checker](verify_heptagon.js)

With Python 3, SymPy, and Node.js installed:

    python3 generate_heptagon_tables.py | node verify_heptagon.js

The replay checks 165 ordinary parameter intervals and the terminal reflection interval using directed-rounded arithmetic.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
