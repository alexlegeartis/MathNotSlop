# A Volume Bound for Folds of the Regular Octagon (2007)

Every Alexandrov perimeter gluing of a unit-area regular octagon has volume less than 0.03. This settles the comparison with the square in the Akiyama–Nakamura conjecture reported in [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). It does not determine the octagon's exact maximum.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Exact coefficient generator](generate_octagon_tables.py) and [interval checker](verify_octagon.js)

With Python 3, SymPy and Node.js installed:

    { printf '['; python3 generate_octagon_tables.py 0;
      printf ','; python3 generate_octagon_tables.py 1;
      printf ']'; } | node verify_octagon.js

The certificate covers 656 ordinary intervals in the first chart, 134 in the second, and the transition with two simultaneous crease changes. The arithmetic checks do not rely on numerical approximations.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
