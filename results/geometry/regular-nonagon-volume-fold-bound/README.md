# A Volume Bound for Folds of the Regular Nonagon (2007)

Every Alexandrov perimeter gluing of a unit-area regular nonagon has volume less than 0.0222. This settles the comparison with the square in the Akiyama–Nakamura conjecture reported in [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). It does not determine the nonagon's exact maximum.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Exact coefficient generator](generate_nonagon_tables.py) and [interval checker](verify_nonagon.js)

With Python 3, SymPy and Node.js installed, run:

    python3 generate_nonagon_tables.py > tables.json
    node verify_nonagon.js < tables.json

The exact verifier covers 426 ordinary cells and one reflection endpoint cell. Floating-point calculations propose boxes; acceptance uses directed integer interval arithmetic.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max). Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
