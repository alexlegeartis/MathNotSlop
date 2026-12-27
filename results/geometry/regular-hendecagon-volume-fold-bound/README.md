# A Volume Bound for Folds of the Regular Hendecagon (2007)

Every Alexandrov perimeter gluing of a unit-area regular hendecagon has volume less than 0.016. This settles the comparison with the square in the Akiyama–Nakamura conjecture reported in [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). The exact hendecagon maximum is not determined.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Exact coefficient generator](generate_hendecagon_tables.py) and [interval checker](verify_hendecagon.js)

With Python 3, SymPy and Node.js installed, run:

    python3 generate_hendecagon_tables.py > tables.json
    node verify_hendecagon.js < tables.json

The exact verifier covers 729 ordinary charts and a final chart with a two-layer endpoint realization. Floating-point calculations propose boxes; acceptance uses directed integer interval arithmetic.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max). Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
