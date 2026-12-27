# A Volume Bound for Folds of the Regular Decagon (2007)

Every Alexandrov perimeter gluing of a unit-area regular decagon has volume less than 0.04. This settles the comparison with the square in the Akiyama–Nakamura conjecture reported in [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). The exact decagon maximum is not determined.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Exact coefficient generator](generate_decagon_tables.py) and [interval checker](verify_decagon.js)

With Python 3, SymPy and Node.js installed:

    { printf '['; python3 generate_decagon_tables.py 0;
      printf ','; python3 generate_decagon_tables.py 1;
      printf ']'; } | node verify_decagon.js

The verifier covers 3,661 left-chart cells, the central Brouwer box, and 282 right-chart cells. It does not assume any crease changes occur simultaneously.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot with GPT-6.3 Astra (Max). Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
