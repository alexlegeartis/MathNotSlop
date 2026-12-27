
# Supplementary reproducibility details

## body.tex

\begin{verbatim}
python3 generate_heptagon_tables.py | node verify_heptagon.js
\end{verbatim}


python3 generate_heptagon_tables.py | node verify_heptagon.js

The generator needs SymPy. It constructs the polynomial data (including

the right endpoint. The JavaScript checker takes the generated data, and

## solution.md

    python3 generate_heptagon_tables.py | node verify_heptagon.js


    python3 generate_heptagon_tables.py | node verify_heptagon.js

The generator needs SymPy. It constructs the polynomial data (including all support and volume determinants), verifies all exact row operations and incidence, and checks the length identities for the reflection at the right endpoint. The JavaScript checker takes the generated data, and uses 100-bit fixed-point directed-rounded interval arithmetic. The positive cubic root is enclosed by its exact integer polynomial. Binary64 is used only to propose a center, an approximate inverse, and candidate box widths; it decides no successful check.
