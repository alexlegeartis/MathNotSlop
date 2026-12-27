
# Supplementary reproducibility details

## body.tex

\begin{verbatim}
{ printf '['; python3 generate_octagon_tables.py 0;
  printf ','; python3 generate_octagon_tables.py 1;
  printf ']'; } | node verify_octagon.js
\end{verbatim}


With Python, SymPy and Node.js installed, run:

{ printf '['; python3 generate_octagon_tables.py 0;

  printf ','; python3 generate_octagon_tables.py 1;

  printf ']'; } | node verify_octagon.js

The JavaScript checker uses 100-bit fixed-point directed-rounded

## solution.md

    { printf '['; python3 generate_octagon_tables.py 0;
      printf ','; python3 generate_octagon_tables.py 1;
      printf ']'; } | node verify_octagon.js


With Python, SymPy and Node.js installed, run:

    { printf '['; python3 generate_octagon_tables.py 0;

      printf ','; python3 generate_octagon_tables.py 1;

      printf ']'; } | node verify_octagon.js

The JavaScript checker uses 100-bit fixed-point directed-rounded interval arithmetic and exact quartic root bisection. Numerical Newton values and inverse Jacobians only propose candidates. On each proposed parameter interval \(T\), box \(U\), center \(h_*\), midpoint \(s\) and dyadic preconditioner \(C\), it verifies
