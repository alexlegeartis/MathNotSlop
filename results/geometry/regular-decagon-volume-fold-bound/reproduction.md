
# Supplementary reproducibility details

## body.tex

\begin{verbatim}
{ printf '['; python3 generate_decagon_tables.py 0;
  printf ','; python3 generate_decagon_tables.py 1;
  printf ']'; } | node verify_decagon.js
\end{verbatim}


Standalone replay (Python with SymPy, then Node):

{ printf '['; python3 generate_decagon_tables.py 0;

  printf ','; python3 generate_decagon_tables.py 1;

  printf ']'; } | node verify_decagon.js

## solution.md

```sh
{ printf '['; python3 generate_decagon_tables.py 0;
  printf ','; python3 generate_decagon_tables.py 1;
  printf ']'; } | node verify_decagon.js
```


Standalone replay (Python with SymPy, then Node):

{ printf '['; python3 generate_decagon_tables.py 0;

  printf ','; python3 generate_decagon_tables.py 1;

  printf ']'; } | node verify_decagon.js
