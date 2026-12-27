
# Supplementary reproducibility details

## body.tex

\begin{verbatim}
set -o pipefail
python3 generate_nonagon_tables.py | node verify_nonagon.js
\end{verbatim}


Replay from the two source files (Python with SymPy, and Node.js):

python3 generate_nonagon_tables.py | node verify_nonagon.js

## solution.md

```sh
set -o pipefail
python3 generate_nonagon_tables.py | node verify_nonagon.js
```



Replay from the two source files (Python with SymPy, and Node.js):

python3 generate_nonagon_tables.py | node verify_nonagon.js
