# Replay

Run these commands from this directory:

    python3 verify-local.py
    python3 verify-symbolic.py
    node verify-sieve.js
    node verify-sieve-hermite.js
    pdflatex note.tex
    pdflatex note.tex

The coefficient checker uses only Python's standard library; the symbolic checker uses SymPy. The two Node checkers use no packages. They use separate implementations of divisor addition (Cantor composition and Hermite interpolation) and certify the same exhaustive obstruction over the field of order 367 squared. The finite search is over a necessary reduction class in the Jacobian, not parameters below a height cutoff. The analytic reduction and the unconditional Jacobian rank theorem are in [the article](note.pdf).
