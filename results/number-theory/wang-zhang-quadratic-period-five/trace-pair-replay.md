# Replay: Krumm’s affine trace-pair curve

The [companion paper](trace-pair.pdf) classifies all affine rational points of Krumm’s 2015 curve. It makes no claim about the points at infinity.

Run these commands in this folder:

    python3 verify-trace-pair-exceptional.py
    python3 verify-local.py
    python3 verify-D-nonhalf.py
    node verify-trace-pair-cantor.js
    for p in 23 367 811; do node verify-trace-pair-hermite.js "$p"; done
    pdflatex trace-pair.tex
    pdflatex trace-pair.tex

The exceptional-fibre and independent Gröbner checks use SymPy; the local-coefficient checker uses the standard library. Both Node checks are self-contained. They use different formulas for divisor addition (Cantor composition and Hermite interpolation) and return the same counts and incompatible residue sets modulo 41. The finite check does not impose a height cutoff or require that the trace pair lift to periodic points. For the rank of the underlying Jacobian it uses the cited theorem of Flynn, Poonen and Schaefer.
