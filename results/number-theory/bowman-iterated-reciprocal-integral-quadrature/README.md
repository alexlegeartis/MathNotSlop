# Error-controlled quadrature for iterated reciprocal integrals (1995)

**Status:** Proof. Answers [Bowman's Problem 95:15](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1995.pdf#page=10) by an error-controlled dynamic quadrature algorithm and a certified numerical evaluation of the requested example. No claim of optimality or arbitrary-input bit complexity.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib).

[Numerical reproduction](verify.py) uses Python 3 and NumPy, with the binary-search implementation rather than the theorem's linear merge. Run `python3 verify.py`. Recorded illustrative timings: M=4096 about 10.5 seconds, M=1024 about 2 seconds and value 185313.430489...; not a cross-platform guarantee. Change the existing README label 'Proof' to 'Proof' separately if needed.
