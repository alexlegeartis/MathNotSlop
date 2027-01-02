# Note 1800: Triangle areas uniformly separated from the integers (1993)

An infinite sequence of distinct plane points can have all triangle areas farther than $\varepsilon$ from the nearest integer for every $0<\varepsilon<1/2$. The finite-field construction gives superlogarithmic lower bounds on $t(\varepsilon,N)$ in a disk of radius $N$, and the established Heilbronn result yields upper bounds. The full infinite existence clause of Erdős–Sárközy Problem 1 is answered; the finite estimates do not determine sharp growth.

[Proof and discussion](proof.md) · [PDF](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6962174561235e03d8ff310e9aac355c7b331ee7/results/geometry/erdos-sarkozy-triangle-areas-away-integers/lean) · [Original question](https://matwbn.icm.edu.pl/ksiazki/cm/cm65/cm6525.pdf#page=3)

Infinite and all finite lower witnesses have Lean grade A, without additional theorem parameters. Whole-note grade B uses the established unit-square Heilbronn theorem of Cohen, Pohoata and Zakharov (arXiv:2409.07658v2, Theorem 1.8) only for the finite upper bound and attainment of the bounded maximum. All 19 accepted modules independently replayed; no new firstness claim. First version dated 26 December 2026; revised 2 January 2027.
