# Empty hexagon or six-vertex pseudo-triangle (2010)

Posted by Alexey Kravatskiy · 16 December 2026 · Part of [SLOP](https://mathnotslop.github.io/)

Bhattacharya and Das conjectured in [Remark 1 of their 2010 preprint](https://arxiv.org/pdf/1011.0517v1#page=13) that any twelve planar points in general position contain an empty convex hexagon or an empty pseudo-triangle with six vertices. The exact threshold is **14**. An explicit set of thirteen integer points avoids both; a geometric reduction and two finite orientation certificates show that fourteen suffice.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex)
- [Coordinates and DIMACS generator](verify.py)
- [Certificate for six hull vertices](h6.rup.drat.xz) · [Certificate for seven hull vertices](h7.rup.drat.xz) · [Verification log and digests](verification.txt)

To replay the witness and both certificates with Python 3, xz, and [DRAT-trim](https://github.com/marijnheule/drat-trim):

```sh
python3 verify.py witness
for h in 6 7; do
    python3 verify.py cnf "$h" > "h$h.cnf"
    xz -dc "h$h.rup.drat.xz" > "h$h.rup.drat"
    drat-trim "h$h.cnf" "h$h.rup.drat" -I -U -f
done
```

The solver produced the traces with PicoSAT 965. The published traces are checked in forward reverse-unit-propagation-only mode, independently of the solver. The optional `python3 verify.py solve 6` and `solve 7` commands rerun the SAT searches via libz3.

Assisted by OpenAI Dot with GPT-6.3 Astra (Max). No Lean formalization is claimed.
