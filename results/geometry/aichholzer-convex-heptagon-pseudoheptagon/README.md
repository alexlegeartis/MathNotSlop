# A convex heptagon or a seven-vertex pseudo-triangle (2009)

Posted by Alexey Kravatskiy · 16 December 2026 · Part of [SLOP](https://mathnotslop.github.io/)

Every set of **21** planar points in general position contains a convex heptagon or a seven-vertex pseudo-triangle. Neither polygon must be empty. Together with the lower bound reported in [Aichholzer’s Problem 3.6 (2009)](https://publications.ist.tugraz.at/files/publications/geometry/a-ecgrr-09.pdf#page=5), this gives threshold 21 for both the exact-seven and at-least-seven versions. The reported lower bound is not recomputed here.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [DIMACS generator](verify.py)
- [Certificate for 3,4,4,4](case1.rup.drat.xz) · [Certificate for 4,3,4,4](case2.rup.drat.xz) · [Independent checker output](verification.txt)

```sh
python3 verify.py cnf 3,4,4,4 all > case1.cnf
python3 verify.py cnf 4,3,4,4 all > case2.cnf
for case in case1 case2; do
    xz -dc "$case.rup.drat.xz" > "$case.rup.drat"
    drat-trim "$case.cnf" "$case.rup.drat" -I -U -f
done
```

Both formulas are checked independently in forward RUP-only mode. The six local clauses used here have a separate exhaustive replay in [the preceding result](../bhattacharya-das-convex-hexagon-pseudoheptagon/verify.py). Assisted by OpenAI Dot (GPT-6.3 Astra, Max). No Lean formalization is claimed.
