# A convex heptagon or a seven-vertex pseudo-triangle (2009)

Posted by Alexey Kravatskiy · 16 December 2026 · Part of [SLOP](https://mathnotslop.github.io/)

Every set of **21** planar points in general position contains a convex heptagon or a seven-vertex pseudo-triangle. Neither polygon must be empty. An explicit twenty-point configuration avoids both polygons, including pseudo-triangles with more than seven vertices. The exact threshold is 21 for both formulations of [Aichholzer’s 2009 problem](https://publications.ist.tugraz.at/files/publications/geometry/a-ecgrr-09.pdf#page=5).

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Text proof](solution.md) · [Witness and DIMACS generator](verify.py)
- [Certificate for 3,4,4,4](case1.rup.drat.xz) · [Certificate for 4,3,4,4](case2.rup.drat.xz) · [Independent checker output](verification.txt)

```sh
python3 verify.py witness
python3 verify.py atlas
python3 verify.py cnf 3,4,4,4 all > case1.cnf
python3 verify.py cnf 4,3,4,4 all > case2.cnf
for case in case1 case2; do
    xz -dc "$case.rup.drat.xz" > "$case.rup.drat"
    drat-trim "$case.cnf" "$case.rup.drat" -I -U -f
done
```

Both formulas are checked independently in forward RUP-only mode. Formula SHA-256 digests: for `case1.cnf`, `9ef09eb7e968ac5104a246f42fd2351d74a51d03447ace41f81d65d81442e2b3`; for `case2.cnf`, `ac5fc5de66c3680950b8a65531df48f924574794d6848a259831eb7d0036168a`. The witness replay checks all 77,520 seven-subsets for convexity and all 15,840 relevant cycles for a pseudo-triangle; no triangle contains more than four other points, excluding all larger pseudo-triangles. Assisted by OpenAI Dot (GPT-6.3 Astra, Max). No Lean formalization is claimed.

Optional separate SAT searches (in addition to the independent RUP trace checks above): `python3 verify.py solve 3,4,4,4 all` and `python3 verify.py solve 4,3,4,4 all`. The two traces were produced by PicoSAT.
