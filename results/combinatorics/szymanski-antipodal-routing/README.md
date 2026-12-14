# Routing Six Exceptions to the Antipodal Permutation of a Hypercube

**Area:** Graph theory and combinatorial optimization  
**Problem:** [Szymanski’s conjecture (1989)](https://dwest.web.illinois.edu/regs/szymanski.html). Can every permutation of a bidirected hypercube be routed simultaneously without using any directed edge twice?  
**Result:** Yes when at most **six** vertices have a destination other than their bitwise complement. More generally, for $k\ge3$ exceptional starts it is enough to check dimensions $d\le k-1$.  
**Status:** Partial result on the full conjecture. Proof by dimension reduction and an exact finite check.  
**Scope:** All dimensions, no shortest-path requirement and no bound on how many of the other paths are rerouted.  
**History:** [Baudon, Fertin and Havel (2001)](https://dept-info.labri.fr/~baudon/Articles/PermutationsHn-versionDAM.pdf) verified dimension four. [Davis and OpenAI Codex (December 2026)](https://itsdavis.com/solved-conjectures/results/szymanski-almost-all/four-start/) treated four exceptions in every dimension and reduced the general bounded-support question to $2^{k-1}-1$ dimensions. This note gives a linear bound and treats five and six exceptions.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Finite checks](verify.py)

## Reproduce the finite checks

Run `python3 -I -B verify.py` with Python 3.10 or later and assertions enabled. No external packages, network access or solver are required. The program checks the two- and three-coordinate tables, enumerates the 472 size-six support orbits in the five-dimensional cube, tests every derangement on each representative and replays all 32 directed walks in each of the resulting 125,080 cases. Expected output:

```text
Gadgets OK: 16 ordered pairs, 8 complementary triples; 56 triples factor.
5-cube: supports, derangements, no helper, one helper: 472 265 124987 93
```
