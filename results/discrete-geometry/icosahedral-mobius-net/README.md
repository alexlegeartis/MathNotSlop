# Sharp Side Counts in the Icosahedral Möbius Net

**Area:** Discrete geometry  
**Problem:** [Grünbaum’s Conjecture 6 (2008, PDF p. 12)](https://faculty.washington.edu/moishe/branko/BG273%20Large%20faces.pdf#page=12) asks whether the maxima for star-shaped and simple faces constructed from the icosahedral Möbius net are 19 and 27, respectively.  
**Answer:** The exact maxima are **21** and **27**. Both examples are given as cycles of elementary arcs.  
**Status:** The simple-face claim is proved by incidence counting. The star-shaped claim is refuted by an explicit 21-gon and the sharp upper bound follows by an exhaustive exact computation. We use the strict definition on p. 2 of the manuscript. The theorem is about the Möbius-net construction, not arbitrary isohedra with icosahedral symmetry.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact checker](verify.py)

Run `python3 verify.py` using Python 3.9 or later. The script has no dependencies. It checks the two cycles, enumerates the 480 pole cells and computes the maximum number of turns in each of the 180 relevant cells.
