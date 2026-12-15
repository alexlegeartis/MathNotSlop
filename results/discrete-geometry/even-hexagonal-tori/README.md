# A Hexagonal Tube around a Space Polygon

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 5.3 (existence part) and Remark 5.4, p. 32 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=12). Can twice a prime number of L-shaped faces form an embedded torus without overlapping or disconnected face intersections?  
**Answer:** Yes for every prime at least five, and in fact for every even number of faces at least ten. A narrow tube around any general-position space polygon has two hexagons per bend, each with one reflex corner. Face planes are distinct and two faces meet in either one edge or the empty set.  
**Scope:** The positive assertion concerns the feasible values of the prime. Four and six faces cannot give six distinct neighbors per face. The separate exclusion assertion in Conjecture 5.3 already has counterexamples reported by the authors on p. 35.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Checker](verify.py)

Run `python3 verify.py 7` to generate a fourteen-face example and check its combinatorics. Pass `--faces` to print all rational vertices in cyclic order. Other polygon sizes from five upwards are supported. The geometric proof works uniformly, independently of this script.
