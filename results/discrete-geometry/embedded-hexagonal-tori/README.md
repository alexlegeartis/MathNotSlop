# Embedded Hexagonal Tori with Every Number of Faces from Seven Onwards

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, §5, Proposition 5.1 and Conjecture 5.3 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=7). Which face numbers occur for embedded hexagonal tori without overarching or coplanar faces?  
**Answer:** Exactly the integers $N\ge7$. Starting from three small tori, staggered cuts followed by rational tilts give every larger size. Each coordinate uses $O(\log N)$ bits.  
**Scope:** One embedded map for every size. This includes all primes from seven and all doubles of primes from five. The exclusions at eight and eleven had already been disproved in the authors’ own addendum on p. 35. The theorem does not concern realizability of every combinatorial type or require every face to be L-shaped.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Checker and generator](verify.py)

Run `python3 verify.py` for the finite checks of the three starting tori and the examples with 10, 11 and 12 faces. Run `python3 verify.py 17 --faces` to generate and check a particular torus and print its faces in cyclic order. Use Python's standard library, without optimization. The argument for arbitrary sizes is in the proof; it does not rely on testing a range of examples.
