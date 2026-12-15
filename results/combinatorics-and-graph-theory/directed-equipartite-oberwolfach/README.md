# The Directed Equipartite Oberwolfach Problem with Uniform Cycle Lengths

**Area:** Graph theory and combinatorial design  
**Problem:** [Francetić and Šajna (2023), Conjecture 10.1](https://doi.org/10.1002/jcd.21913).  
**Answer:** For $m\ge1$ and $n,t\ge2$, the complete symmetric digraph with $n$ parts of size $m$ admits a directed $t$-cycle factorization exactly when $t\mid mn$, $t$ is even if $n=2$, and $(m,n,t)$ is not one of $(1,6,3),(1,4,4),(1,6,6)$.  
**Status:** Proof via reduction. The new argument covers odd prime lengths $t\ge5$ and parts of size $t$; the rest follows from the Francetić–Šajna reduction and the prior Wang–Li–Tian triangle theorem.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verification](verify.py)

The finite checker verifies the tables; the proofs of the lifts and the frame filling apply uniformly and require no search in the general parameters.
