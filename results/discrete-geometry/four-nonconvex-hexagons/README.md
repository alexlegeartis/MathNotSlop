# The Minimum Number of Nonconvex Faces of a Hexagonal Torus

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 5.7, p. 33 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=13). Must every acoptic hexangulation of the torus have at least six nonconvex faces?  
**Answer:** No. The minimum is **four**. A triangular tunnel through a convex polytope gives an example with nine faces. The lower bound holds for any number of faces, even if two faces can meet along several separate edges.  
**Status:** Computer-assisted proof of the sharp bound, with an exact rational example and independently checkable sign certificates.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Lower-bound checker](verify.py) · [Certificates](proofs.jsonl.gz) · [Example checker](example.py)

## Verification

Run the following with Python 3.10 or later, without optimization. Both checks use only the standard library.

```sh
python3 verify.py
python3 example.py
```

The lower-bound checker reconstructs the possible neighborhoods of at most three nonconvex faces on triangular lattice quotients. It checks 159 types of short periods and generates 146 two-center and 985 three-center patches. Of 2,188 sign patterns, 2,182 have explicit contradictions and six have the same geometry, excluded in Section 4 of the proof. The six are **not** asserted to be realizable.

Each line of the compressed certificate file is a JSON pair: a zero-based index in the clause-generation stages for that case and a list of additional clauses. The checker derives each additional clause by reverse unit propagation, then checks a final contradiction. No solver is needed to verify the proof. With the optional `python-sat` package, `python3 -c "import verify; verify.generate('new.jsonl.gz')"` can generate a fresh set of certificates. The resulting traces may differ by solver version.

The example checker computes all vertices by rational arithmetic, verifies the two tunnel sections, and reconstructs the nine face cycles. Exactly faces 0, 1, 3 and 4 are nonconvex.
