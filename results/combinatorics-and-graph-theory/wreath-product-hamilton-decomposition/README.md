# Hamiltonian Decompositions of Wreath Products of Digraphs

**Area:** Graph theory  
**Problem:** [Alspach, Bermond and Sotteau (1987/1990)](https://www-sop.inria.fr/members/Jean-Claude.Bermond/PUBLIS/ABS90.pdf) asked whether the wreath product of two directed graphs that admit Hamilton decompositions also admits one.  
**Answer:** Yes when the second factor has at least four vertices. This closes both previously unresolved cases in that range: the odd number of cycles in an even second factor, and a directed $2$-cycle times a directed cycle of even length at least six. Known counterexamples with second-factor order two or three are unaffected.  
**Status:** Proof for all second-factor orders at least four. The theorem assumes both decompositions are nonempty.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verification](verify.py)

The proof is constructive. The checker verifies the two Latin-square constructions, their permutation products, and sample lifted Hamilton decompositions using Python's standard library.

