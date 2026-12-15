# Deleting a Path and an Edge Can Destroy Every Three-Vertex Path Factor

**Area:** Graph theory  
**Problem:** [Kelmans (2009), Problem 3.3](https://arxiv.org/pdf/0910.2766v1#page=10). In a cubic 3-connected graph of girth at least five and order divisible by six, does a three-vertex path factor always survive deleting the vertices of a prescribed three-vertex path and a prescribed additional edge? The problem also asks whether cyclic edge-connectivity at least five suffices.  
**Answer:** No in both cases. The same 18-vertex counterexample is cubic, 3-connected and cyclically 5-edge-connected. Its deleted edge is disjoint from the deleted path. Order 18 is smallest even without the cyclic-connectivity hypothesis.  
**Status:** Counterexample to Problem 3.3, including the stronger cyclic-connectivity hypothesis. The general existence question for a path factor without deletions is not settled here.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verification](verify.py) · [Minimality check](verify_minimality.py)

Run `python3 verify.py` with Python 3.10 or newer. The checker verifies the graph's connectivity and exhaustively counts the factors after deletion. The note also gives a four-case proof that the graph after deletion has no factor.
Run `python3 verify_minimality.py` to exhaust order 12 up to the fixed labeling of a radius-two tree (136 labeled completions and 78,336 choices of path and edge). Graphs at order six cannot have girth at least five.
