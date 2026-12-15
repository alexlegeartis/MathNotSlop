# A Finite Clique-Critical Graph for Vertex Connectivity

**Area:** Graph theory  
**Problem:** [Mader (1988), Section 3](https://doi.org/10.1016/0012-365X(88)90216-6) asked whether a finite graph can have every complete subgraph contained in a minimum vertex cut. [Kriesell, Conjecture 5.4](https://arxiv.org/pdf/1101.2357#page=13) records the conjecture that no such noncomplete graph exists.  
**Answer:** Such graphs exist. For every $k\ge29\,400$ there is a noncomplete graph of connectivity $k$ on $k+70$ vertices with $\kappa(G-S)=k-|S|$ for every clique $S$.  
**Status:** Counterexample. We do not determine the smallest possible connectivity.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verifier](verify.py)

## Independent check

Run `python3 verify.py` with Python 3.10 or newer. No third-party packages are required. The proof does not depend on this calculation.

The program builds the central biclique and the induced subgraph consisting of one central vertex and its six private blocks. These two graphs suffice for checking the maximum biclique order in the complement:

* A singleton side gives order at most 70 by the degree check.
* A biclique containing a central edge $vw$ and a private vertex has a singleton side. Indeed, the private vertex is adjacent to one endpoint, say $v$. Its only common neighbor with $w$ is $v$, by privacy of the groups and bipartiteness of the central graph.
* A biclique without a central edge lies in one private group with its center. A biclique is connected, and deleting the central edges separates these groups.

For each graph the program enumerates all intersections of open neighborhoods. Any biclique can be enlarged on one side to such an intersection, then enlarged on the other side to the common neighborhood of the first. Thus the maximum reported is exhaustive, allowing arbitrary edges within sides. The program also searches directly for an independent choice from each of the six blocks after selecting their center. All centers have isomorphic private groups.

Expected output:

```text
order: 29470 maximum degree: 69
maximum biclique orders (central, one private group): (70, 70)
independent transversals after choosing the center: 0
```
