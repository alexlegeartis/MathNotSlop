# The question and the example

The space $F_n(X)$ consists of the nonempty subsets of $X$ of cardinality at most $n$, with the Vietoris topology. In Question 78.20, Illanes and Nadler (Illanes and Nadler 1999, 402) ask:

> *If $F_n(X)$ is contractible for some $n\ge2$, then is $X$ contractible?*

Here $X$ is a continuum; the authors specifically ask about $n=2$. This question was restated by Charatonik and Illanes (Charatonik and Illanes 2006, Question 3.4) and again described as open by Illanes and Ramírez (Illanes and Ramírez 2025, 658). For unrestricted continua the answer is no, even when every $F_n(X)$, $n\ge2$, is contractible.

Remove an open simplicial ball from the Poincaré homology $3$-sphere, and call the resulting finite polyhedron $X$. Mayer–Vietoris, with the fundamental class mapping to the boundary sphere’s fundamental class, gives $\widetilde H_*(X;\mathbb Z)=0$. Van Kampen shows that $\pi_1X$ is still the nontrivial fundamental group of the homology sphere. Already $F_2X=\operatorname{SP}^2 X$ is contractible: Dold (Dold 1958, Theorem 7.2) gives its acyclicity and $\pi_1(\operatorname{SP}^2X)=H_1(X;\mathbb Z)=0$. This is precisely the symmetric-square example used in the [companion note on Kovalev’s question](https://mathnotslop.github.io/notes/kovalev-adjacent-lipschitz-clustering-retractions/), not a second construction.

# Why the same space works at every order



**Theorem 1**. *If $f:X\to Y$ is an integral homology equivalence of connected finite polyhedra, then $F_n(f)$ is an integral homology equivalence for all $n$, and a homotopy equivalence for $n\ge3$. Consequently, for such an $X$ the following are equivalent: $X$ is integrally acyclic; $F_2(X)$ is contractible; $F_n(X)$ is contractible for every $n\ge2$.*





*Proof.* Put $G=S_n$ and let $D(X)\subset X^n$ be the union of the diagonals $x_i=x_j$ for $i<j$. Triangulate the product using ordered simplicial sets: the coordinate diagonals are subsimplicial sets, and a simultaneous permutation of the coordinates acts simplicially. Thus the product and diagonal have finite $G$-CW models with $D(X)$ a $G$-subcomplex (subdivide to remove inversions). In particular $D(X)/G\hookrightarrow\operatorname{SP}^n X$ is a cofibration.

For $H\le G$ the fixed space $(X^n)^H$ is a product of copies of $X$, one for each orbit on coordinates. The induced map is a homology equivalence by Künneth. When $H$ is nontrivial, $D(X)^H=(X^n)^H$. For trivial $H$, every intersection of the elementary diagonals is again a product of copies of $X$. Successive Mayer–Vietoris sequences for this finite subcomplex cover give the homology equivalence $D(X)\to D(Y)$. All these fixed spaces are path connected, since every elementary diagonal contains the small diagonal.

Suspend both maps $X^n\to Y^n$ and $D(X)\to D(Y)$, with trivial action on the suspension coordinate. Taking $H$-fixed points commutes with unreduced suspension here, and suspension gives simply connected CW complexes. The homological Whitehead theorem now gives ordinary homotopy equivalences on every fixed space. Equivariant Whitehead gives $G$-homotopy equivalences of the suspended spaces. Passing to orbits commutes with suspension; desuspending in reduced homology gives integral homology equivalences on both $\operatorname{SP}^n$ and $D/G$.

The following pushout forgets multiplicities (Kallel and Sjerve 2009, sec. 2, diagram (2)): $$F_n(X)=\operatorname{SP}^n(X)\ \cup_{D(X)/G}\ F_{n-1}(X).$$ Since the first attaching map is a cofibration, this is a homotopy pushout. Starting at $F_1X=X$, its natural Mayer–Vietoris sequence proves the homology assertion by induction. For $n\ge3$ these finite subset spaces are simply connected (Kallel and Sjerve 2009, sec. 2); homological Whitehead gives the homotopy assertion. Applying this to $X\to *$ proves the contractibility implication for acyclic $X$ (at $n=2$ use the fundamental group formula above).

It remains to show that a contractible $F_2(X)$ detects acyclicity. If $A=H_k(X;\mathbb Z)\ne0$ for some $k>0$, universal coefficients lift the identity of $A$ to a nonzero class $u\in H^k(X;A)$. Represent $u$ by a based map $h:X\to K(A,k)$ in a topological abelian group model. The map $[x,y]\mapsto h(x)+h(y)$ on the symmetric square restricts to $h$ on the copy $x\mapsto[x,p]$, where $p$ is the basepoint. Thus $F_2(X)$ cannot be contractible. ◻



# Related work and scope

Dold’s symmetric-product theorem gives the order-two example directly. Higher finite subset spaces generally differ from symmetric powers. Kallel and Sjerve (Kallel and Sjerve 2009) explain that their homology can depend on the cohomology ring, not only on the underlying homology groups. Our hypothesis is an actual homology equivalence, not an abstract isomorphism between homology groups. We claim neither that a single order $n\ge3$ detects acyclicity, nor a characterization for arbitrary continua.

# AI Usage

OpenAI Dot identified the overlap with its earlier Kovalev example, developed the fixed-space and suspension argument for all orders, and drafted the note.

# AI Reviewers

An independent OpenAI Dot review checked the original question, the fixed-space gluing, the passage through equivariant Whitehead and the orbit pushout, and the cohomological detection argument. No proof-assistant verification is claimed.





Charatonik, Janusz J., and Alejandro Illanes. 2006. “N-Sequences and Contractibility in Hyperspaces.” *Houston Journal of Mathematics* 32: 745–56. <https://math.uh.edu/~hjm/Vol32-3.html>.





Dold, Albrecht. 1958. “Homology of Symmetric Products and Other Functors of Complexes.” *Annals of Mathematics* 68: 54–80. <https://doi.org/10.2307/1970043>.





Illanes, Alejandro, and Sam B. Nadler Jr. 1999. *Hyperspaces: Fundamentals and Recent Advances*. Marcel Dekker. <https://doi.org/10.1201/9780203751329>.





Illanes, Alejandro, and Diego Ramírez. 2025. “Contractibility of the Hyperspace of Meager Subcontinua, Two Examples.” *Applied General Topology* 26: 657–70. <https://doi.org/10.4995/agt.2025.22252>.





Kallel, Sadok, and Denis Sjerve. 2009. “Remarks on Finite Subset Spaces.” <https://arxiv.org/abs/0902.3773>.




