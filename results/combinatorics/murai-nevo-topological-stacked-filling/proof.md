# Original question

> With the same notation as in Theorem 1.3, is it true that if $\Delta$ is a triangulation of a sphere then $\Delta(d-r)$ is a triangulation of a ball? *[Murai and Nevo, Question 6.6, p. 12](https://arxiv.org/pdf/1203.1720v1#page=12) (Murai and Nevo 2013)*

This is (Murai and Nevo 2013, Question 6.6). The theorem assumes a homology $(d-1)$-sphere $\Delta$ with the weak Lefschetz property in characteristic zero and $h_{r-1}=h_r$, where $1\le r\le d/2$. Here $L(j)$ consists of the vertex subsets all of whose subsets of size at most $j+1$ belong to $L$.

#### Answer.

No. With $d=8$ and $r=4$, our $\Delta$ triangulates a topological $7$-sphere, but $\Delta(4)$ is not a topological $8$-ball. The separate PL-to-PL question is not addressed.

# Topology

Delete one tetrahedral facet from a PL triangulation $H$ of the Poincaré integral homology $3$-sphere, retaining all proper faces, to obtain $A$. Its boundary is a tetrahedral $2$-sphere. The Mayer–Vietoris boundary map sends the fundamental class of $H$ to the boundary generator of the removed tetrahedron, so $A$ is a homology ball. Van Kampen gives $\pi_1(|A|)=\pi_1(|H|)\ne1$, and the boundary collar gives the same fundamental group for the interior. For a $4$-simplex $\sigma$ on new vertices, put $$B=A*\sigma,\qquad
\Delta=(A*\partial\sigma)\cup(\partial A*\sigma).$$ The join link formula makes $B$ a homology $8$-ball with homological boundary $\Delta$: $B$ is contractible, and a link has the homology of a ball if either factor face lies in its boundary, otherwise it has the homology of a sphere. Thus $|\Delta|$ consists precisely of points of $|B|$ with vanishing local top homology.

Subdivide $\sigma$ at its barycenter $v$ fixing $\partial\sigma$. This turns $\Delta$ into $(A\cup(\partial A*v))*\partial\sigma$. The first factor subdivides $H$ and $|\partial\sigma|\cong S^3$, so the double suspension theorem (Cannon 1979) gives $|\Delta|\cong\Sigma^4|H|\cong S^7$.

At $q\in\operatorname{relint}\sigma$, the join coordinates give a neighborhood basis formed by products of a small open $4$-ball about $q$ and a truncated cone on $|A|$. Removing $|\Delta|$ leaves a product of the open $4$-ball, an open radial interval, and $|A|\setminus|\partial A|$. Inclusions between nested neighborhoods from this basis therefore induce isomorphisms on the nontrivial fundamental groups of their interiors. If $|B|$ were a topological ball, local top homology would put $q$ on its boundary. There would be a standard half-ball neighborhood lying between two of these basis neighborhoods. Removing the boundary, the inclusion would factor through the simply connected interior of that half-ball, a contradiction.

# Canonical filling and $h$-vector

Each face of $B$ not in $\Delta$ contains all five new vertices and at least one old vertex. Conversely a vertex set not in $B$ restricts to a nonface on the old vertices, which contains a nonface of size at most five because $\dim A=3$. Hence $\Delta(4)=B$. For $h$-polynomials in their own dimensions, the join rule and inclusion–exclusion give $$h_\Delta(t)=(1+t+t^2+t^3+t^4)h_A(t)+t^5h_{\partial A}(t).$$ Indeed the two pieces have dimension seven and their intersection dimension six, and $1-(1-t)h_{\partial\sigma}(t)=t^5$. Since $h_4(A)=0$ by acyclicity, $h_3(\Delta)=h_4(\Delta)=h_A(1)$.

# Weak Lefschetz property

Work over $\mathbb Q$. Let $R=\mathbb Q[A]$ and $J=\ker(R\to\mathbb Q[\partial A])$. The face ring of $\Delta$ is $R[x_0,\dots,x_4]/((x_0\cdots x_4)J)$. Quotienting by $x_i-x_0$ for $1\le i\le4$ gives $R[x]/(x^5J)$. Choose four further forms $\Theta$ on the old variables and $x$, taking coefficient columns $(1,u,u^2,u^3)$ with distinct rational labels $u$, and lift with $x=x_0$. On a facet consisting of an $A$-facet and four new vertices, the differences eliminate the four new coordinates, then $\Theta$ eliminates the four old coordinates. On a facet consisting of a boundary triangle and all five new vertices, the differences identify the new coordinates, and $\Theta$ eliminates the four remaining coordinates. The Vandermonde determinants are nonzero. The eight forms thus form a linear system of parameters by the facet criterion. In the Cohen–Macaulay ring $R[x]$ the sequence $(\Theta,x)$ also forms a system of parameters, since after setting $x=0$ the forms have an invertible restriction at each facet of $A$; accordingly $x$ is regular on $R[x]/(\Theta)$.

The Artinian reduction $L=R[x]/(\Theta,x^5J)$ agrees with $R[x]/(\Theta)$ in degrees at most four, so $x$ induces injections $L_i\to L_{i+1}$ for $i\le3$. The face ring of a homology sphere is Gorenstein, so $L$ has a perfect graded pairing of socle degree eight. The dual maps are surjective for $i\ge4$. Hence $x$ is a weak Lefschetz element.

# Related Work

The simplex-join template appears in (Murai and Nevo 2013, Example 6.2) for nonshellability, and (Bagchi and Datta 2014) use double suspension of a Poincaré sphere in a different stackedness construction. Here puncturing the homology sphere produces the local interior fundamental group obstruction, and the face-ring calculation supplies the characteristic-zero Lefschetz condition.

# AI Usage

An OpenAI research agent constructed the punctured-homology-sphere simplex join and proved the collar obstruction and the Lefschetz certificate.

# AI Reviewers

An independent OpenAI reviewer checked the original question, local topology, skeleton equality, $h$-polynomial calculation, and the parameter and duality arguments.





Bagchi, Bhaskar, and Basudeb Datta. 2014. “On Stellated Spheres and a Tightness Criterion for Combinatorial Manifolds.” *European Journal of Combinatorics* 36: 294–313.





Cannon, J. W. 1979. “Shrinking Cell-Like Decompositions of Manifolds. Codimension Three.” *Annals of Mathematics* 110 (1): 83–112.





Murai, Satoshi, and Eran Nevo. 2013. “On the Generalized Lower Bound Conjecture for Polytopes and Spheres.” *Acta Mathematica* 210: 185–202. <https://doi.org/10.1007/s11511-013-0093-y>.




