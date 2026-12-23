# Original question

The paragraph *A Polyhedral Perspective* in Kantarcı Oğuz and Ravichandran’s 2021 preprint (Kantarcı Oğuz and Ravichandran 2023, sec. 9, pp. 19–20) asks for an explanation of the observed volume symmetry of sections by $\sum x_i=t$. It describes the order polytope of a circular fence and also gives the explicit smaller polytope $$H_\alpha=\left\{x\in\prod_{i=1}^s[0,\alpha_i+1]:
 x_i-x_{i+1}\le\alpha_i\text{ for all cyclic } i\right\},
 \qquad \alpha_i\in\mathbb Z_{>0}.$$ The intended reflection about half the total coordinate range is $t\mapsto n-t$, where $n=\sum_i(\alpha_i+1)$ for this second polytope. The displays in the preprint instead print $n/2-t$; this is not reflection about $n/2$, and gives a false equality between a central slice and the zero slice when the dimension is at least two.

# The order polytope

For any nonempty finite poset $P$ on $n$ elements, the convex hull of its ideal indicators is $\mathcal O(P)=\{x\in[0,1]^n:x_i\ge x_j\text{ whenever }i\le_P j\}$. One can see the converse inclusion from the layer representation of $x$ by the indicators of $\{i:x_i\ge u\}$, $0\le u\le1$. By Stanley’s canonical triangulation (Stanley 1986, sec. 5), $\mathcal O(P)$ is the union of the $e(P)$ order simplices corresponding to linear extensions. Coordinate permutations identify all $n!$ order simplices of the cube while preserving the sum of coordinates. The tie walls have zero relative volume in a diagonal section for $n\ge2$. Thus the volume of each slice of $\mathcal O(P)$ is exactly $e(P)/n!$ times that of the corresponding cube slice. The latter is symmetric about $n/2$ by $x\mapsto1-x$; $n=1$ is immediate.

# Cyclic boxes



**Theorem 1**. *Let $s\ge2$, $b>0$, $L_i\ge2b$, and $N=\sum_i L_i$. The polytope $$H^+=\left\{x\in\prod_i[0,L_i]:x_i-x_{i+1}\le L_i-b\text{ for all cyclic }i\right\}$$ has equal $(s-1)$-dimensional slice volumes at coordinate sums $t$ and $N-t$. If instead $b,L_i$ are positive integers with $L_i\ge2b-1$, the enumerator $F(q)=\sum_{x\in H^+\cap\mathbb Z^s}q^{\sum x_i}$ satisfies $F(q)=q^NF(1/q)$.*



This covers $H_\alpha$ by taking $L_i=\alpha_i+1,\ b=1$, and covers every integral dilation on scaling these parameters.

To prove the theorem, let $H^-$ reverse the constraints to $x_{i+1}-x_i\le L_{i+1}-b$. The reflection $x\mapsto L-x$ takes $H^+$ onto $H^-$ and sends the sum to $N$ minus the sum. We first prove that the two boxes themselves have the same transform in the sum.

Take $\lambda\ne0$ real, set $q=e^\lambda$ and $a_i=q^{L_i}$, and integrate $e^{\lambda\sum x_i}$. An unrestricted coordinate contributes $(a_i-1)/\lambda$. A violation of the forward constraint at edge $i,i+1$ takes the form $$x_i=L_i-b+u,\quad x_{i+1}=v,\qquad 0\le v<u\le b .$$ Endpoint equalities do not affect the integral. The contribution for those two coordinates is $a_i q^{-b}D_b$, with $D_b=\int_{0\le v<u\le b}e^{\lambda(u+v)}\,du\,dv$. Two adjacent edges cannot both violate: the common coordinate would have to be both below $b$ and above its own $L_j-b\ge b$. For $H^-$ the same statements hold with $a_{i+1}$ in place of $a_i$. Thus inclusion–exclusion, after extraction of $\lambda^{-s}$, gives cyclic matching sums: each uncovered vertex contributes $a_i-1$, and each selected edge contributes $z a_i$ forward or $z a_{i+1}$ backward, where $z=-\lambda^2 q^{-b}D_b$. For $s=2$ the two oriented edges are parallel and cannot be selected together.

For arbitrary parameters $a_i,z$ these sums are equal. Their transfer matrices are $$A_i=\begin{pmatrix}a_i-1&za_i\\1&0\end{pmatrix},\qquad
 B_i=\begin{pmatrix}a_i-1&z\\a_i&0\end{pmatrix}.$$ Rows and columns indicate selection of the incoming and outgoing edges; taking the product’s trace closes the cycle. With $\mathcal S=\begin{pmatrix}1&-z\\-1&1\end{pmatrix}$ one has $A_i\mathcal S=\mathcal S B_i$ for every $i$. Hence the traces are equal for $z\ne1$ by simultaneous conjugacy, and for all $z$ by polynomial identity.

The tilted integrals on $H^\pm$ therefore agree. Their sum pushforward measures have compact support, so equality of Laplace transforms gives equality of the measures. Coarea gives equality of the section volumes almost everywhere, and continuity on $(0,N)$ follows from Brunn concavity, since the polytope is full-dimensional with projection interval $[0,N]$. The endpoint sections are singletons. Reflection now gives the claimed equality for every $t$.

For integer coordinates, use $a_i=q^{L_i+1}$ and replace the unrestricted factor by $(a_i-1)/(q-1)$. A failed edge is exactly the same substitution with $1\le u\le b,\ 0\le v<u$, giving the weight $$a_i q^{-b-1}\sum_{1\le u\le b,\ 0\le v<u}q^{u+v}.$$ The adjacent-edge obstruction still holds: the shared coordinate would be at least $L_j-b+1\ge b$ and at most $b-1$. After extracting $(q-1)^{-s}$, use the same trace identity with $z=-(q-1)^2 q^{-b-1}\sum_{u,v}q^{u+v}$. Thus the two enumerators agree, and reflection proves the palindromic identity.

# Related work and scope

The order-polytope explanation is an application of Stanley’s triangulation, not a new order-polytope theorem. The transfer argument gives the separate cyclic-box symmetry and the stronger discrete statement. Rank unimodality and symmetric chain decompositions are not claimed here.

# AI Usage

OpenAI Dot identified the classical slice argument and developed the cyclic matching transfer identity and its lattice-point extension. Small enumerations were diagnostic only.

# AI Reviewers

A separate OpenAI reviewer checked the source scope, cyclic inclusion–exclusion, transfer conjugacy, integer threshold and reflection.





Kantarcı Oğuz, Ezgi, and Mohan Ravichandran. 2023. “Rank Polynomials of Fence Posets Are Unimodal.” *Discrete Mathematics* 346 (2): 113218. <https://doi.org/10.1016/j.disc.2022.113218>.





Stanley, Richard P. 1986. “Two Poset Polytopes.” *Discrete & Computational Geometry* 1: 9–23. <https://doi.org/10.1007/BF02187680>.




