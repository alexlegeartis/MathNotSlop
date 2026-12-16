# A universal unitary representation of Hall’s group (2017)

[Article (PDF)](note.pdf) · [LaTeX source](note.tex)

## Statement

Doucha asked whether a universal locally finite group has a universal unitary representation in [Question 4.9 of v2](https://arxiv.org/pdf/1612.09448v2#page=33), later [Question 4.4 of v4](https://arxiv.org/pdf/1612.09448v4#page=21). We use the notion of universality for actions in his paper: the embedding of the acting group may depend on the representation.

**Theorem 1**. *Let $G$ be Hall’s countable universal locally finite group. There is a faithful unitary representation $\Pi:G\to U(X)$ on a separable complex Hilbert space with the following property. For every countable locally finite group $F$ and every unitary representation $\pi:F\to U(Y)$ on a separable complex Hilbert space there exist a group embedding $\theta:F\to G$ and a linear isometry $J:Y\to X$ such that $J\pi(g)=\Pi(\theta(g))J$ for all $g\in F$.*

This is not universality for a fixed marking. Indeed, $G$ contains a copy $D$ of the countable direct sum of groups of order two. Each character $\chi$ of $D$ occurs in the restriction of $\operatorname{Ind}_D^G\chi$ to $D$, on the vector supported on the identity coset. A single separable representation of $G$ cannot contain all of these representations with the identity identification of $G$, since its restriction to $D$ would have uncountably many orthogonal nonzero character spaces.

## Approximation over a common finite group

An embedding of two group representations will mean a group monomorphism and an equivariant linear isometry. Identify an action of a finite group $G_0$ on $H_0$ with its images in two actions $(G_i,H_i)$, $i=1,2$.

**Lemma 2**. *Suppose $G_i$ and $\dim H_i$ are finite. For every $\epsilon>0$ there are a finite group $F$ acting unitarily on a finite-dimensional Hilbert space $E$ and embeddings $(q_i,J_i):(G_i,H_i)\to(F,E)$ such that $$q_1|_{G_0}=q_2|_{G_0},
 \qquad \|J_1|_{H_0}-J_2|_{H_0}\|<\epsilon .$$ The action of $F$ may be taken faithful.*

*Proof.* Put $\Gamma=G_1*_{G_0}G_2$. First extend each $H_i$ to a sufficiently large multiple of the regular representation of $G_i$, so that the restrictions to $G_0$ are both $N$ copies of its regular representation. This is possible: for each $i$, take $N/[G_i:G_0]$ copies, with $N$ sufficiently large and divisible by both indices. Identify the restrictions by a $G_0$-equivariant unitary that extends the identification on $H_0$. Such a unitary exists because the orthogonal complements of $H_0$ in the two restricted modules have the same multiplicities. The resulting finite-dimensional space $H$ carries a representation $\rho$ of $\Gamma$ containing both of the original modules, with their images of $H_0$ equal.

Likewise, appropriate multiples of the two regular permutation actions have isomorphic free restrictions to $G_0$. Identifying these restrictions gives a homomorphism $q_0$ of $\Gamma$ into a finite symmetric group, injective on both factors. If both $H_i$ are zero, $q_0$ and the regular representation of its image already suffice. Otherwise $d=\dim H>0$. The kernel of $q_0$ is a finite-index free subgroup: it acts freely on the Bass–Serre tree of $\Gamma$, since its intersection with each conjugate of $G_i$ is trivial.

By [Lubotzky–Shalom, Theorem 2.2](https://doi.org/10.1090/conm/347/06272), the direct sum of the finite-image unitary representations of a free group is faithful on its full group $C^*$-algebra. This property passes to a finite-index overgroup, as recalled in [Lubotzky–Żuk, §9.2](https://math.huji.ac.il/~alexlub/BOOKS/On%20property/On%20property.pdf#page=139). For completeness, every representation of an overgroup is contained in the induction of its restriction, via the constant-vector summand in the coset permutation action. Finite-index induction preserves weak containment by the finite coset matrix formulas. It takes finite-image representations to finite-image representations, since the core in the overgroup of the kernel of the original representation has finite index. These observations give the stated permanence property. Thus the finite-image representations of $\Gamma$ have faithful direct sum on $C^*(\Gamma)$.

Fix an orthonormal basis $v_1,\dots,v_d$ of $H$. For every $\delta>0$ there are a finite-dimensional finite-image representation $\sigma$ and vectors $w_1,\dots,w_d$ for which $$\big|\langle \sigma(g)w_j,w_k\rangle-
       \langle \rho(g)v_j,v_k\rangle\big|<\delta
 \quad (g\in G_1\cup G_2,\ 1\le j,k\le d).$$ Here is one way to see the simultaneous assertion. The amplification to $M_d(C^*(\Gamma))$ of the faithful direct sum is faithful. Its vector states have weak-star closed convex hull equal to the state space: a separating self-adjoint element would contradict preservation of the top of its spectrum. Apply this to the vector state of the normalized tuple $(v_1,\dots,v_d)$ in the amplification of $\rho$. In a finite convex combination of approximating vector states, truncate all vectors to finitely many summands. Realize the combination by vectors in the direct sum of the selected finite-image representations, then undo the normalization. Evaluating on the matrix units tensored with the finitely many elements $g$ gives the claim.

Define $W:H\to H_\sigma$ by $Wv_j=w_j$. The estimates at $g=1$ give $W^*W\to I$ as $\delta\to0$; the other estimates give $$\max_{g\in G_i}\|\sigma(g)W-W\rho(g)\|\longrightarrow0 .$$ Indeed, expand the squared norm on a vector using the two identity Gram terms and the mixed $g$-term; convergence in the fixed basis is uniform on the unit sphere. Average over $G_i$ to form the exact intertwiner $$A_i=\frac{1}{|G_i|}\sum_{g\in G_i}
 \sigma(g)^{-1} W|_{H_i}\rho_i(g),$$ where $\rho_i$ is the given action on $H_i$. Then $A_i-W|_{H_i}\to0$ and $A_i^*A_i\to I$. For small $\delta$, the isometry $J_i=A_i(A_i^*A_i)^{-1/2}$ still intertwines the two actions, since $A_i^*A_i$ commutes with $\rho_i$. The two $J_i$ are arbitrarily close on $H_0$. Take $F$ to be the finite joint image of $(q_0,\sigma)$. Appending its regular representation makes the action faithful without changing either embedding. ◻

## Construction of the universal representation

*Proof of Theorem 1.* By Lemma 2, build an increasing sequence $(G_n,X_n)$ of finite groups with faithful finite-dimensional actions. We arrange the following extension property. Given finite-dimensional finite-group actions $A,B$, embeddings $A\to B$ and $A\to(G_n,X_n)$, and $\epsilon>0$, there is an embedding $B\to(G_m,X_m)$, $m\ge n$, whose composition from $A$ agrees with the inclusion of its recorded image in the group component and is within $\epsilon$ in operator norm on the space of $A$.

There are countably many isomorphism types of finite-dimensional representations of finite groups. For each pair of types and each group monomorphism take a countable dense set of the corresponding intertwining isometries, in operator norm. At each stage $n$, record the countably many extension requests using these dense lists for the maps from $A$, and tolerances $1/j$, $j\ge1$. Serve the requests in a dovetailing order. To serve a request, use Lemma 2 on the current stage and $B$, with the recorded map from $A$ into the current stage. Identify the current stage with its embedded copy. Approximation of the original maps on the dense lists gives the extension property for all maps, since composition by an isometry does not increase the errors and the group maps are unchanged.

The union $G'$ of the groups acts faithfully on $X$, the completion of the union of the spaces. The extension property for zero-dimensional modules gives the usual extension property of Hall’s group for finite group embeddings. This identifies $G'$ with $G$ by back-and-forth, using Hall's characterization. The space $X$ is separable.

Write $F=\bigcup F_n$ with $F_n$ finite and increasing. Starting from a countable dense sequence in $Y$, let $Y_n$ be the span of the $F_n$-orbits of its first $n$ vectors. Embed the first finite action into a stage, then embed $(F_{n+1},Y_{n+1})$ into a later stage so that its map on $F_n$ agrees exactly with the previous one and its map on $Y_n$ differs in operator norm by less than $2^{-n}$. The group maps have an injective union. The maps on the spaces converge on the dense union of the $Y_n$ by summability and extend to a linear isometry $J$. The equivariance identity holds on every $Y_n$ for $F_n$ by taking limits, and then on $Y$ by continuity. ◻

## Related Work

Doucha’s construction for arbitrary metric spaces uses isometries of the Urysohn space ([Doucha, Theorem 2.11](https://arxiv.org/abs/1612.09448v4)). Here the linear Hilbert-space condition is maintained by averaging over each finite group, after applying finite-image approximation. Generic unitary representations in [Doucha–Malicki–Valette, Theorem 1.4](https://arxiv.org/abs/1711.04584) concern conjugacy for a fixed Kazhdan group; our requirement is containment, allowing an embedding of each acting group into Hall’s group.

## AI Usage

OpenAI Dot using GPT-6.3 Astra (Max reasoning effort) helped develop the proof, check the references, and prepare the manuscript.
