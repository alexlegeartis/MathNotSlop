# Homological injectivity for suspensions and the fat-wedge converse (2015)

## Original questions

Iriye and Kishimoto's [May 2015 preprint, p.37](https://arxiv.org/pdf/1412.4866v3#page=37), Conjecture 11.4, asks whether, for finite CW complexes A, X, Y, a map $f:\Sigma X\to\Sigma Y$ inducing isomorphisms on fundamental group and integral homology detects null-homotopy of maps $g:A\to\Sigma X$. Problem 11.1 on the same page asks for the converse of Theorem 1.2, their universal fat-wedge decomposition criterion. The authors explicitly propose proving Conjecture 11.4 to resolve Problem 11.1. The [2017 preprint, pp.37–38](https://arxiv.org/pdf/1412.4866v4#page=37) retains them; their [2019 paper](https://doi.org/10.1215/21562261-2017-0038) is the journal publication. The March 2015 v2 had asserted an injectivity argument in [Theorem 5.5](https://arxiv.org/pdf/1412.4866v2#page=16); the later versions removed the assertion and posed the conjecture. The proof here uses finite equivariant quotients rather than finite projected wedge summands.

## Injectivity theorem

More generally, let $B\simeq(\bigvee_{i=1}^r S^1)\vee U$ and $C\simeq(\bigvee_{i=1}^s S^1)\vee V$, where U,V are finite simply connected based CW complexes. If $f:B\to C$ induces isomorphisms on $\pi_1$ and integral homology, and $g:A\to B$ has finite CW domain with $fg\simeq *$, then $g\simeq *$.

Every suspension of a nonempty finite CW complex decomposes up to homotopy into a wedge of the simply connected suspensions of its connected components and one circle for every component except the first. This follows by viewing unreduced suspension as the component suspensions glued at the two suspension points, collapsing a connecting arc in the first component and thereby identifying the two points in all others. Identifying two points of a connected CW complex has the homotopy effect of adding a circle. Reduced suspension has the same homotopy type upon collapsing the basepoint arc. The theorem therefore implies Conjecture 11.4.

### Lift to the universal cover

Replace B,C by the displayed wedges. Work componentwise on A. Homotope f to a based map taking the circle subcomplex into the circle subcomplex using representative edge words and the homotopy extension property. Identify the free deck groups via the induced isomorphism and call the group G. Their universal covers consist of Cayley trees with copies $U_a,V_a$ attached at each vertex $a\in G$. The lifted equivariant map maps tree to tree. Collapse these contractible subcomplexes (homotopy equivalences) to obtain the equivariant based map

$$\bar F:U_G=\bigvee_{a\in G}U_a\to V_G=\bigvee_{a\in G}V_a.$$

The shifted summand action fixes the wedgepoint. Because $fg$ is null and $f_*$ is an isomorphism on $\pi_1$, $g_*$ is trivial, so g lifts, and the composite with the lifted f is null by homotopy lifting. Let $\bar g:A\to U_G$ be the resulting map after collapse. Then $\bar F\bar g\simeq *$. Its compact image lies in a finite subcomplex, hence factors through some finite wedge $g_S:A\to U_S=\bigvee_{a\in S}U_a$.

### Finite p-group quotients

For every prime p choose a finite p-group quotient $G\twoheadrightarrow Q$ injective on S. Here is a proof of the residual-p property. Represent each free generator $x_i$ by $1+T_i$ in the units of the noncommutative formal series algebra over $\mathbb F_p$. For a nontrivial reduced word $x_{i_1}^{a_1}\cdots x_{i_k}^{a_k}$ in syllables, neighboring indices differ. Put $r_j=p^{v_p(a_j)}$. The first nonconstant monomial of $(1+T_{i_j})^{a_j}$ is $(a_j/r_j)T_{i_j}^{r_j}$ with nonzero coefficient modulo p. This uses the p-power identity and the linear coefficient of an arbitrary integer power, including negative powers, of $1+Z$. The target monomial $T_{i_1}^{r_1}\cdots T_{i_k}^{r_k}$ has k runs and all syllables must contribute to obtain k runs. Its coefficient is the nonzero product of the individual coefficients. Truncating above total degree $\sum r_j$ detects the word, in the finite p-group $1+J$ where J is the nilpotent positive-degree ideal of the truncated algebra. Apply to all differences $a^{-1}b$ of distinct elements in S and take the product and then image. The quotient is injective on S.

Identifying summands in each coset of the kernel gives finite CW wedges $U_Q,V_Q$. The quotient topology is that of these wedges, as openness is tested on each summand. Equivariance descends $\bar F$ to a Q-equivariant continuous map $F_Q:U_Q\to V_Q$; with u the quotient fold from $U_G$ we get $F_Q u\bar g\simeq *$.

### Augmentation and local equivalence

In each positive degree d, mod-p reduced homology of the two finite wedges is respectively $\mathbb F_p[Q]\otimes \widetilde H_d(U;\mathbb F_p)$ and $\mathbb F_p[Q]\otimes \widetilde H_d(V;\mathbb F_p)$. The equivariant matrix for $F_Q$ is thus over the group algebra (or its opposite depending on module convention). Augmenting it, i.e. folding all copies to one, gives the homology map induced by f after collapsing both circle subcomplexes, because the total deck orbit quotient is exactly that circle collapse in the base. This induced map is an integral homology isomorphism (degrees ≥2 by the assumption on f, zero/one by simple connectivity), so by universal coefficients the augmented matrix is square and invertible modulo p.

The augmentation ideal I in $\mathbb F_p[Q]$ is nilpotent. By induction on the finite p-group order, for a central z of order p, the quotient by $(z-1)$ is the group algebra of $Q/\langle z\rangle$. Thus some power $I^N\subset (z-1)$; since $(z-1)^p=0$, $I^{Np}=0$. The trivial group's augmentation ideal is zero. Normalize the matrix by the inverse of its augmented matrix embedded as scalar entries. It becomes $1+L$ with every entry of L in I, so a finite geometric series in $-L$ inverts this matrix. Hence $F_Q$ is a mod-p homology equivalence. The mapping cone has finitely generated integral homology and vanishing reduced mod-p homology; by universal coefficients its reduced integral homology groups are finite of order prime to p. Thus $F_Q$ is a $\mathbb Z_{(p)}$-homology equivalence, and for simply connected spaces its p-localization is a homotopy equivalence by localized Whitehead.

Because the quotient is injective on S, the retraction $\rho:U_Q\to U_S$ takes the selected summands identically to the corresponding copies and collapses the other ones. So $\rho u\bar g=g_S$. Localizing the target at p, $F_Q u\bar g$ null and the localized $F_Q$ invertible imply $u\bar g$ null after localization. Postcompose with the localized retraction to get $g_S$ null after localization at p. This holds separately for every prime.

By [May–Ponto (2012), §8.2 Theorem 8.2.1, pp.157–158](https://www.math.uchicago.edu/~may/BOOKS/KateBookFinal.pdf), the map $[A,U_S]\to\prod_p[A,(U_S)_{(p)}]$ is injective, since A is finite and $U_S$ simply connected (in particular nilpotent). This statement localizes the target, not the domain, so no nilpotence assumption on A is required. Hence $g_S$ and $\bar g$ are null. The initial cover collapse was a homotopy equivalence, so the original lift is null, and its projection g is null. This proves Conjecture 11.4.

## Consequence: the fat-wedge converse

Let $K$ be a simplicial complex on [m], $K_I$ its full subcomplex on I, and $\mathcal R_K=Z_K(D^1,S^0)$ with basepoint −1 in $S^0=\{-1,+1\}$. The polyhedral product is the union of products indexed by the faces of K with the first space on coordinates of that face and the second on the others. Let $\mathcal R_K^k$ be the stage with at most k coordinates nonbasepoint. The authors' Theorem 3.1 gives cone attachments along $\varphi_{K_I}:|\operatorname{Sd} K_I|\to \mathcal R_{K_I}^{|I|-1}$, included in the global lower stage by fixing outside coordinates to −1, for each $|I|=k$.

Assume their Theorem 1.2 conclusion for every tuple $(X_i)$ of based CW complexes:

$$ Z_K(C\underline X,\underline X)\simeq
\bigvee_{\emptyset\ne I\subseteq[m]}|\Sigma K_I|\wedge\widehat X^I,
\quad \widehat X^I=\bigwedge_{i\in I}X_i.$$

Induct on m, taking point spaces outside I to inherit the hypothesis for proper full subcomplexes. All proper attaching maps are thus null by induction. Set $L=\mathcal R_K^{m-1}$, $R=\mathcal R_K$, and $W=\bigvee_{\emptyset\ne I\subsetneq[m]}|\Sigma K_I|$. By null lower attachments $L\simeq W$; by the assumed formula with all $X_i=S^0$, $R\simeq W\vee|\Sigma K|$. Both have finite suspension homotopy types. The top cone has attaching map $\varphi_K$.

For disconnected K, on each component on a proper subset I, its characteristic map is $\varphi_{K_I}$ followed by inserting +1 in outside coordinates. This is the $\alpha_I$ of [Iriye–Kishimoto 2021, p.12](https://arxiv.org/pdf/2102.00190v1#page=12), not the natural inclusion using −1. It lands in L since some I coordinate equals −1. The component restrictions are null by induction and L is path connected, so the full attaching map is null.

For connected K the inclusion $j:L\to R$ is surjective on $\pi_1$ by van Kampen and both free groups have equal finite rank, since the extra wedge summand $|\Sigma K|$ is simply connected. Hopficity gives $\pi_1(j)$ an isomorphism (authors' Lemma 11.3).

Construct a map $R\to W$ by a suspension pinch followed in each proper I summand by coordinate projection $p_I:R\to\mathcal R_{K_I}$ and quotient $q_I$ onto $\mathcal R_{K_I}/\mathcal R_{K_I}^{|I|-1}=|\Sigma K_I|$. Its restriction to L induces a homology isomorphism: filter source by the images of the lower fat-wedge stages, whose successive direct quotients correspond to the null cone attachments; filter target by size of I. For $|I|>k$, the quotient projection $q_Ip_I$ is constant on stage k. For $|I|=k$, the associated graded homology map is identity on the corresponding attachment and zero on every other size-k attachment J because projection then lands in stage at most $|I\cap J|<k$. The map is thus an isomorphism on all associated graded groups and on total homology. Compose the map with $W\simeq L$ to obtain $r:R\to L$ with $rj$ an integral homology isomorphism. Using the wedge-of-circles decomposition of R, change r on that circle subcomplex to realize $\pi_1(j)^{-1}$ and retain the map on the simply connected factor. Then $rj$ induces identity on fundamental group, and hence isomorphism in first homology. Its higher homology map is unchanged.

Since $j\varphi_K$ is null by the cone attachment, apply the proved injectivity theorem to $f=rj$, $g=\varphi_K$, $A=|\operatorname{Sd}K|$ and $B=C=L$. This proves the top attaching map null and hence the induction. Problem 11.1 has an affirmative answer. The converse is asserted with the original universal quantifier on $(X_i)$, not for fewer test spaces or an arbitrary criterion for Golodness.

## References

- Iriye and Kishimoto, [Fat-wedge filtration and decomposition of polyhedral products, Kyoto J. Math. 59 (2019), 1–51](https://doi.org/10.1215/21562261-2017-0038); exact original [arXiv:1412.4866v3, p.37](https://arxiv.org/pdf/1412.4866v3#page=37).
- May and Ponto, [More Concise Algebraic Topology](https://www.math.uchicago.edu/~may/BOOKS/KateBookFinal.pdf), University of Chicago Press, 2012, §8.2.
- Iriye and Kishimoto, [Golod and tight 3-manifolds, Algebr. Geom. Topol. 23 (2023), 2191–2212](https://doi.org/10.2140/agt.2023.23.2191); [2021 author version p.12](https://arxiv.org/pdf/2102.00190v1#page=12), Theorem 5.4 and coordinate map $\alpha_I$.

## AI Usage

OpenAI Dot developed the finite p-group quotient argument, the augmentation-ideal proof, and the extension of the authors' fat-wedge reduction.

## AI Reviewers

Independent OpenAI Dot review checked the exact primary and revised formulations, residual p detection, equivariant quotient and homology argument, the localization theorem, the reduction (including the disconnected case), and scoped prior-art searches. No human peer review or formal verification is claimed.


## Related Work

The original revised 2015 paper poses the linked conjecture and converse. May–Ponto Theorem 8.2.1 supplies the finite-source localization detection, and the authors’ later paper defines the characteristic map with outside coordinates +1. The finite quotient reduction is the new ingredient.
