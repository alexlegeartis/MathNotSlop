# A Finitely Dependent Process That Is Not a Factor of IID

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Choose independently a random lift of every element of the projective special linear group over the integers to a matrix of determinant one in dimension four. The signs obtained by comparing adjacent lifts form an invariant, finitely dependent edge process. An equivariant sampling rule from independent labels would trivialize a nontrivial central extension in the measurable cohomology of a Bernoulli shift, contrary to the theorem of Popa and Sasyk. This gives a negative answer to Question 7.5 of Lyons and Thom. A change of graph gives a binary vertex process invariant under the full automorphism group.

## 1. Finite dependence versus equivariant sampling

A process on a graph is $m$-dependent if its restrictions to any finite collection of sets at pairwise distance greater than $m$ are jointly independent. For edges we use distance in the line graph. A factor of IID for a group action is the image of independent identically distributed labels under an equivariant measurable map. For a Cayley graph and the action by left translations the source is a Bernoulli shift. The map need not have any locality property.

**Theorem 1.** There is a connected locally finite nonamenable Cayley graph with a binary, finitely dependent vertex process invariant under every graph automorphism, which is not a factor of IID. The group can be taken residually finite. There is also a binary, one-dependent edge example for the left action of $\operatorname{PSL}_4(\mathbb Z)$.

This answers Lyons and Thom [1, Question 7.5] in the negative, even for a sofic group. It also gives a negative instance for the general nonamenable-graph variant of Spinka [2, §7, problem 1]. It does not address the regular tree, the closure question [1, Question 7.6], or determinantal processes [1, Question 7.7]. A factor of a Bernoulli shift that is not itself Bernoulli, as discussed just before [1, Question 7.5], would not suffice.

## 2. The obstruction

Use the central extension

$$
1\longrightarrow \{I,-I\}\longrightarrow G=\operatorname{SL}_4(\mathbb Z)
 \stackrel{\pi}{\longrightarrow}\Gamma=\operatorname{PSL}_4(\mathbb Z)
 \longrightarrow 1.
$$

Identify its kernel with the signs. The elementary matrices $E_{ij}=I+e_{ij}$ for $i\ne j$, with $e_{ij}$ the matrix units, generate $G$ by integer row reduction. Indeed their powers perform row additions, and the signed row interchange is a product $E_{ij}E_{ji}^{-1}E_{ij}$. The Euclidean algorithm therefore reduces each primitive first column to the first coordinate vector, and induction finishes the reduction. Also $E_{ij}=[E_{ik},E_{kj}]$ for $k\notin\{i,j\}$, so every homomorphism from $G$ to the unit circle $\mathbb T$ is trivial.

The group $G$ has Kazhdan's property (T), for example by Kassabov [3, Theorem A]. Hence so does its quotient $\Gamma$, by pulling back representations. The infinite group $\Gamma$ is nonamenable: an amenable group's regular representation has almost invariant unit vectors, but here it has no nonzero invariant vector. It is residually finite by reduction modulo primes and quotienting by the two signs: a fixed matrix other than $\pm I$ is distinct from both modulo all sufficiently large primes.

Fix a section $\sigma:\Gamma\to G$ with $\sigma(1)=I$. Write

$$
c(g,h)=\sigma(g)\sigma(h)\sigma(gh)^{-1}\in\{1,-1\}.
$$

Associativity gives the two-cocycle identity. Even as a circle-valued cocycle, $c$ is not of the form $a(g)a(h)/a(gh)$: otherwise the rule

$$
\chi(\epsilon\sigma(g))=\epsilon a(g)
$$

would be a character of $G$ with $\chi(-I)=-1$.

**Lemma 2.** On any Bernoulli shift $(\Omega,\mathbb P)$ of $\Gamma$ there are no measurable functions $w_g:\Omega\to\mathbb T$ satisfying, almost surely,

$$
w_g(\omega) w_h(g^{-1}\omega)= c(g,h) w_{gh}(\omega)
 \qquad (g,h\in\Gamma).
$$

*Proof.* Since $c(1,g)=1$, the equation forces $w_1=1$. The obstruction is the injectivity of the map from group to action cohomology in degree two for Bernoulli shifts of property (T) groups: Popa and Sasyk [4, Theorem 3.1], also Jiang [5, Lemma 2.9 and Remark 2.10]. In the terminology of [4], the displayed equation is the weak one-cocycle identity for the action on functions by $f\mapsto f\circ g^{-1}$. Their theorem with the subgroup equal to $\Gamma$ makes it a weak coboundary, that is,

$$
w_g(\omega)=a(g)u(\omega)\overline{u(g^{-1}\omega)}
$$

for circle-valued $u$ and constants $a(g)\in\mathbb T$. Cancellation gives the excluded formula for $c$. The one-point base is immediate. If needed, any countable list of measurable functions on a product uses only a countably generated part of the base up to null sets: apply the generating rectangles to a countable family of inverse images and code the resulting base sets by indicator sequences. □

## 3. The edge law

Use the undirected Cayley graph with generators $s_{ij}=\pi(E_{ij})$ and their inverses, writing its edges as $\{x,xs_{ij}\}$. The positive generator and the starting vertex are unique, since the positive generators are distinct and none is the inverse of a positive generator. Choose $L_x$ independently and uniformly from $\pi^{-1}(x)$ for each $x\in\Gamma$. Set

$$
B(x,s_{ij})=L_x E_{ij}L_{xs_{ij}}^{-1}.
$$

This is a sign. Reading an edge backwards with the inverse generator and inverse matrix gives the same sign. Disjoint sets of endpoints use disjoint independent lifts, giving one-dependence.

For $a\in\Gamma$, choose any lift $\widetilde a$ and put $L'_{ax}=\widetilde a L_x$. This family has the required independent uniform laws. Its label at the translated edge equals the old label because signs are central. Thus the law is invariant, although choosing a reference lift at every vertex to implement the sampling need not be equivariant.

**Proposition 3.** The law of $B$ is not a factor of a Bernoulli shift of $\Gamma$.

*Proof.* For every $g\in\Gamma$ choose a word in $E_{ij}^{\pm1}$ representing $\sigma(g)$ in $G$. For an edge configuration $b$, let $W_g(b)$ be the product of its labels along the projected word starting at $1$. Under the constructed law telescoping gives

$$
W_g(B)=L_1\sigma(g)L_g^{-1},\qquad
 W_h(g^{-1}B)=L_g\sigma(h)L_{gh}^{-1}.
$$

Here $(a b)(x,s)=b(a^{-1}x,s)$ is the left action. Consequently

$$
W_g(B) W_h(g^{-1}B)=c(g,h) W_{gh}(B)
$$

simultaneously for all $g,h$. This identity involves only observable labels, not a reconstruction of the lifts. If $\Phi$ were an equivariant map producing this law, $w_g=W_g\circ\Phi$ would contradict Lemma 2. □

## 4. Binary vertices and all automorphisms

*Proof of Theorem 1.* Let $A_4$ act by conjugation by even permutation matrices on $G$ and thus on $\Gamma$. This permutes the indices of the generators. It preserves the edge law: conjugating all lifts and relabelling their indices preserves their joint law and fixes the central signs. Together with left translation this gives an action of

$$
\Lambda=\Gamma\rtimes A_4
$$

preserving the law. The action on edges is simply transitive. Indeed, an ordered pair of distinct indices determines a unique even permutation sending $(1,2)$ to that pair, and then the starting vertex determines the translation. Thus the edge set is identified with $\Lambda$ by

$$
(x,\tau)\longmapsto \{x,xs_{\tau(1),\tau(2)}\}.
$$

If this binary vertex process were a factor of the Bernoulli shift of $\Lambda$, restricting to $\Gamma$ would give the impossible factor in Proposition 3: the sets $\Gamma(1,\tau)$ for $\tau\in A_4$ are the twelve cosets, and $(a,1)(x,\tau)=(ax,\tau)$. Hence the source labels at $(x,\tau)$, grouped over $\tau$, give independent identically distributed vectors indexed by $x$, with the ordinary shift action of $\Gamma$.

The group $\Lambda$ is finitely generated and nonamenable, since it contains $\Gamma$. It is residually finite by the same congruence maps, retaining $A_4$ in each semidirect product. In particular it is sofic and not virtually abelian. By Leemann and de la Salle [6, Theorem 1.1] it has a connected finite-degree Cayley graph whose only automorphisms are the left translations. Give $\Lambda$ this graph. Under the edge identification the original line graph was locally finite and invariant by left translation, so there is a finite maximum $M$ of the new distances from $1$ to its old neighbors. Every pair of vertices whose original edges share an endpoint is thus at new distance at most $M$. The binary process is $M$-dependent and has all the required invariances. □

## 5. A direct check of the cohomological step

Here is a short verification of Lemma 2 using just property (T) and a deformation of Bernoulli coordinates, following the idea of [4]. Suppose the $w_g$ exist. Take two independent input configurations $X,Y$ and independent IID auxiliary labels $J_x$ uniform on $\{1,\ldots,N\}$. For $0\le t\le N$, let $X^t$ use $Y_x$ where $J_x\le t$ and $X_x$ elsewhere. These are equivariant copies of the original Bernoulli shift on a common Bernoulli space with point $\xi=(X,Y,J)$. For successive configurations the multipliers cancel, so

$$
b_{g,t}(\xi)=w_g(X^{t-1})\overline{w_g(X^t)}
$$

is an ordinary circle-valued one-cocycle. On any fixed finite set of group elements,
$\|b_{g,t}-1\|_2\to0$ uniformly in $t$ as $N\to\infty$. Indeed approximate each $w_g$ in $L^2$ by a bounded function on a common finite coordinate set $F$; successive configurations agree there except with probability at most $|F|/N$.

Choose this finite set of group elements to be a Kazhdan set and take $N$ large enough. For each $t$, the unitary representation

$$
f(\xi)\longmapsto b_{g,t}(\xi) f(g^{-1}\xi)
$$

then has a nonzero invariant vector, by testing the constant unit vector. Its modulus is constant by ergodicity, so it can be normalized to have modulus one. Multiplying these normalized vectors over $t$ gives $v$ satisfying

$$
w_g(X)\overline{w_g(Y)}=v(X,Y,J)\overline{v(g^{-1}X,g^{-1}Y,g^{-1}J)}.
$$

Replace $J$ by an independent copy $J'$. The ratio of the two transfer functions is invariant under the diagonal shift and hence constant, since a finite product of Bernoulli shifts of an infinite group is ergodic. The constant is one by using three independent copies of $J$ and multiplying the ratios. Thus $v$ depends only on $X,Y$ up to null sets. For an independent third configuration $Z$ the same invariance gives

$$
v(X,Y)v(Y,Z)/v(X,Z)=\lambda
$$

for a constant $\lambda$. Fubini with a fixed typical $Z$ gives $v(X,Y)=\lambda u(X)/u(Y)$. Substitution shows that $w_g(X)u(g^{-1}X)/u(X)$ has the same value on independent $X,Y$ and is therefore constant, yielding the forbidden $a(g)$ as before.

**AI usage.** OpenAI Dot developed the reduction and drafted this note.

## References

1. R. Lyons and A. Thom. [Invariant coupling of determinantal measures on sofic groups](https://doi.org/10.1017/etds.2014.70). Ergodic Theory Dynam. Systems 36 (2016), 574–607. [Question 7.5](https://arxiv.org/pdf/1402.0969#page=25).

2. Y. Spinka. [Finitely dependent processes are finitary](https://arxiv.org/abs/1901.00123). Ann. Probab. 48 (2020), §7, open problem 1.

3. M. Kassabov. [Kazhdan constants for $SL_n(Z)$](https://arxiv.org/abs/math/0311487). Theorem A.

4. S. Popa and R. Sasyk. [On the cohomology of actions of groups by Bernoulli shifts](https://arxiv.org/abs/math/0310211). Theorem 3.1.

5. Y. Jiang. [A remark on $\mathbb T$-valued cohomology groups of algebraic group actions](https://arxiv.org/abs/1509.08278). J. Funct. Anal. 271 (2016), 577–592, Lemma 2.9 and Remark 2.10.

6. P.-H. Leemann and M. de la Salle. [Cayley graphs with few automorphisms: the case of infinite groups](https://arxiv.org/abs/2010.06020). Theorem 1.1.
