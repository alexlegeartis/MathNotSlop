# Every copula admits a weakly mixing representation (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Let $I=[0,1]$ with Borel Lebesgue probability $\lambda$. An $n$-copula $C$ is the distribution function of a probability measure on $I^n$ whose one-dimensional marginals are all $\lambda$. Sempi observed that every copula can be represented by measure-preserving transformations $\varphi_1,\ldots,\varphi_n:I\to I$ through

$$
C(x_1,\ldots,x_n)=\lambda\!\left(\bigcap_{j=1}^n\varphi_j^{-1}([0,x_j])\right).
$$

In Problem 6.4 of Klement and Mesiar ([*Open problems posed at FSTA 2006*](https://www.kybernetika.cz/content/2006/2/225/paper.pdf#page=5), p. 229), he asks whether a copula representable by $n$ ergodic or $n$ weakly mixing transformations possesses particular properties. The transformations act on a common copy of $I$ and are not assumed invertible or commuting.

We prove that every copula admits weakly mixing coordinates, and that such tuples are generic among all representations of a given joint law.

## Theorem

Let $\mu$ be a Borel probability measure on $I^n$, $n\ge2$, with uniform one-dimensional marginals. Define

$$
\mathcal R_\mu=\{F:I\to I^n\text{ Borel}:F_\#\lambda=\mu\}/\text{a.e.}
$$

and equip it with the metric

$$
d(F,G)=\int_I\sum_{j=1}^n |F_j(x)-G_j(x)|\,d\lambda(x).
$$

**Theorem.** The tuples in $\mathcal R_\mu$ for which every coordinate $F_j$ is weakly mixing form a dense $G_\delta$ set. In particular every $n$-copula has a representation by $n$ weakly mixing transformations.

### Completeness and the weak-mixing condition

The ordinary representation theorem (Olsen–Darsow–Nguyen 1996, Vitale 1996, Kolesárová–Mesiar–Sempi 2008, de Amo et al. 2011) gives a point of $\mathcal R_\mu$. Equivalently, one can sample $\mu$ measurably from a single uniform variable by coding $I^n$ into a Borel subset of $I$ and using a distributional quantile. The marginal conditions mean that each coordinate of every $F\in\mathcal R_\mu$ preserves $\lambda$. The space is closed in $L^1(I;I^n)$: if $F_k\to F$ in $L^1$, then $F_k\to F$ in probability, so integrals of bounded continuous functions of the tuple converge to the integrals against the law of $F$. Since all the laws of $F_k$ equal $\mu$, the limiting law is $\mu$. Thus $\mathcal R_\mu$ is a nonempty complete metric space. We use Borel representatives throughout; changing a measure-preserving map on a null set changes its iterates only on null sets.

We first verify that weak mixing is a $G_\delta$ property in the $L^1$ space of measure-preserving endomorphisms of $I$. We use the equivalent condition that $T\times T$ is ergodic on $I^2$ (see Walters, 1982). This equivalence holds also for noninvertible transformations. For real centered indicator functions $f,g$, the correlation square is

$$
|\langle f\circ T^k,g\rangle|^2
=\langle(f\otimes f)\circ(T\times T)^k,g\otimes g\rangle .
$$

Product ergodicity implies that its Cesàro mean tends to zero, hence so does the Cesàro mean of the absolute correlations. Conversely, the absolute-correlation condition, applied to centered functions, gives the ergodic Cesàro limit for pairs of elementary tensors by expanding into constant and centered parts. Density then gives the product ergodic condition.

Let $U_T h=h\circ(T\times T)$ be the Koopman isometry on $L^2(I^2,\lambda^2)$. If $T_k\to T$ in $L^1(I)$, the product maps converge in probability on $I^2$. Composing with any bounded continuous $h$ gives convergence in $L^2$; density and the isometry property give strong convergence on all of $L^2$. By telescoping, all fixed powers $U_{T_k}^j$ converge strongly to $U_T^j$.

Take a countable dense sequence $(h_\ell)_{\ell\ge1}$ of the mean-zero subspace $L_0^2(I^2)$. Write

$$
A_N(T)=\frac{1}{N}\sum_{k=0}^{N-1}U_T^k.
$$

The mean ergodic theorem gives strong convergence $A_N(T)\to P_T$, the orthogonal projection onto the fixed space. Since $P_TA_N(T)=P_T$,

$$
\inf_{N\ge1}\|A_N(T)h_\ell\|_2=\|P_Th_\ell\|_2.
$$

Thus $T\times T$ is ergodic precisely when

$$
T\in\bigcap_{\ell,m\ge1}\bigcup_{N\ge1}
\{T:\|A_N(T)h_\ell\|_2<1/m\}.
\tag{1}
$$

The sets in braces are open by the strong continuity proved above. Their inverse images under a coordinate projection on $\mathcal R_\mu$ are also open. This proves the claimed $G_\delta$ condition.

### Preserving the law while making one coordinate mixing

**Lemma.** For every $F\in\mathcal R_\mu$, coordinate $i$ and $\varepsilon>0$, there exists $G\in\mathcal R_\mu$ with $d(F,G)<\varepsilon$ such that $G_i$ is strongly mixing.

**Proof.** Choose a finite Borel partition $(B_l)_{l=1}^s$ of $I^n$ into rectangles of diameter at most $\delta$ in the $\ell^1$ metric. Let $A_l=F^{-1}(B_l)$. Write $\mu_y$ for a Borel version of the regular conditional probability of $\mu$ given coordinate $i$ equal to $y$. Its support lies in $\{z:z_i=y\}$ for $\lambda$-almost every $y$. Set $p_l(y)=\mu_y(B_l)$. Thus $p_l(y)$ is the conditional probability of the source label $A_l$ given $F_i=y$.

Choose a finite partition $\mathcal Q=(Q_a)$ of $I$ refining $(A_l)$ and sufficiently fine that

$$
\sum_l\|\mathbb E[p_l\mid\mathcal Q]-p_l\|_{L^1(\lambda)}<\delta .
\tag{2}
$$

Such a partition is obtained by adjoining sufficiently fine dyadic interval partitions to $(A_l)$; the resulting conditional expectations converge to each $p_l$ in $L^1$. Discard cells of measure zero, assigning their union to a positive cell modulo null sets. Put $q_a=\lambda(Q_a)>0$.

#### A mixing endomorphism with prescribed coarse transitions

Define

$$
M_{ab}=\lambda(Q_a\cap F_i^{-1}(Q_b)).
$$

Both row and column margins of $M$ are $q$. For $0<\eta<1$ put

$$
M'_{ab}=(1-\eta)M_{ab}+\eta q_aq_b,\qquad
P_{ab}=M_{ab}/q_a,\quad P'_{ab}=M'_{ab}/q_a.
$$

The transition matrix $P'$ is strictly positive and has stationary law $q$. Viewing $q$ as a row vector, we have

$$
(P')^k=(1-\eta)^kP^k+\bigl(1-(1-\eta)^k\bigr)\mathbf 1q,
$$

because $P\mathbf 1=\mathbf 1$ and $qP=q$. In particular $(P')^k\to\mathbf 1q$.

Take a stationary one-sided Markov chain $(S_0,S_1,\ldots)$ with transition $P'$ and initial law $q$, together with an independent sequence $(R_0,R_1,\ldots)$ of independent uniform variables on $I$. Denote their joint path space and probability by $(\mathcal X,\rho)$. Its left shift $\sigma$ is measure preserving and strongly mixing: for cylinder events this follows from convergence of the Markov transition powers and independence of separated uniform-variable blocks, and for all measurable events it follows by approximation with cylinders in measure.

Each cell $\{S_0=a\}$ is a nonatomic standard probability space after normalization, owing to the uniform variables. Choose a measure-space isomorphism modulo null sets $h:\mathcal X\to I$ that maps $\{S_0=a\}$ onto $Q_a$ modulo null sets. This can be done separately in the cells. Then

$$
T=h\circ\sigma\circ h^{-1}
$$

is a strongly mixing Lebesgue-preserving endomorphism on $I$ (extend by a Borel definition on the null exceptional set).

For $x=h(\omega)$ write $y=T(x)=h(\sigma\omega)$. Up to null sets, the variable $y$ determines the entire future $(S_1,R_1,S_2,R_2,\ldots)$, since $h$ is a measure-space isomorphism. If $y\in Q_b$, the Markov property and stationarity give

$$
\mathbb P(S_0=a\mid y)=\frac{M'_{ab}}{q_b}.
$$

In particular, $R_0$ is independent of the entire state chain and this future. Let $L(x)=l$ when $x\in A_l$; this label is determined by $S_0$ because $\mathcal Q$ refines $(A_l)$. Its conditional probability under the new coordinate $y=T(x)$ is

$$
\begin{aligned}
\widetilde p_l(y)
&=\sum_{a:Q_a\subset A_l}\frac{M'_{ab}}{q_b}\\
&=(1-\eta)\mathbb E[p_l\mid\mathcal Q](y)+\eta\lambda(A_l),
\qquad y\in Q_b.
\end{aligned}
\tag{3}
$$

Indeed $\sum_{a:Q_a\subset A_l}M_{ab}=\lambda(A_l\cap F_i^{-1}(Q_b))=\int_{Q_b}p_l\,d\lambda$; inclusion of cells here is modulo null sets. Since the $\ell^1$ distance between two probability vectors is at most $2$, equations (2) and (3) give

$$
\sum_l\|\widetilde p_l-p_l\|_1\le\delta+2\eta.
\tag{4}
$$

#### Restoring the exact joint law

The next step keeps $T$ unchanged and restores the tuple law exactly. For each $y$, define

$$
b_l(y)=\min\{\widetilde p_l(y),p_l(y)\},\qquad
r(y)=1-\sum_l b_l(y)=\frac12\sum_l|\widetilde p_l(y)-p_l(y)|.
$$

For $r(y)>0$ put

$$
H_{lk}(y)=\mathbf 1_{\{l=k\}}b_l(y)
+\frac{(\widetilde p_l(y)-b_l(y))(p_k(y)-b_k(y))}{r(y)}.
$$

When $r(y)=0$ keep only the diagonal term. This is a measurable maximal coupling of the label distributions $\widetilde p(y)$ and $p(y)$: its row and column margins are those distributions, and its off-diagonal mass is $r(y)$, since at each index at least one of the two residuals vanishes.

The independent variable $R_0$ can be split by alternating its binary digits into two independent uniforms $V,W$, jointly independent of $(y,L)$. Use $V$ and the row probabilities $H_{Lk}(y)/\widetilde p_L(y)$ to select a new label $K$ (rows of zero mass are irrelevant). Given $y$, the pair $(L,K)$ has conditional law $H(y)$ and $W$ is independent of $(y,L,K)$.

For $p_k(y)>0$, let $\mu_y^k$ be the restriction of $\mu_y$ to $B_k$, divided by $p_k(y)$. On zero-mass cases choose an arbitrary valid probability kernel. Sample $z\in I^n$ from $\mu_y^K$ by using $W$. This sampling is jointly Borel: encode $I^n$ as a Borel subset of $I$, push each conditional law forward, apply the generalized quantile to $W$, then decode. The quantile is jointly measurable by testing at rational thresholds; values outside the coding range form a null set. All kernels and conditional probabilities may be chosen Borel, with arbitrary valid definitions on exceptional null sets.

Define $G_i(x)=y=T(x)$ and $G_j(x)=z_j$ for $j\ne i$. Because the conditional law $\mu_y$ is supported on $z_i=y$ almost everywhere, this tuple equals the sampled $z$ almost surely. Given $y$, its law is

$$
\sum_k p_k(y)\mu_y^k=\mu_y.
$$

Since $T$ preserves $\lambda$, it follows that $G_\#\lambda=\mu$. Thus $G\in\mathcal R_\mu$ and its $i$th coordinate is strongly mixing.

Finally, $F(x)\in B_L$ and $G(x)\in B_K$ almost surely. On $\{L=K\}$ their $\ell^1$ distance is at most $\delta$, and otherwise it is at most $n$. The mismatch probability is the integral of $r(y)$. Hence by (4),

$$
d(F,G)\le\delta+n\mathbb P(L\ne K)
\le\delta+\frac n2(\delta+2\eta).
$$

Taking $\delta,\eta$ sufficiently small proves the lemma. $\square$

### Conclusion of the proof

For each coordinate $i$, let $\mathcal E_i$ be the subset of $\mathcal R_\mu$ for which that coordinate is weakly mixing. By (1) it is $G_\delta$, and by the lemma and the implication from strong to weak mixing it is dense. The open sets in its $G_\delta$ description are therefore dense. Baire's theorem for $\mathcal R_\mu$ gives that $\bigcap_{i=1}^n\mathcal E_i$ is a dense $G_\delta$ set. In particular it contains a tuple $F$, and $F_\#\lambda=\mu$ gives the desired copula formula for every $x_1,\ldots,x_n$. This proves the theorem.

## Relation to earlier work and scope

The ordinary representation by measure-preserving maps goes back to [Olsen, Darsow and Nguyen (1996)](https://www.jstor.org/stable/4355897) and [Vitale (1996)](https://www.jstor.org/stable/4355905); see [Kolesárová, Mesiar and Sempi (2008)](https://doi.org/10.1007/s00009-008-0153-2), Theorem 3.1 and Appendix, and [de Amo, Díaz Carrillo and Fernández-Sánchez (2011)](https://doi.org/10.1007/s00009-010-0073-9), p. 437, Theorem 4. Kolesárová et al. also observe on p. 328 that common precomposition by a measure-preserving map leaves the copula unchanged. Their Corollaries 3.2 and 3.3, discussed in [Sempi's 2007 slides 10–11](https://www-1.ms.ut.ee/tartu07/presentations/sempi.pdf#page=10), use powers of strongly mixing maps or ergodic averages to approach the independence copula, not to realize a fixed arbitrary copula with mixing coordinates.

Weak mixing appears in the shuffle approximation theorem of [Durante, Sarkoci and Sempi (2009)](https://doi.org/10.1016/j.jmaa.2008.11.064), Theorem 14 and Lemma 15. Mixing and ergodic limits are studied for general measure-preserving shuffles by [Trutschnig and Fernández Sánchez (2013)](https://www.trutschnig.net/p09.pdf). These operations change the copula. [Griessenberger, Fernández Sánchez and Trutschnig (2022)](https://www.trutschnig.net/p42.pdf#page=12), author manuscript pp. 12–13, Theorem 4.4 and Remark 4.5, show that the independence copula is the only absolutely continuous copula invariant under the double shuffle by two strongly mixing transformations. Our theorem does not impose invariance under the product dynamics of the representing maps; it concerns their joint law on one common source interval. Further ordinary constructions, including star-product decompositions and piecewise monotone examples, are discussed by [de Amo et al. (2022)](https://doi.org/10.1016/j.fss.2022.10.002), as described in their introduction.

Ordinary representation alone does not ensure the dynamics of the coordinates. Nor does generic weak mixing in the full automorphism group directly settle the constrained problem. In fact, a product copula cannot even have one invertible representing coordinate, since then every other coordinate would be measurable with respect to it and independence would imply degeneracy (de Amo et al. 2011, Corollary 6, p. 438; [Durante and Sempi 2016](https://doi.org/10.1201/b18674), Corollary 3.5.4). The result here allows general endomorphisms. It preserves the given joint law exactly, permits singular as well as absolutely continuous copulas, and asserts weak mixing separately for every coordinate. It does not assert that all coordinates are simultaneously strongly mixing or that they commute.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact source question and the related literature within the stated scope. No formalization or human review is claimed.
