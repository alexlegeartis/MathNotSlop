# A Binary Limit of Block Factors Outside the Factors of IID

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

On every countable nonamenable sofic group a binary process can be a limit of block factors in Ornstein's $\bar d$ metric without being a factor of any Bernoulli shift. On three symbols the approximating processes can themselves be isomorphic to Bernoulli shifts. This answers Question 7.6 of Lyons and Thom by combining Bowen's inverse limit with the generator theorem of Seward and completely positive entropy of Kerr. We also give an independent construction with explicit error bounds, in which an obstruction from group cohomology appears only after all coordinates have been recovered.

## 1. The closure question

Let $G$ be a countable group acting by left shifts on $K^G$, with $K$ a finite alphabet. For invariant laws $\nu,\nu'$ define

$$
\bar d(\nu,\nu')=\inf \mathbb P(X_1\ne X'_1),
$$

where $1$ is the group identity and the infimum is over invariant joinings of the laws. This is exactly the one-orbit case of the metric in Lyons and Thom [1, §7]. In particular, approximating the laws of finite windows alone would not suffice. A factor of IID is the law of an equivariant measurable function of independent identically distributed labels. For a block factor the value at the identity uses only a deterministic finite set of labels.

**Theorem 1.** For every countable nonamenable sofic group $G$ there is a binary invariant process that is not a factor of IID but is a $\bar d$-limit of binary block factors. With a third symbol available, the same limit admits block factor approximants whose shift actions are measurably isomorphic to Bernoulli shifts.

Taking even the free group on two generators gives a negative answer to [1, Question 7.6]: the regular action is transitive. The argument starts from Bowen's inverse limit [2, Lemma 5.4]. In [2, Remark 22] Bowen asks for a finite-alphabet version; the three-symbol assertion gives one for the stated groups. By contrast, the finite-alphabet limit in [2, Theorem 7.10] is not Bernoulli but is still a factor of a Bernoulli shift.

## 2. Proof via the inverse limit

*Proof of Theorem 1.* Let $0<p_n<1/2$ have binary Shannon entropy less than $2^{-n}$. Let $Z_n$ be the Bernoulli shift over $G$ with single-site law $(1-p_n,p_n)$. By Bowen [3, Corollary 1.3], any two nontrivial Bernoulli shifts of $G$ factor onto one another. Choose factor maps $Z_{n+1}\to Z_n$ and take their probability-preserving inverse limit $Z$, as in [2, Lemma 5.4]. Write $\mathcal F_n$ for the pullback of the stage $n$ sigma-field. These sigma-fields increase and generate $Z$ modulo null sets. The action is ergodic, since conditional expectation of an invariant function onto each stage is constant. The space is standard and nonatomic, the latter already true for its first factor.

Let $\xi_n$ be the bit at the identity in stage $n$, pulled back to $Z$. For each $m$ the partition recording $(\xi_n)_{n\ge m}$ is countable modulo null sets: $\sum_n p_n<\infty$, so only finitely many entries are one almost surely. Its translates generate $Z$, since all stages from $m$ onward are recorded. Its Shannon entropy is at most $\sum_{n\ge m}2^{-n}$ by subadditivity and increasing finite truncations. Thus the Rokhlin entropy, the infimum of Shannon entropies of countable generating partitions, is zero.

Fix any sofic approximation $\Sigma$ of $G$. The entropy inequality [2, Proposition 2.11] gives

$$
h_\Sigma(Z)\le h_{\rm Rok}(Z)=0.
$$

Kerr [4, Theorem 2.6] proves that every nontrivial factor of a Bernoulli shift of a sofic group has strictly positive entropy for that same approximation. Hence $Z$ is not such a factor. No monotonicity of sofic or Rokhlin entropy under taking factors is used.

By Seward's generator theorem [5, Theorem 1.1], applied with trivial conditioning and the fair two-point vector, there is a binary observable $\beta$ whose translates generate $Z$. For any observable $f$ write $[f](z)_g=f(g^{-1}z)$. The binary process $[\beta]$ is isomorphic to $Z$ by the generating property, so its law is not a factor of IID.

Choose binary $\beta_n$ on stage $n$ with $\delta_n=\mathbb P(\beta_n\ne\beta)\to0$. Indeed, thresholding the conditional expectations onto $\mathcal F_n$ at $1/2$ works by martingale convergence, and each resulting event can be approximated within $2^{-n}$ in measure by an event on finitely many stage coordinates. Use these latter approximations for $\beta_n$. Then $[\beta_n]$ are binary block factors. Their joint realizations with $[\beta]$ on $Z$ are invariant joinings, giving $\bar d$ at most $\delta_n$.

Finally put $\gamma_n=2$ where $\xi_n=1$ and $\gamma_n=\beta_n$ elsewhere. The same joining gives $\bar d$ at most $\delta_n+p_n$ to the limit, regarded as a process on $\{0,1,2\}$. The symbol $2$ recovers the entire stage configuration by its positions. Thus $[\gamma_n]$ is both a block factor of $Z_n$ and isomorphic to $Z_n$. □

## 3. A second construction without entropy theory

Here is an independent example with an explicit approximation error. Its alphabet is larger. The group and the obstruction differ from those used in the preceding reduction.

Let $F$ be the free group on $p,q$, $A=\bigoplus_{n\ge1}\mathbb Z/2$ with basis $(e_n)$, and $\Gamma=F\times A$. Write $\chi:F\to\{1,-1\}$ for the character with $\chi(p)=1,\chi(q)=-1$, and $\lambda:A\to\mathbb Z/2$ for the sum of the coordinates. Use independent fair signs $U(x,a)$ at $(x,a)\in\Gamma$. First define the full collection of horizontal and vertical edge labels by

$$
H_s(x,a)=\chi(s)^{\lambda(a)} U(x,a)U(xs,a),\quad s=p,q,
 \qquad
 V_n(x,a)=U(x,a)U(x,a+e_n).
$$

Each edge has the same sign in reverse. The law is invariant: under translation by $(y,b)$ replace the input at $(yx,b+a)$ by $\chi(x)^{\lambda(b)}U(x,a)$. This preserves the product law, and the extra signs cancel the change in the horizontal multiplier.

**Lemma 2.** The full collection is not a factor of IID for $\Gamma$.

*Proof.* For $g=(x,a)$, let $W_g$ be the product along the path from $(1,0)$ first following the reduced word for $x$, then adding the basis vectors of $a$ in increasing order. For $h=(y,b)$, writing $B=(H,V)$, telescoping gives

$$
W_g(B)=U(1,0)U(x,a),\qquad
 W_h(g^{-1}B)=\chi(y)^{\lambda(a)}U(x,a)U(xy,a+b).
$$

Thus a Bernoulli factor map would give sign functions $w_g$ on a Bernoulli shift satisfying

$$
w_g(\omega)w_h(g^{-1}\omega)=c(g,h)w_{gh}(\omega),
 \qquad c(g,h)=\chi(y)^{\lambda(a)} .
$$

The multiplier $c$ is a two-cocycle by multiplicativity in each variable. It is not a circle-valued coboundary: a coboundary $d(g)d(h)/d(gh)$ is symmetric on commuting pairs, whereas $c$ is not symmetric on $(1,e_1),(q,0)$.

On the other hand, the diagonal square of the Bernoulli action is itself a weakly mixing Bernoulli shift for any nontrivial standard base. It is circle-cocycle superrigid by Popa [6, Corollary 1.2]: the subgroups $F$ and $A$ commute, $F$ is nonamenable, $A$ is infinite and normal, every $A$-orbit of coordinates is infinite, and the stabilizers in $F$ are trivial. The circle is among the allowed targets. Jiang [7, Lemma 2.9] therefore makes the map from circle-valued group cohomology to action cohomology injective in degree two. The displayed identity violates this injectivity. A degenerate base would give an ordinary coboundary directly. Arbitrary product bases can be reduced to standard bases since the countably many sign functions use only a countably generated part of the base up to null sets. □

### A finite alphabet with a measurable inverse

Add independent fair marker bits $M(x,a)$, independent also of $U$. At each site let

$$
N(x,a)=\min\{j\ge1:M(xp^{j-1},a)=1\}.
$$

This is finite simultaneously at all sites almost surely. Record the four coordinates

$$
X(x,a)=\big(M(x,a), H_p(x,a), H_q(x,a), V_{N(x,a)}(x,a)\big).
$$

The index $N$ can be read from the markers. To recover $V_n(x,a)$ search in order through $k=0,1,2,\ldots$ for the first $N(xp^{kn},a)=n$. These tests on disjoint runs of $n$ markers are independent with probability $2^{-n}$ of success. Hence all countably many searches terminate almost surely. Put $l=kn$ for the first success. The displayed vertical label at $(xp^l,a)$ and the horizontal labels give

$$
V_n(x,a)=V_n(xp^l,a)\prod_{i=0}^{l-1} H_p(xp^i,a)H_p(xp^i,a+e_n)
$$

since $\chi(p)=1$. The search and the formula commute with left translation. Thus $X$ is not a factor of IID by Lemma 2.

### An equivariant rule at each finite stage

In $X^{(m)}$ replace the last coordinate by $1$ whenever $N>m$. Use the same $U,M$ in the definition of both processes. Their joint law is invariant by the same change of signs as before. In particular

$$
\bar d\big(\mathcal L(X^{(m)}),\mathcal L(X)\big)\le 2^{-m}.
$$

This is a joining of the laws, not an assertion that the given formulas in $U,M$ are equivariant.

Let $A_m$ be the span of $e_1,\ldots,e_m$. For each $s=p,q$ add an independent field of IID continuous priorities, independent of $U,M$. For every $x$ and coset $C$ of $A_m$ in $A$, let $j(x,s,C)$ be the unique $b\in C$ with least $s$-priority at $(x,b)$. These are independent uniform choices on the respective finite cosets. At $(x,a)$, for $C=a+A_m$, use

$$
\widetilde H_s(x,a)=
 \chi(s)^{\lambda(a-j(x,s,C))} U(x,a)U(xs,a)
$$

and leave the markers and retained vertical labels unchanged. This rule is equivariant: translating the layer subtracts the same shift in the difference $a-j$. It uses only finitely many inputs per site since it need only inspect the first $m$ markers in the search and the finite coset of priorities.

To check the law, condition on all priorities. The ratio $\widetilde H_s/H_s$ equals $\chi(s)^{\lambda(j(x,s,C))}$, constant as $a$ ranges over $C$. On the Cayley tree of $F$ assign vertex signs $r_C(x)$, starting with $r_C(1)=1$, such that $r_C(x)r_C(xs)$ equals this ratio on every edge. The unique paths in the tree make this possible. Multiplying $U(x,a)$ by $r_C(x)$ for $a\in C$ preserves its product law, realizes the modified horizontals and does not change any retained vertical label, since both ends lie in $C$. The temporary choice of root was used only to check the law. Hence $X^{(m)}$ is a block factor.

### A finitely generated group

Identify the basis of $A$ with the integers by a fixed bijection. Then $\Gamma$ embeds in the finitely generated group $\Lambda=F\times(A\rtimes\mathbb Z)$, with the integers shifting the basis. On each left coset $t\Gamma$ put an independent copy of the joining above, transported by $g\mapsto tg$. Left multiplication permutes the cosets and changes these coordinates by left translations in $\Gamma$. The joint law is therefore invariant and the discrepancy at the identity is still at most $2^{-m}$. The approximating block rule uses the same finite set of right offsets in $\Gamma$ at every site of $\Lambda$, so is equivariant without a choice of representatives. If the limit were a $\Lambda$-factor of IID, restrict its output to $\Gamma$ and group the input labels over right cosets $\Gamma t$: the vectors $(U_{gt})_t$ are IID over $g\in\Gamma$ and transform by left shift. This contradicts the conclusion for $X$.

**AI usage.** OpenAI Dot developed the reductions and drafted this note.

## References

1. R. Lyons and A. Thom. [Invariant coupling of determinantal measures on sofic groups](https://doi.org/10.1017/etds.2014.70). [Question 7.6](https://arxiv.org/pdf/1402.0969#page=25).

2. L. Bowen. [Examples in the entropy theory of countable group actions](https://arxiv.org/abs/1704.06349). Proposition 2.11, Lemma 5.4, Theorem 7.10 and [Remark 22](https://arxiv.org/pdf/1704.06349#page=99).

3. L. Bowen. [Finitary random interlacements and the Gaboriau–Lyons problem](https://arxiv.org/abs/1707.09573). Corollary 1.3.

4. D. Kerr. [Bernoulli actions of sofic groups have completely positive entropy](https://www.uni-muenster.de/IVV5WS/WebHop/user/kerrd/papers/bernoullicpe20.pdf). Israel J. Math. 202 (2014), 461–474, Theorem 2.6.

5. B. Seward. [Krieger's finite generator theorem for actions of countable groups I](https://arxiv.org/abs/1405.3604). Theorem 1.1.

6. S. Popa. [On the superrigidity of malleable actions with spectral gap](https://arxiv.org/abs/math/0608429). Corollary 1.2.

7. Y. Jiang. [A remark on $\mathbb T$-valued cohomology groups of algebraic group actions](https://arxiv.org/abs/1509.08278). Lemma 2.9.
