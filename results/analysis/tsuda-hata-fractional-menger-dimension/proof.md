# A fractional Menger dimension with the maximal range (1993)

**Original question.** Koichi Tsuda and Masayoshi Hata, *Fractional topological dimension function*, Topology Proceedings 18 (1993), 323–328, [Question 1, p.324](http://topology.nipissingu.ca/tp/reprints/v18/tp18021.pdf#page=3):

> Question 1. Are there any fractional topological dimension functions?
>
> In other words, is every Menger dimension function forced to be discrete-valued?

Let \(\mathcal E\) denote all subsets of finite-dimensional Euclidean spaces (equivalently all finite-dimensional separable metric spaces up to homeomorphism). Its five Menger axioms require: regularity \(D(\varnothing)=-1\), \(D(\{x\})=0\), \(D([0,1]^n)=n\); monotonicity under inclusion; the countable relatively closed sum equality \(D(X)=\sup_j D(X_j)\) when \(X=\bigcup_jX_j\); a compact member of \(\mathcal E\) into which each \(X\) embeds preserving \(D\); and homeomorphism invariance. Hayashi's bound, cited in the source's Remark 2, is \(\min\{1,\dim X\}\le D(X)\le\dim X\), excluding values in \((0,1)\).

**Theorem.** A single Menger dimension function on all of \(\mathcal E\) has range exactly \(\{-1,0\}\cup[1,\infty)\), already on compact spaces.

**Proof.** Enumerate the primes \(p_0,p_1,\ldots\), and set \(g_i(X)=\dim_{\mathbb F_{p_i}}X\), the cohomological dimension with coefficients in the additive group of the finite field \(\mathbb F_{p_i}\). For nonempty \(X\) this is the least integer \(n\ge0\) such that the relative Čech groups \(H^m(X,A;\mathbb F_{p_i})\) vanish for every closed \(A\subseteq X\) and every \(m>n\); set \(g_i(\varnothing)=-1\). These functions satisfy the Menger axioms on \(\mathcal E\), as recalled in the original paper. In particular \(g_i(X)\le\dim X<\infty\). Enumerate the rationals \(\delta_i\in(0,1)\), \(i\ge1\), and define
\[
D(X)=\max\{g_0(X),\sup_{i\ge1}(g_i(X)-\delta_i)\}.
\]
It is finite and satisfies the empty, singleton and cube normalizations because all the \(g_i\) take the prescribed value there and \(g_0\) attains it unshifted. Monotonicity and homeomorphism invariance pass through the maximum and supremum. For a countable relatively closed cover \(X=\bigcup_j X_j\), the closed sum equality gives
\[
D(X)=\max\{\sup_jg_0(X_j),\sup_{i\ge1}\sup_j(g_i(X_j)-\delta_i)\}
=\sup_jD(X_j).
\]

Compactification is more delicate, since independent choices of compactifications for the different primes do not suffice. Shvedov's compactification theorem, proved in [Kuz'minov (1968), Chapter II §7 Theorem 28, p.40](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=5668&what=fullteng&option_lang=eng), gives a compactification of a finite-dimensional paracompact space preserving both its covering dimension and its cohomological dimensions with respect to all finitely generated coefficient groups simultaneously. Its weight is at most that of a prescribed starting compactification (with bound taken at least countable). For \(X\in\mathcal E\), choose the starting compactification metrizable, e.g. the closure of a bounded Euclidean embedding. Shvedov's output \(K\) is compact Hausdorff with countable weight, hence metrizable, and has the same finite covering dimension as \(X\). The Menger–Nöbeling embedding theorem puts \(K\) in some finite-dimensional Euclidean space. All \(g_i\) are preserved, and hence \(D(K)=D(X)\). For empty \(X\) take empty \(K\). All five axioms hold.

The classical Pontryagin compactum \(\Pi_p\) has covering dimension two and \(\dim_{\mathbb F_p}\Pi_p=2\), \(\dim_{\mathbb F_q}\Pi_p=1\) for other primes \(q\) ([Dranishnikov, Example 1.9](https://arxiv.org/pdf/math/0501523#page=5)). Thus \(D(\Pi_{p_i})=2-\delta_i\) for \(i\ge1\). In particular one and the same function has a nondiscrete range. For any integer \(k\ge1\), field-coefficient product additivity on compacta ([Dranishnikov, Proposition 3.3](https://arxiv.org/pdf/math/0501523#page=11)) yields
\[
D(\Pi_{p_i}\times[0,1]^{k-1})=k+1-\delta_i.
\]
These values are dense in \((k,k+1)\), and for fixed \(k\) all these compacta embed into the same \(\mathbb R^{k+4}\).

For \(t\in(k,k+1)\), pick indices \(i_j\) whose corresponding values are at most \(t\) and have supremum \(t\). Place compact copies \(C_j\) of \(\Pi_{p_{i_j}}\times[0,1]^{k-1}\) into closed balls with centers \(2^{-j}e_1\) and radii \(2^{-j-3}\) in \(\mathbb R^{k+4}\). The balls are disjoint, avoid zero, and tend to zero in diameter and distance. Their compact copies with the origin, \(K_t=\{0\}\cup\bigcup_j C_j\), form a compact space (every sequence has a subsequence in finitely many compact copies or converging to zero). The sets \(C_j\) and the singleton are closed therein. The countable closed sum equality gives
\[
D(K_t)=\sup\bigl(\{0\}\cup\{k+1-\delta_{i_j}:j\ge1\}\bigr)=t.
\]
The remaining values \(-1,0,1,2,\ldots\) occur on the empty set, point and cubes. Hayashi's bound excludes every other real value. ∎

**Scope and prior work.** This is the entire Question 1 on \(\mathcal E\), not merely a construction on the locally compact subcategory or a function with a single isolated noninteger value. The original paper's Example 1 works on the restricted locally compact subcategory and its Remark 3 rules out extending that particular function. Shvedov's simultaneous compactification, the Pontryagin compacta and cohomological product additivity are credited classical tools. The maximal range is a strengthening of the single original question, not a second result count. No fixed ambient Euclidean dimension, infinite-dimensional space, or pointwise maximality of \(D\) is asserted.

**AI Usage and AI Reviewers.** OpenAI Dot developed the construction and proof under Alexey Kravatskiy's direction. A separate OpenAI Dot researcher independently verified the mathematical proof, the exact source and scoped priority. This does not constitute a formal verification or absolute firstness claim.


## Related Work

The preceding proof credits the exact primary source and the classical ingredients; the contribution concerns the precisely stated original question and scope above.
