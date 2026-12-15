# Failure of Entropy-Rate Concavity for Determinantal Processes on Abelian Groups

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We give a counterexample to the entropy-rate conjecture in Section 13 of Lyons (2003) on every countably infinite discrete abelian group containing an element of order five. The finite input is the circulant counterexample of Sra's Count ex Machina archive. Repeating its five-site determinantal law independently on cosets gives the exact dynamical entropy per site. This argument does not address the integer-lattice conjecture in Lyons (2014).

## 1. The entropy-rate question

Let $\Gamma$ be a countably infinite discrete abelian group, and give its dual $\widehat\Gamma$ normalized Haar measure. A measurable $f:\widehat\Gamma\to[0,1]$ defines a translation-invariant positive contraction $K_f$ on $\ell^2(\Gamma)$ by Fourier multiplication. Write $\mathbb P^f$ for the law of a random subset $X$ with

$$
\mathbb P^f(A\subseteq X)=\det K_f[A,A]\qquad(A\subseteq\Gamma\text{ finite}).
$$

Let $h(f)$ denote the Kolmogorov–Sinai entropy of the $\Gamma$-shift with this law, using natural logarithms. Lyons [1, Section 13, second question] conjectured that $h((f+g)/2)\ge (h(f)+h(g))/2$.

**Theorem 1.** If $\Gamma$ contains an element of order five, there are continuous symbols $f_+,f_-$ with values in $[9/10000,9991/10000]$ for which

$$
\frac{h(f_+)+h(f_-)}{2}-h\!\left(\frac{f_++f_-}{2}\right)
 >\frac1{25\,000\,000\,000}.
$$

In particular the conjecture fails for $\Gamma=\mathbb Z\times(\mathbb Z/5\mathbb Z)$.

## 2. Independent copies on cosets

Let $C=\langle c\rangle$ have order five and write $\omega=e^{2\pi i/5}$. Given $\lambda\in[0,1]^5$, define $f_\lambda(\chi)=\lambda_j$ when $\chi(c)=\omega^j$. The five level sets of the evaluation map are clopen, so $f_\lambda$ is continuous. Set

$$
F_{aj}=5^{-1/2}\omega^{aj}\quad(0\le a,j<5),\qquad
 K(\lambda)=F\operatorname{diag}(\lambda)F^* .
$$

Write $H(K)$ for the Shannon entropy of the full random subset of five sites with determinantal kernel $K$.

**Lemma 2.** For every $\lambda$, we have $h(f_\lambda)=H(K(\lambda))/5$.

*Proof.* Use the Fourier convention $K_f(x,y)=\int f(\chi)\chi(x-y)\,d\chi$. By the finite Fourier inversion formula on the fifth roots of unity, $f_\lambda$ is a linear combination of the functions $\chi\mapsto\chi(ac)$ for $0\le a<5$. Character orthogonality therefore gives

$$
K_{f_\lambda}(x,y)=
 \begin{cases}
 \frac15\sum_{j=0}^4\lambda_j\omega^{(a-b)j},
   & x=u+ac,\ y=u+bc,\\
 0,&x-y\notin C.
 \end{cases}
$$

Thus each coset has kernel $K(\lambda)$ and distinct cosets are independent: every finite inclusion determinant factors over cosets, which determines the joint law by inclusion-exclusion.

Let $\pi:\Gamma\to\Gamma/C$ be the quotient map. For a Følner sequence $B_n$ in the abelian quotient, $D_n=\pi^{-1}(B_n)$ is Følner in $\Gamma$: both the size and each translated symmetric difference are multiplied by five. In the product example take $D_n=[-n,n]\times C$, with integer first coordinate. Independence gives the exact ratio

$$
\frac{H(X\cap D_n)}{|D_n|}
 =\frac{|B_n|H(K(\lambda))}{5|B_n|}.
$$

Its limit computes the shift entropy since the coordinate partition is generating. Indeed, any finite partition can be approximated in conditional entropy to within $\epsilon$ by a partition read on finitely many coordinates $J$. Joining its translates over $D_n$ costs at most $H(X\cap(D_n+J))+\epsilon|D_n|$, and the extra sites contribute at most $o(|D_n|)$ by the Følner property. The coordinate partition itself attains the stated rate. □

## 3. The finite input and its scope

*Proof of Theorem 1.* Take exactly the spectra in Sra [3, Theorem 2]:

$$
\lambda_+=\frac{(11,9,9991,9990,9989)}{10000},\qquad
 \lambda_-=\frac{(9,11,9989,9990,9991)}{10000}.
$$

For $\lambda_0=(\lambda_++\lambda_-)/2$ the cited theorem gives

$$
H(K(\lambda_+))=H(K(\lambda_-))
 > H(K(\lambda_0))+\frac1{5\,000\,000\,000}.
$$

Set $f_\pm=f_{\lambda_\pm}$. Since $(f_++f_-)/2=f_{\lambda_0}$, Lemma 2 divides this gap by five. □

The finite counterexample and its certified gap are entirely due to Sra's archive, which credits GPT Astra (Pro) with finding the witness and OpenAI Codex with formalizing and auditing it. Remark 4 of [3] confines that result to finite exact-set entropy. The coset construction above passes from that result to an infinite action. The later Conjecture 5.3 in [2, Section 5.1] concerns $\mathbb Z^d$ specifically. Those groups have no subgroup of order five.

**AI usage.** OpenAI Dot supplied the coset argument and drafted this note.

## References

1. R. Lyons. [Determinantal probability measures](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=45). Publ. Math. IHES 98 (2003), 167–212, Section 13.

2. R. Lyons. [Determinantal probability: basic properties and conjectures](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf#page=21). Proc. ICM 2014, vol. IV, 137–161, p. 157, Conjecture 5.3.

3. S. Sra. [Commuting counterexamples to determinantal entropy concavity](https://suvrit.github.io/notes/countexes/lyons-dpp-entropy-concavity.pdf). Count ex Machina, 30 October 2026, Theorem 2 and Remark 4.
