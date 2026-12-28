# Prefix stability and counterexamples for partial complements (2004)

Alexey Kravatskiy

## Abstract

Kimberling and Brown posed four numbered assertions about the first partial complement of a strictly increasing integer sequence. We prove the first assertion by comparing ranks in their ordered array and give explicit counterexamples to the other three. The separate convergence conjecture is not addressed.

## The question

Let \(\mathcal R\) be the set of strictly increasing infinite sequences \(r=(r(0),r(1),\ldots)\) of positive integers, with \(r(0)=1\) and infinite complement. Write \(C_r(j)\), \(j\ge1\), for the \(j\)-th smallest integer outside the range of \(r\). The first partial complement \(tr\) is defined by
\[
(tr)(0)=1,\qquad (tr)(j+1)=C_r((tr)(j)).
\]
For \(\theta>0\), order the pairs \((h,k)\in\mathbb Z_{\ge0}^2\) by increasing \(h+k\theta\), breaking ties by increasing \(k\), and count ranks starting at one. Define \(r_\theta(i)\) to be the rank of \((0,i)\). By Kimberling and Brown's rank-array construction and Corollary 1.1, the rank of \((j,0)\) is \((tr_\theta)(j)\).

The following paraphrases the four conjectures of [Kimberling and Brown (2004), p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=20). Fix relatively prime positive integers \(c,d\), put \(\theta=c/d\), take \(n\ge1\), and suppose that \(r(i)=r_\theta(i)\) for \(0\le i\le n\). Set \(m=\lfloor(n+1)\theta\rfloor\).

1. Conjecture 5.1: if \(r(n+1)\ge r_\theta(n+1)\), then \((tr)(i)=(tr_\theta)(i)\) for \(0\le i\le m\).
2. Conjecture 5.2: if \(r(n+1)\le r_\theta(n+1)-2\), then \((tr)(n+1)=(tr_\theta)(n+1)-1\).
3. Conjecture 5.3: if \(r(n+1)=r_\theta(n+1)-1\), then \((tr)(n+1)=(tr_\theta)(n+1)\).
4. Conjecture 5.4: if \(z\in\mathcal R\) agrees with \(tr_\theta\) at indices \(0,\ldots,m\) and \(z(i+1)-z(i)\ge z(i)-z(i-1)\) for \(i\ge m\) for which the differences are defined, then \((tz)(i)=r_\theta(i)\) for \(0\le i\le n+1\).

**Theorem.** Conjecture 5.1 is true. Conjectures 5.2, 5.3 and 5.4 are false as printed.

## Proof and counterexamples

**Conjecture 5.1.** Let \(B=r_\theta(n+1)\). For \(0\le j\le m\), the weight of \((j,0)\) is at most that of \((0,n+1)\). In the equality case the former precedes the latter by the tie rule, since \(n+1>0\). Thus \((tr_\theta)(j)<B\).

The hypotheses imply that the ranges of \(r\) and \(r_\theta\) have exactly the same intersection with \(\{1,\ldots,B-1\}\). Consequently their complement enumerations agree at every index whose \(C_{r_\theta}\)-value is below \(B\). Both partial complements start at 1. If \((tr)(j)=(tr_\theta)(j)\) and \(j<m\), the next \(tr_\theta\)-term is below \(B\), so
\[
\begin{aligned}
(tr)(j+1)&=C_r((tr_\theta)(j))\\
&=C_{r_\theta}((tr_\theta)(j))\\
&=(tr_\theta)(j+1).
\end{aligned}
\]
Induction proves the assertion, also covering \(m=0\).

**Conjecture 5.2.** Take \(\theta=1\), \(n=1\). Directly from the rank rule, \(r_1=(1,3,6,10,\ldots)\). Its complement starts \(2,4,\ldots\), so \((tr_1)(2)=4\). Choose \(r=(1,3,4,6,8,10,\ldots)\), with all even integers at least 4 after the first two terms. It has infinite complement, matches \(r_1\) through index 1, and \(r(2)=4=r_1(2)-2\). Its complement starts \(2,5,\ldots\). Therefore \((tr)(2)=5\ne 3=(tr_1)(2)-1\).

**Conjecture 5.3.** Take \(\theta=1/2\), \(n=1\), so that \(r_{1/2}=(1,2,4,6,9,12,\ldots)\), as follows by counting pairs in the prescribed rank order. Choose \(r=(1,2,3,6,9,12,\ldots)\), with all positive multiples of 3 after the first two terms. This matches through index 1 and \(r(2)=3=r_{1/2}(2)-1\). The complement of \(r\) starts \(4,5,7,8,\ldots\), so \((tr)(2)=8\). The complement of \(r_{1/2}\) starts \(3,5,7,\ldots\), so \((tr_{1/2})(2)=7\). These values are unequal.

**Conjecture 5.4.** Take \(\theta=1\), \(n=1\), and put \(\rho=(1,3,7,9,11,\ldots)\), with all odd integers at least 7 after the first two terms. Let \(z=t\rho\). The complement of \(\rho\) starts \(2,4,5,6,8,10,\ldots\), which gives \(z=(1,2,4,6,10,\ldots)\). In particular \(z\) agrees with \(tr_1\) through index \(m=2\). The strictly increasing integer map \(C_\rho\) satisfies \(C_\rho(b)-C_\rho(a)\ge b-a\) for \(b>a\); hence
\[
\begin{aligned}
z(i+1)-z(i)
&=C_\rho(z(i))-C_\rho(z(i-1))\\
&\ge z(i)-z(i-1)\qquad(i\ge1).
\end{aligned}
\]
Thus the required gap monotonicity holds. The sequence \(z\) has infinite complement: all terms from index 2 onwards are even, since \(C_\rho(j)\) is even for \(j\ge4\). The complement of \(z\) starts \(3,5,7,\ldots\), so \((tz)(2)=7\ne r_1(2)=6\).

## Related Work

The rank identification used for Conjecture 5.1 and the observation that matching finite prefixes of a sequence fixes an initial portion of its complement are already in the original paper (Corollary 1.1 and Lemma 5.1). We apply them to the precise cutoff in the conjecture. The later work of Kimberling on interspersions associated with fractions, and of Amini and Jahangiri on doubly fractal sequences, addresses different constructions. No direct earlier answer to these four numbered assertions was located in the inspected literature, including searches for 2025–2026 work. Jared Hewitt's cited 2010 thesis, *An Analysis of the Distribution of Numbers of the Form \(\alpha^x\beta^y\)*, was not accessible for full-text inspection; this is not an exhaustive assertion of novelty.

The four numbered assertions are treated together as one short result. Equations (51) and (53) in the original paper are interpreted literally at index \(n+1\); no conjecture about a possible intended correction is asserted. The convergence of the iterates \(t^{2j}r\), posed separately as Conjecture 5.5, remains outside this note.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the mathematical argument and printed statements and supplied stronger counterexamples for Conjectures 5.2 and 5.4. No human or Lean verification is claimed.

## References

- Clark Kimberling and John E. Brown. Partial Complements and Transposable Dispersions. *Journal of Integer Sequences*, 7 (2004), Article 04.1.6. [Journal](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.html).
- Clark Kimberling. Interspersions and Fractal Sequences Associated with Fractions \(c^j/d^k\). *Journal of Integer Sequences*, 10 (2007), Article 07.5.1. [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling3/kimberling602.pdf).
- Matin Amini and Majid Jahangiri. A Novel Proof for Kimberling's Conjecture on Doubly Fractal Sequences. Preprint (2016). [arXiv:1612.09481](https://arxiv.org/abs/1612.09481).
- Jared Hewitt. An Analysis of the Distribution of Numbers of the Form \(\alpha^x\beta^y\). Thesis (2010). [Repository record](https://knowledge.library.iup.edu/etd/1010).
