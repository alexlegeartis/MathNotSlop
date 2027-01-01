# Almost-all integrality of multinomial Lucas–Catalan numbers (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

## Abstract

We prove a power-saving bound on the number of nonintegral multinomial Lucas–Catalan numbers for each fixed order and each $\Delta$-regular Lucas sequence, giving an alternative weighted-digit proof of Cera Da Conceição’s 2023 conjecture. The conjecture and a stronger power-saving theorem had already been proved and formalized in the formal-math-studies project on 20 December 2026, before the first version of this note.

Let $P,Q\in\mathbb Z\setminus\{0\}$ be coprime. The Lucas sequence is defined by
$U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}-Q U_n$. Assume $U_n\ne0$ for $n\ge1$ and
$\Delta=P^2-4Q\ne0$. Following Cera Da Conceição [Cera Da Conceição (2023), §4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf), this is a $\Delta$-regular sequence. Write
$n!_U=\prod_{i=1}^nU_i$, with $0!_U=1$. For a positive integer $l$, set

$$
 M_l(n)=\frac{((l+1)n)!_U}{(n!_U)^{l+1}},\qquad
 C_{U,l}(n)=\frac{M_l(n)}{U_{n+1}^l}.
$$

> Does $C_{U,l}(n)$ belong to $\mathbb Z$ for almost all positive integers $n$, for every fixed $l\ge1$ and every $\Delta$-regular Lucas sequence $U$?
>
> Cera Da Conceição (2023), [Conjecture 28, p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25), paraphrased.

A complete density proof appears in the current text of [trureturing issue 19837](https://github.com/the-omega-institute/trureturing/issues/19837); the 20 December 2026 study [formal-math-studies (2026), Theorem 1](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/writeup/main.md) proves a stronger simultaneous power-saving result and provides its Lean formalization. Both precede this note. We give an alternative proof based on exact, elementary digit weights.

**Theorem.** For every fixed $\Delta$-regular $U$ and $l\ge1$, there exist $c>0$ and
$\eta>0$ such that, for all sufficiently large real $x$,

$$
 \#\{n\in\mathbb Z:1\le n\le x,\ C_{U,l}(n)\notin\mathbb Z\}
 \le c x^{1-\eta}.
$$

In particular the set where $C_{U,l}(n)$ is integral has natural density one.

**Proof.** A fixed finite set of primes can obstruct integrality. At each such prime, large digits supply numerator valuation; a weighted count bounds the exceptions with too few large digits.

Fix a prime $p$. If $p\mid Q$, regularity implies that $p$ divides no positive-index
term of $U$ [Cera Da Conceição (2023), §4, p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf). Its valuation in $C_{U,l}(n)$ is zero. Otherwise the
rank of appearance $\rho$ exists and is at least two, since $U_1=1$. By [Cera Da Conceição (2023), Proposition 13(2)–(3), pp. 12–13](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf),

$$
 p\mid U_s\ \Longleftrightarrow\ \rho\mid s,\qquad
 v_p(U_{\rho t})=A+v_p(t)+\delta\mathbf1_{p\mid t}\quad(t\ge1),
 \qquad A=v_p(U_\rho).
$$

Here $\delta\ge0$, with a possible extra term only for $p=2$ and odd $P$. Then $Q$ is odd because $p\nmid Q$, and $(P^2-3Q)/2$ is a nonzero integer (if $P^2=3Q$, coprimality fails). Its valuation is nonnegative. The formula applies by regularity and $p\nmid Q$; the condition $v_p(t)>0$ in Proposition 13 is equivalent to $p\mid t$.
Although [Cera Da Conceição (2023), p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf) takes $P>0$ without loss of generality, the sign
identity $U_n(-P,Q)=(-1)^{n-1}U_n(P,Q)$ stated there preserves all ranks
and valuations, so negative $P$ is included.

Summing the formula over the multiples of $\rho$ in $[1,s]$ yields

$$
 v_p(s!_U)=A\lfloor s/\rho\rfloor+
 v_p(\lfloor s/\rho\rfloor!)+\delta\lfloor s/(\rho p)\rfloor.
$$

Define the nonnegative integer

$$
 F_r(n)=\lfloor(l+1)n/r\rfloor-(l+1)\lfloor n/r\rfloor
       =\lfloor(l+1)(n\bmod r)/r\rfloor
 \quad(r\ge1).
$$

Legendre's factorial formula $v_p(m!)=\sum_{j\ge1}\lfloor m/p^j\rfloor$ now gives

$$
 v_p(M_l(n))=AF_\rho(n)+\sum_{j\ge1}F_{\rho p^j}(n)
                 +\delta F_{\rho p}(n). \tag{1}
$$

The sum has only finitely many nonzero terms, and each summand is nonnegative.

If $\rho\nmid n+1$, there is no denominator contribution at $p$. If
$\rho\mid n+1$, put $t=(n+1)/\rho$ and $s=v_p(t)$. When $\rho>l$, every
$r=\rho p^j$ for $0\le j\le s$ divides $n+1$ and satisfies $r\ge l+1$.
Thus $n\bmod r=r-1$ and $F_r(n)=l$. In (1) the contribution of
$AF_\rho$, the first $s$ terms, and the extra $\delta$ term if $s>0$
is $l(A+s+\delta\mathbf1_{s>0})$, exactly the denominator valuation.
Consequently no such prime obstructs integrality. This also recovers
[Cera Da Conceição (2023), Theorem 19, p. 17](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf). All obstructing primes are therefore contained in
the finite set $S$ of prime divisors of

$$
 N_U=\prod_{r=1}^l |U_r|>0.
$$

Indeed an appearing prime of rank at most $l$ divides one of these terms.
If $S$ is empty, the subsequent union is empty.

For an appearing prime $p\in S$ of rank $\rho\le l$, let
$q=\lfloor n/\rho\rfloor$. For integers $M\ge0$, let $H_M(q)$ count the
digits at least $\lceil p/2\rceil$ among the $M$ least significant base-$p$
digits of $q$, padding with zeros if necessary. If digit $j-1$ is large,
then

$$
 \frac{n\bmod (\rho p^j)}{\rho p^j}
 =\frac{q\bmod p^j+(n\bmod\rho)/\rho}{p^j}\ge\frac12.
$$

Hence $F_{\rho p^j}(n)\ge1$, since $l+1\ge2$. Equation (1) gives
$v_p(M_l(n))\ge H_M(q)$.

To bound the scarcity of residues with too few large digits, use a multiplicative weight. Assign a digit of
value below $\lceil p/2\rceil$ weight two and every other digit weight one.
Then the total weight of the residue $q\bmod p^M$ is $2^{M-H_M(q)}$.
Writing $b=\lceil p/2\rceil$, exactly $b$ digits have weight two, and

$$
 \sum_{0\le q<p^M}2^{M-H_M(q)}=(p+b)^M
                  \le (5p/3)^M. \tag{2}
$$

The equality follows by splitting a residue uniquely into its last digit and
the remaining $M-1$ digits. For the inequality, $b\le 2p/3$ for every
integer $p\ge2$ (in particular it includes $p=2,3$).

For $M=8j$, a residue with $H_M(q)\le j$ contributes at least $2^{7j}$
in (2). Denote the number of such residues by $D_j$. As
$2\cdot5^8\le3^8\cdot2^7$, it follows that

$$
 2^jD_j\le p^{8j}. \tag{3}
$$

In the variable $n$, the condition $H_{8j}(\lfloor n/\rho\rfloor)\le j$
is periodic with period $R=\rho p^{8j}$; in a full period each residue of
$q\bmod p^{8j}$ appears $\rho$ times. For an integer $X\ge1$, the
prefix $0\le n<X$ meets at most $\lfloor X/R\rfloor+1$ such blocks.
By (3),

$$
 2^j\#\{0\le n<X:H_{8j}(\lfloor n/\rho\rfloor)\le j\}
 \le (\lfloor X/R\rfloor+1)R\le X+R. \tag{4}
$$



Take an integer $k\ge A+\delta$ and put $j=2lk$. If
$\rho p^k\nmid n+1$, the rank valuation formula bounds
$v_p(U_{n+1})\le A+\delta+k\le2k$ (when the rank does not divide $n+1$,
the valuation is zero). If in addition $H_{8j}(\lfloor n/\rho\rfloor)>j$,
then the numerator valuation exceeds $j=2lk$, so the Catalan quotient has
nonnegative valuation. Thus the exceptional integers at $p$ lie in the
union of the shifted multiples of $\rho p^k$ and the set counted in (4).
The shifted multiples contribute at most $X/(\rho p^k)$ integers in
$[0,X)$. As $j\ge k$ and $p\ge2$, these two bounds together imply,
provided $p^{16lk}\le X$,

$$
 2^k\#\{0\le n<X:v_p(C_{U,l}(n))<0\}
 \le X+(X+\rho p^{16lk})\le(2+\rho)X. \tag{5}
$$

The choice $j=2lk$ absorbs both the rank valuation constant and the
denominator exponent; the length $8j$ ensures the geometric saving in (3).

Finally choose a single scale for all primes in $S$. Set
$B=N_U+2$, $d=16lB>0$, and take an integer $K$ at least all $A+\delta$
for appearing primes of rank at most $l$ in $S$, with $K=0$ if there
are none. Every $p\in S$ is at most $B<2^B$, so
$p^{16lk}\le (2^d)^k$. For $k\ge K$ and $X\ge(2^d)^k$,
inequality (5) holds at each possibly obstructing prime. The remaining
primes have nonnegative valuations. A nonzero rational with nonnegative
valuation at every prime is an integer: otherwise its reduced denominator
has a prime factor not dividing its numerator. Summing (5) over $S$,
with $C=1+(2+l)|S|$, proves

$$
 2^k E(X)\le CX,\qquad
 E(X)=\#\{0\le n<X:C_{U,l}(n)\notin\mathbb Z\}. \tag{6}
$$

For $X\ge (2^d)^K$, choose $k=\lfloor\log_{2^d}X\rfloor$, so that
$(2^d)^k\le X<(2^d)^{k+1}$ and $k\ge K$.
Writing $\eta=1/d\in(0,1]$, we obtain $X^\eta<2^{k+1}$.
Equation (6) gives $E(X)\le2C X^{1-\eta}$.
For a positive integer $N$, the number of exceptions among $1,\ldots,N$
is bounded by $E(N+1)\le4C N^{1-\eta}$ for all sufficiently large $N$.
The term at $n=0$ is included harmlessly in the prefix count, since $U_1=1$ gives $C_{U,l}(0)=1$. For a real cutoff $x$ replace $N$ by $\lfloor x\rfloor$;
the exponent $1-\eta\ge0$ gives the same bound. Dividing by $N$
shows that the proportion of nonintegral terms tends to zero, and hence
that the proportion of integral terms tends to one. This gives the stated power saving and an alternative proof of Conjecture 28. □

## Related work

Ballot [Ballot (2018), Lemma 36 and Theorem 37, pp. 29–31](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf) proves zero-density valuation obstructions and density-one integrality for a two-part Lucasnomial divided by $U_{(a-1)n+k}$, a single factor. The source [Cera Da Conceição (2023), p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf) cites this precursor. Density one is not eventual integrality.

The current trureturing issue text [trureturing issue 19837](https://github.com/the-omega-institute/trureturing/issues/19837) (created 21 October 2026, updated 20 December) gives a complete density proof using small ranks and high-digit escape. Its [exact-arithmetic experiment](https://github.com/the-omega-institute/trureturing-experiments/tree/bd5fab907d784006c70c9aaf8f65019dbbda4cd3/docs/reports/cera-da-conceicao-2023-lucasnomial-catalan-conjecture-28) is dated 21 October; that does not date the current proof text. The experiment is not a proof certificate. The formal-math-studies note [formal-math-studies (2026), Theorem 1 and §§4–7](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/writeup/main.md) and [PR 29](https://github.com/richcfno1/formal-math-studies/pull/29) date to 20 December 2026, six days before our first version. The stronger theorem gives a power saving for regular $U$ (even $\Delta=0$), simultaneous orders $1\le l\le L$, and divisibility by fixed $m!_U$. Taking $L=l,m=0$ implies our bound. It contracts misses in prime-power rank chains; our digit weight gives an alternative proof, not a new resolution.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5631197a2b7357c57108c79e84dc8a7d5ec4dd88/results/number-theory/multinomial-lucas-catalan-density/lean) verifies the exact density and real-cutoff power saving. Its one explicit established input is the prime-rank valuation theorem [Cera Da Conceição (2023), §4 and Proposition 13(2)–(3)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf), with hypotheses checked above. All twelve modules were independently replayed; twenty-two axiom checks report only standard Lean axioms. The earlier formal-math-studies Lean project [formal-math-studies (2026)](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/writeup/main.md) already contains [the exact conjecture and simultaneous density](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/lean/CeraResult.lean#L74) and [the stronger power-saving theorem](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/lean/Saving.lean). Source and reported audit checked, not imported or replayed here; no first-formalization claim.

## AI Usage

OpenAI Dot developed the weighted-digit argument, checked the historical sources and prepared its matched formalization.

## AI Reviewers

Separate AI reviewers checked sources, proof and formal coverage, independently replaying all twelve modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/multinomial-lucas-catalan-density/note.pdf) used an exponential-moment count. The revision uses integer weights, records formal coverage and corrects historical attribution. The theorem is unchanged.

## References

- Joaquim Cera Da Conceição. [Multinomial Catalan numbers and Lucas analogues](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf). *Journal of Integer Sequences*, 26:Article 23.9.7, 2023. [arXiv:2410.04857v1](https://arxiv.org/abs/2410.04857v1).
- Christian Ballot. [Lucasnomial Fuss–Catalan numbers and related divisibility questions](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf). *Journal of Integer Sequences*, 21:Article 18.6.5, 2018.
- The Omega Institute (ElonSG). [Conjecture 28 of Cera Da Conceição](https://github.com/the-omega-institute/trureturing/issues/19837). trureturing issue 19837, 2026.
- [A power saving for nonintegral Lucas multinomial Catalan numbers](https://github.com/richcfno1/formal-math-studies/blob/f54f3848c7b429b990f7742e7a46260f62c0108b/studies/lucas-multinomial-catalan-density/writeup/main.md). formal-math-studies technical note, 2026.
