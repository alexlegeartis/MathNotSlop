# Density of Lucas quotient sets at the prime 2 (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For a nondegenerate Lucas sequence with both recurrence coefficients even, its quotient set is dense in the field of $2$-adic numbers precisely when the characteristic roots have equal $2$-adic valuations. Equivalently, if the coefficients of the recurrence are $r,s$, density holds when $2v_2(r)\ge v_2(s)$. A uniform relative approximation of powers close to one proves the positive density direction at the prime $2$, completing the remaining case of the question of Garcia et al. The negative direction and the odd-prime cases follow from earlier results of Ballot and Kumar.

## The question

Let $r,s$ be nonzero integers with $r^2\notin\{-s,-2s,-3s,-4s\}$, and define

$$
u_0=0,\qquad u_1=1,\qquad
u_{n+2}=r u_{n+1}+s u_n\quad(n\ge0).
$$

For a set of nonzero integers $A$, write $R(A)=\{a/a':a,a'\in A\}$. For $A=\{u_n:n\ge1\}$, Garcia, Hong, Luca, Pinsker, Schechter, and Starr prove that $R(A)$ is dense in $\mathbb Q_p$ if $p\nmid s$, and is not dense if $p\mid s$ but $p\nmid r$. They leave open the general classification when $p\mid r$ and $p\mid s$ ([2016 preprint, §5, p. 12](https://arxiv.org/pdf/1607.07951v1#page=12); [2017 journal version, p. 176](https://acstarr.com/Publications/pQS.pdf#page=14), with Carlo Sanna).

> Consequently, we are unable at this time to completely characterize when $R(A)$ is dense in $\mathbb Q_p$ if $p\mid s$ and $p\mid r$.

Ballot's valuation theorem gives the negative direction below; Kumar's later description of consecutive quotient sets implies the positive direction at odd primes. The remaining case is the prime $2$.

### Theorem

Assume $2\mid r$ and $2\mid s$, with the hypotheses above. Then

$$
R(A)\text{ is dense in }\mathbb Q_2
\quad\Longleftrightarrow\quad
2v_2(r)\ge v_2(s).
$$

## Proof

Let $K$ be the splitting field over $\mathbb Q_2$ of $X^2-rX-s$, and extend $v_2$ to $K$ by the normalization $v(2)=1$. Write $\mathcal O_K$ for the valuation ring. The two roots $\alpha,\beta$ are integral, distinct, and nonzero, and

$$
\alpha+\beta=r,\qquad \alpha\beta=-s,\qquad
u_n=\frac{\alpha^n-\beta^n}{\alpha-\beta}.
\tag{1}
$$

The last identity follows by checking the two initial values and the recurrence. The restrictions on $r,s$ are the original nondegeneracy conditions: $\alpha/\beta$ is not a root of unity. Indeed the quotient belongs to a number field of degree at most two, so its root-of-unity order could only be $1,2,3,4,6$, which in turn would force $r^2=-4s$, $r=0$, $r^2=-s$, $r^2=-2s$, or $r^2=-3s$. This is excluded. In particular, every $u_n$ for $n\ge1$ is nonzero.

Put $a=v_2(r)$ and $b=v_2(s)$. The root-valuation dichotomy is recorded in the epilogue of [Ballot (2019), p. 274](https://www.fq.math.ca/Papers/57-3/ballot06162019.pdf#page=10): if the roots have different valuations, their minimum equals $a$ and their sum is $b>2a$; otherwise both valuations equal $b/2$, so $2a\ge b$. Conversely, these two alternatives exhaust the possibilities, since the valuation of the sum of two terms of different valuations is their minimum.

If $b>2a$, label the roots so $v(\beta)=a<v(\alpha)$. Formula (1) immediately gives $v_2(u_n)=a(n-1)$, also [Ballot, Theorem 2.1](https://www.fq.math.ca/Papers/57-3/ballot06162019.pdf#page=4). Since $a\ge1$, the only quotient of valuation zero is $1$, obtained when the two indices are equal. The open ball $3+4\mathbb Z_2$ in the unit group is therefore missed, so $R(A)$ is not dense.

Assume $b\le 2a$. Both root valuations are $c=b/2>0$. For any integer $M\ge1$, the elements $\alpha^2/2^b$ and $\beta^2/2^b$ are units of $\mathcal O_K$. Their images in the finite group $(\mathcal O_K/2^{M+1}\mathcal O_K)^\times$ have finite orders. Choose an arbitrarily large even integer $T$ so that, with $d=cT\in\mathbb N$,

$$
U=\frac{\alpha^T}{2^d},\qquad V=\frac{\beta^T}{2^d}
\quad\text{belong to }1+2^{M+1}\mathcal O_K.
$$

For example, take $T$ to be any even common multiple of twice the two orders. Put $w=U/V-1$. It is a nonzero element of $2^{M+1}\mathcal O_K$. For every positive integer $n$, the binomial theorem gives

$$
\frac{(1+w)^n-1}{nw}
=1+\sum_{j=2}^n\binom{n-1}{j-1}\frac{w^{j-1}}{j}
\ \in\ 1+2^M\mathcal O_K.
\tag{2}
$$

In fact each summand has valuation at least $(j-1)(M+1)-v_2(j)\ge M$, since $v_2(j)\le j-1$. The estimate is uniform in $n$, even when $n$ is a multiple of a high power of $2$.

Since $V^n\in1+2^{M+1}\mathcal O_K$, formula (1) and (2) show that

$$
u_{Tn}=\frac{2^{dn}nw}{\alpha-\beta}\,E_n,
\qquad E_n\in1+2^M\mathcal O_K.
$$

For positive $n,m$, dividing cancels the constant and gives

$$
\frac{u_{Tn}}{u_{Tm}}
=2^{d(n-m)}\frac{n}{m}\frac{E_n}{E_m}.
\tag{3}
$$

The last factor belongs to $1+2^M\mathcal O_K$. It is rational, by solving (3) for $E_n/E_m$, and hence belongs to $1+2^M\mathbb Z_2$.

Now let $x=2^kz\in\mathbb Q_2^\times$ with $k\in\mathbb Z$ and $z\in\mathbb Z_2^\times$. Increase $T$ among the admissible even multiples until $d+k\ge M$. Choose a positive integer $q\equiv z\pmod{2^M}$. Set $n=2^{d+k}q$ and $m=n+1$. Because $n\equiv0\pmod{2^M}$, (3) yields

$$
2^{-k}\frac{u_{Tn}}{u_{T(n+1)}}
=\frac{q}{1+n}\frac{E_n}{E_{n+1}}
\equiv z\pmod{2^M}.
$$

Thus the quotient belongs to $x+2^{k+M}\mathbb Z_2$. This applies to every nonzero $x$ and every $M\ge1$; the closure also contains zero. This proves density.

## Relation to earlier results

The powered-subsequence identity underlying (3) is classical; see Ballot's equation (5), p. 268, and the geometric-sum congruence in the proof of Garcia et al., Theorem 5.2, p. 173. The original positive common-divisor example at $p=5$ and negative example at $p=3$ appear on pp. 175–176. The argument here uses a relative congruence uniform in the numerator index and compensates for the growth of the common root valuation by choosing consecutive indices in a sufficiently sparse subsequence.

For clarity, the odd-prime cases are already implied by [Kumar, Theorems 2.2(2) and 2.5(2)](https://arxiv.org/pdf/2406.05890#page=4), whose statements assume $p\ge3$. When the two roots have the same positive valuation, take a sufficiently large even step $T$ so that its root powers have common integer valuation $d$ and their ratio is congruent to $1$ modulo $p\mathcal O_K$. The coefficients of the subsequence $(u_{Tn})$ in Binet's formula are negatives of each other. The target ratio $1$ is in the closure of the powers of the root ratio, whose residue order is one. The cited theorems therefore identify the closure of the consecutive ratios of this subsequence with the complement of

$$
\frac{\alpha^T+\beta^T}{2}+p^{d+1}\mathbb Z_p.
$$

For odd $p$ this ball is contained in $p^d\mathbb Z_p$. As $d$ can be made arbitrarily large, the complement contains $x^{-1}$ for any fixed $x\ne0$ when $T$ is sufficiently large. Reciprocation gives density of the original quotient set. This antecedent does not cover $p=2$. We prove only the remaining prime-$2$ case above, and make no claim about the companion Lucas sequence, repeated roots, root-of-unity ratios, or arbitrary initial values.

## AI Usage

OpenAI Dot identified the problem, developed the proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent checked the source statement, the proof, and relevant literature.
