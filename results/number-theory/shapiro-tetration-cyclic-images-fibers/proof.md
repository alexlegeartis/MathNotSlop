# Exact images and fiber counts of modular tetration (2007)

We determine the cyclic-part image and every fiber size of modular iterated exponentiation at arbitrary modulus and height, answering Problems 6.4 and 6.5 of Shapiro and Shapiro. The image shrinks from height one to height three and stabilizes thereafter. In fact the normalized distribution over the eventual period is already independent of height for every height at least three.

Write $E_1(x)=x$, and let $L_t(k)$ denote the minimal eventual period, determined in the source  by $$L_t(k)=\operatorname{lcm}\bigl(k,\lambda(k),\ldots,\lambda^{t-1}(k)\bigr),$$ where $\lambda$ is Carmichael’s function. We use its prime-power identity $L_t(p^e)=\operatorname{lcm}(p^e,L_{t-1}(p-1))$ for $t\ge2$. Throughout all solution counts concern the cyclic part, as specified by Problem 6.4.

<div class="theorem">

At height $t=1$ all residues occur. At $t\ge2$, the residue $a\bmod k$ occurs precisely when:

1.  For every $p^e\Vert k$, $a$ is either zero modulo $p^e$ or a unit modulo $p^e$.

2.  Let $S$ be the set of zero-target primes. At each unit-target prime $p$, $$\operatorname{ord}_p(a)\mid(p-1)/d_p^{(t)},\qquad
     d_p^{(2)}=\prod_{\substack{q\in S\\q\mid p-1}}q,\quad
     d_p^{(\ge3)}=\prod_{\substack{q\in S\\q\mid p-1}}q^{v_q(p-1)} .$$

In particular the cyclic images form a decreasing sequence, constant from height three.

</div>

<div class="theorem">

For $t\ge2$ put $M=L_t(k)=\prod_p p^{b_p}$, $e_p=v_p(k)$. If the first condition of Theorem 1 fails, $N_t(a)=0$. Otherwise sum over all valuations $v=(v_p)_{p\mid M}$, $0\le v_p\le b_p$, such that unit-target primes have $v_p=0$ and zero-target primes have $v_p>0$. For every unit-target prime set $$d_p(v)=
 \begin{cases}
 \displaystyle\prod_{q\mid p-1}q^{\min(v_q,v_q(p-1))},&t=2,\\
 \displaystyle\prod_{q\mid p-1}q^{v_q(p-1)1_{\{v_q>0\}}},&t\ge3.
 \end{cases}$$ Here $v_q(p-1)$ denotes the ordinary valuation of the integer $p-1$. Then $N_t(a)=\sum_v\prod_{p\mid M}C_p(v)$ with $$C_p(v)=
 \begin{cases}
 p^{b_p-e_p}d_p(v)1_{\{a^{(p-1)/d_p(v)}\equiv1\bmod p\}},
       &e_p>0,\ p\nmid a,\\
 p^{b_p-v_p}-p^{b_p-v_p-1},&\text{otherwise},\ v_p<b_p,\\
 1,&\text{otherwise},\ v_p=b_p.
 \end{cases}$$ The normalized count $N_t(a)/L_t(k)$ is independent of $t\ge3$.

</div>

# Proof of the counting formula

Take representatives $x$ sufficiently large in their classes modulo $M$. If $p\mid x$, then $v_p(E_t(x))=v_p(x)E_{t-1}(x)$ is arbitrarily large; if $p\nmid x$, the output is a unit. This establishes the first condition, and at a unit-target prime $p$, the gcd of $E_{t-1}(x)$ and $p-1$ is precisely $d_p(v)$ by the same reasoning (for $t=2$, the exponent is simply $x$).

Fix a valuation pattern and process the primes of $M$ in increasing order. For primes absent from $k$ and zero-target primes, the number of choices of residue modulo $p^{b_p}$ is exactly the indicated elementary valuation count. At a unit-target prime $p$, all earlier residues determine $E_{t-1}(x)\bmod(p-1)$ by its known period $L_{t-1}(p-1)$, which divides $M$ and has smaller prime factors than $p$. Writing $c$ for that exponent residue, the cyclic group modulo $p$ has exactly $\gcd(c,p-1)=d_p(v)$ solutions to $x^c=a$ if $a^{(p-1)/d_p(v)}=1$, none otherwise.

Every solution lifts uniquely to each higher power of $p$. Indeed, take large representatives $x,y$ with identical lower-prime residues of $M$, $p\nmid x$, and $y=x+p^s h$, $s\ge1$. For $j\le t-1$, the known periods imply congruence of $E_j(x),E_j(y)$ modulo $p-1$. By induction they also agree modulo $p^s$, starting with $j=1$. Therefore the exponent difference at the next step is divisible by $(p-1)p^s=\varphi(p^{s+1})$; using the binomial theorem gives $$E_j(y)-E_j(x)\equiv p^s h\,E_{j-1}(x)
 x^{E_{j-1}(x)-1}\pmod{p^{s+1}}$$ for $j\ge2$. The coefficient multiplying $p^s h$ is a unit. Each lifting digit has exactly one value solving the next congruence, including when $p=2$. By the prime-power period identity, larger primes do not affect these congruences. There are $p^{b_p-e_p}$ free extensions after the final target digit. Multiplication over primes and summation over admissible valuations gives the formula.

# Image and stabilization

For existence, choose $v_q=1$ at zero-target primes and zero at all others. This minimizes every $d_p(v)$ simultaneously, giving the values in Theorem 1. Any other pattern gives multiples of these minima; the order condition for the minimal pattern is therefore necessary and sufficient. The image inclusions follow from divisibility. For $k=10$ the residue 4 occurs in the height-two cycle but not the height-three cycle: the zero-target prime 2 consumes only a factor 2 of $5-1$ at height two, but consumes 4 from height three.

Divide the count formula by $M$. For $t\ge3$, the unit-target contribution becomes $d_p(v)/p^{e_p}$ times its indicator, depending only on whether each lower-prime valuation is positive. For all other primes, summing over positive valuations gives probability $1/p$, and valuation zero has probability $1-1/p$. Extra primes not dividing $k$ or any $p-1$ for $p\mid k$ sum out. These values and all conditions are independent of height, proving the stronger distributional stabilization. The modulus one follows with empty products.

# Related work and scope

Shapiro and Shapiro  already determined the periods and unit surjectivity, and provided the height-two unit fiber count for odd prime powers. Prime-power self-power congruence lifting, as studied by [Holden, Richardson and Robinson](https://arxiv.org/abs/1609.06696), is related to our unit lifting step. The new contribution is the valuation-pattern enumeration for arbitrary composite modulus, the exact image criterion, and stabilization of the full cyclic distribution. We make no statement about a fixed base stabilizing at height three, or about exceptional transient residues outside the eventual cycle. A current literature and catalogue check identified no exact earlier solution of these two cyclic-part questions.

## AI Usage

OpenAI Dot derived the triangular prime-wise counting formula, valuation constraints and unique-lifting argument, verified the formulas on 26,183 small examples, and drafted the proof.

## AI Reviewers

Independent OpenAI Dot review verified the original cyclic-part problem, the period identities, digit lifting and height-three distributional stabilization.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
