# Recognizing contracted proportionally modular numerical semigroups (2013)

Alexey Kravatskiy

Contracted proportionally modular numerical semigroups can be recognized by a finite rational interval test. Given the minimal positive generators and gaps, let $H$ be their maximum when the gap set is nonempty. Every representable semigroup has a defining inequality $ax\bmod b\le cx-d$ with $0\le a<b\le6H^2$, and recognition and construction require at most $O(H^4)$ rational comparisons and arithmetic operations on $O(\log H)$-bit inputs. This resolves the recognition question posed by Delgado, Garc\'ia-S\'anchez and Rosales in 2013 for arbitrary positive $c$ and nonnegative $d$.

## Problem
A numerical semigroup is an additive submonoid $S$ of the nonnegative integers $\mathbb N$ with finite complement. Delgado, Garc\'ia-S\'anchez and Rosales ([DGR](https://www.cim.pt/magazines/bulletin/7/article/65/pdf#page=2), \S2, p.~17) ask for an algorithm deciding whether


$$
S=P(a,b,c,d)\cup\{0\},\qquad
 P(a,b,c,d)=\{x\in\mathbb N: ax\bmod b\le cx-d\},
$$


where $a,d\ge0$, $b,c\ge1$ are integers and the remainder is least nonnegative. They explicitly distinguish the general contracted proportionally modular inequality from the earlier contracted modular case $c=1$.

## Result
**Theorem.** The existence of such a quadruple is decidable from the finite minimal set $A$ of positive generators of $S$. The algorithm returns a witness when one exists. If $S\ne\mathbb N$, set $G=\mathbb N\setminus S$, $H=\max(A\cup G)$. A witness may always be chosen with


$$
0\le a<b,\qquad 1\le b\le6H^2.
$$


Writing $F=\max G$ for the Frobenius number and $m=\min A$ for the multiplicity, we have $H\le F+m\le2F+1$. Given $A,G$, the recognition procedure uses $O(H^4)$ rational comparisons and arithmetic operations on $O(\log H)$-bit inputs.

**Proof.**
### Finite membership tests.

For all admissible parameters $T=P(a,b,c,d)\cup\{0\}$ is a numerical semigroup. All sufficiently large integers satisfy $cx-d\ge b-1$. For positive $x,y\in P$, remainder subadditivity gives


$$
a(x+y)\bmod b\le(ax\bmod b)+(ay\bmod b)
 \le c(x+y)-2d\le c(x+y)-d.
$$


Thus $T$ is closed under addition. Consequently


$$
T=S\quad\Longleftrightarrow\quad A\subseteq T,\quad G\cap T=\varnothing.
$$


The forward implication is immediate; for the reverse, addition of generators gives $S\subseteq T$, and excluding every gap gives the opposite inclusion.

When $S=\mathbb N$, return $(0,1,1,0)$. Otherwise $G\ne\varnothing$. It is computable by checking reachability from the generators among successive nonnegative integers until $m$ consecutive integers belong to $S$; adding $m$ then covers every larger integer. If $x>F+m$, the representation $x=m+(x-m)$ has two positive summands in $S$, so $x$ cannot be a minimal generator. This gives $H\le F+m$, and $m\le F+1$.

### Normalization.

Reduce $a$ modulo $b$ and put


$$
\alpha=a/b,\qquad\beta=(a-c)/b,\qquad\delta=d/b.
$$


The corresponding rational triples satisfy $0\le\alpha<1,\ \beta<\alpha,\ \delta\ge0$. Conversely, a common positive denominator $b$ recovers integer $a=b\alpha,c=b(\alpha-\beta),d=b\delta$. Because $(ax\bmod b)/b=\alpha x-\lfloor\alpha x\rfloor$, the finite membership tests become


$$
\beta s+\delta\le\lfloor\alpha s\rfloor\quad(s\in A),
 \qquad
 \beta g+\delta>\lfloor\alpha g\rfloor\quad(g\in G).
$$


In particular, gap inequalities are strict.

Let


$$
\mathcal B=\{k/x:x\in A\cup G,\ 0\le k\le x\}.
$$


Order its distinct elements. The half-open intervals $[L,U)$ between consecutive elements partition $[0,1)$. On one interval the numbers $\lfloor\alpha x\rfloor$ are constant, equal to $q_x=\lfloor Lx\rfloor$, for all $x\in A\cup G$.

### One-variable feasibility.

Fix an interval $[L,U)$. For prescribed $\beta$, there exists an $\alpha\in[L,U)$ with $\beta<\alpha$ precisely if $\beta<U$. The threshold $\delta$ is required to satisfy


$$
0\le\delta\le\min_{s\in A}(q_s-\beta s),\qquad
 \delta>\max_{g\in G}(q_g-\beta g).
$$


Hence this interval admits a solution precisely when the following scalar constraints are simultaneously satisfiable:


$$
\boxed{
 \begin{aligned}
 \beta&<U,\\
 s\beta&\le q_s &&(s\in A),\\
 (s-g)\beta&<q_s-q_g &&(s\in A,\ g\in G).
 \end{aligned}}
$$


Indeed the upper minimum must be nonnegative and strictly larger than the lower maximum, and if so it itself is an admissible $\delta$. As $A\cap G=\varnothing$, each paired constraint is a strict upper or lower bound on $\beta$. Let $B_+$ be the smallest upper bound value, including $U$ and the weak generator bounds, and $B_-$ the largest lower bound value, or $-\infty$ if there is none. Feasibility is exactly $B_-<B_+$, since all lower bounds are strict. A point strictly between the endpoints works regardless of whether the upper bound is weak.

### Bounded witness.

All finite endpoints have reduced denominators at most $H$: this holds for $U$, $q_s/s$ and $(q_s-q_g)/(s-g)$. If $B_-$ is finite choose $\beta$ as the mediant of the two endpoints, i.e. for $p/q<r/t$ with positive denominators choose $(p+r)/(q+t)$. This lies strictly between the endpoints and its reduced denominator $Q_\beta$ is at most $2H$. If $B_-=-\infty$, choose the integer $\beta=\lfloor B_+\rfloor-1$. Set


$$
\delta=\min_{s\in A}(q_s-\beta s).
$$


This is nonnegative, satisfies every gap inequality, and its denominator divides $Q_\beta$. Choose $\alpha$ as the mediant between $\max(L,\beta)$ and $U$; it lies strictly between them and its reduced denominator $Q_\alpha\le3H$. These strict choices retain the same floors and ensure $\beta<\alpha$. Now take


$$
b=\operatorname{lcm}(Q_\alpha,Q_\beta),\quad
 a=b\alpha,\quad c=b(\alpha-\beta),\quad d=b\delta.
$$


All are integers in the required ranges and $b\le6H^2$. The finite membership tests imply $T=S$. Conversely, any representation yields a triple in one of the half-open cells, which must pass the scalar test. Thus a negative answer is certified when every cell fails.

### Complexity.

The number of breakpoints is at most $\sum_{x=1}^H(x+1)=O(H^2)$; sorting costs $O(H^2\log H)$ comparisons. Each cell requires $O(H^2)$ rational calculations, including the paired comparisons. Numerators and denominators in those comparisons, the mediants, threshold and common denominator are bounded by fixed powers of $H$. Thus the procedure uses $O(H^4)$ exact rational comparisons and arithmetic operations with $O(\log H)$-bit operands. This is a pseudo-polynomial bound, not a polynomial bound in the bit length of the original generator list.
∎

## Earlier algorithms
Rosales, Garc\'ia-S\'anchez, Garc\'ia-Garc\'ia and Urbano-Blanco ([PM](https://doi.org/10.1016/j.jnt.2003.06.002), Propositions 22--23 and Algorithm 24) gave a finite rational interval algorithm for ordinary proportionally modular recognition ($d=0$). Rosales and Urbano-Blanco ([CM](https://doi.org/10.7153/mia-10-46), Algorithm 20) settled the contracted modular case ($c=1$) with a specialized modulus bound. The present normalization includes both cases and handles the independent additive shift and arbitrary proportional coefficient simultaneously. Later affine proportionally modular work ([affine](https://arxiv.org/abs/1512.01513)) concerns homogeneous inequalities in several variables and computing generators of a represented set. No separate result is claimed for any of the earlier cases.

## AI Usage
OpenAI Dot developed the proof and prepared the exposition.
## AI Reviewers
A different OpenAI Dot research agent independently checked the original question, complete proof and scoped priority.
