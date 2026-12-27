# Dimension Independence of Finite-Set Covering Efficiency (2009)

Bollobás, Janson and Riordan asked whether the worst covering efficiency of a finite subset of the integer lattice depends on the lattice dimension. We prove that it does not. A base-M integer homomorphism sends the M-cube bijectively to the residues modulo M^d, while periodic covers of the integer line pull back to covers with exactly the same density. This gives a two-sided estimate and approximates the efficiency of every fixed finite set by one-dimensional finite sets.


Is $\alpha_{k,d}$ equal to $\alpha_k$ ($=\alpha_{k,1}$) for $d>1$?

Source: Bollobás, Janson and Riordan, *On covering by translates of a set*, Question 11.2, p. 28 in the 20 October 2009 author preprint arXiv:0910.3815v1, p. 29 in v2; Random Structures & Algorithms 38 (2011), 33--67. See  ([Bollobás, Janson and Riordan (2011)](https://doi.org/10.1002/rsa.20346)).

## Covering density and the result
Let $S$ be a finite nonempty subset of $\mathbb Z^d$, and set
$Q_M=\{0,\ldots,M-1\}^d$. Write $\tau_M(S)$ for the least number
of translates of $S$, with centers anywhere in $\mathbb Z^d$,
that cover $Q_M$. The limiting covering density is

$$

\tau(S)=\lim_{M\to\infty}\frac{\tau_M(S)}{M^d}.

$$

The existence of this limit and its one-dimensional cyclic covering
version are established in the source  ([Bollobás, Janson and Riordan (2011)](https://doi.org/10.1002/rsa.20346); Lemmas 6.1 and 11.1).
The covering efficiency and its infimum are

$$

\varepsilon(S)=\frac{1}{|S|\tau(S)},\qquad
\alpha_{k,d}=\inf_{\substack{S\subset\mathbb Z^d\\ |S|=k}}\varepsilon(S).

$$


**Theorem.**
For every finite nonempty $S\subset\mathbb Z^d$, define

$$

\phi_M(x)=x_1+M x_2+\cdots+M^{d-1}x_d,\qquad
S_M=\phi_M(S)\subset\mathbb Z.

$$

Then

$$

\tau(S)\ \le\ \tau(S_M)\ \le\ \frac{\tau_M(S)}{M^d}.

$$

In particular, $|S_M|=|S|$ for all sufficiently large $M$,
and $\varepsilon(S_M)\to\varepsilon(S)$.
Consequently $\alpha_{k,d}=\alpha_{k,1}$ for all $d,k\ge1$.


## Pullback of a cyclic cover
Fix a positive integer $L$ and a subset $C\subset\mathbb Z/L\mathbb Z$
such that $C+S_M=\mathbb Z/L\mathbb Z$, with $S_M$ read modulo $L$.
The pullback $T=\{x:\phi_M(x)\bmod L\in C\}$ satisfies
$T+S=\mathbb Z^d$: for any $x$ there is $s\in S$ with
$\phi_M(x)-\phi_M(s)\in C\bmod L$, hence $x-s\in T$.
The coefficient of $x_1$ in $\phi_M$ is one, so for each fixed
$x_2,\ldots,x_d$ a period of length $L$ in the $x_1$-direction
contains precisely $|C|$ elements of $T$. The set $T$ is
$L\mathbb Z^d$-periodic with density $|C|/L$. To cover $Q_N$
it suffices to take centers in $T\cap(Q_N-S)$. This latter region
is contained in an enlargement of $Q_N$ of side $N+O_S(1)$;
periodicity shows

$$

\tau(S)\le \limsup_{N\to\infty}
\frac{|T\cap(Q_N-S)|}{N^d}\le |C|/L.

$$

Minimize over cyclic covers $C$ and let $L\to\infty$,
using the one-dimensional cyclic covering limit of the source.
This gives $\tau(S)\le\tau(S_M)$.

## Encoding a finite cubic cover
Let $C_M\subset\mathbb Z^d$ be an optimal set of $\tau_M(S)$
centers covering $Q_M$. Every residue modulo $M^d$ has a unique
base-$M$ expansion $\phi_M(x)$ for $x\in Q_M$.
Since $x=c+s$ for some $c\in C_M,s\in S$,
$\phi_M(x)=\phi_M(c)+\phi_M(s)$.
Thus the residues of $\phi_M(C_M)$, together with the translates
by $S_M$, cover $\mathbb Z/M^d\mathbb Z$ with at most
$\tau_M(S)$ centers. Their periodic extension gives a line cover
of density at most $\tau_M(S)/M^d$. No condition that the original
centers lie in $Q_M$ is necessary. This proves the upper inequality.

The limit defining $\tau(S)$ now gives $\tau(S_M)\to\tau(S)$.
Distinct points of $S$ have distinct encodings for all sufficiently
large $M$, because the difference of their encodings is a nonzero
integer polynomial in $M$, with finitely many roots.
Since $\tau(S)\ge1/|S|$, we obtain
$\varepsilon(S_M)\to\varepsilon(S)$, with
$\varepsilon(S_M)\le\varepsilon(S)$ for sufficiently large $M$.
Every $k$-set $S$ in dimension $d$ therefore has
$\varepsilon(S)\ge\alpha_{k,1}$, which gives
$\alpha_{k,d}\ge\alpha_{k,1}$.
Conversely, placing any integer $k$-set in a coordinate line
preserves covering density, since each parallel coordinate fiber
must be covered independently. This is also the special case of
the source's product relation (11.2) with the other factor a singleton.
It gives $\alpha_{k,d}\le\alpha_{k,1}$, completing the answer.

## Scope and related results
The proof uses the covering limits and periodic approximation already
established in the source. Its additional step is the integer encoding
sandwich, which compares each finite set with a sequence of
one-dimensional sets. The result is discrete and does not settle the
continuous covering questions in Section 12. The earliest author
preprint and its revised version were directly inspected; the final
publisher text was not directly inspected. No absolute priority is
asserted.

## AI Usage
OpenAI Dot developed the homomorphism pullback and finite base-M covering sandwich. The density limits and periodic covering framework are credited to the original paper.
## AI Reviewers
An independent OpenAI Dot reviewer checked the exact first author preprint and full proof, including the cyclic density pullback, boundary enlargement, base-M residue coverage, injectivity, and the coordinate-line converse. No human peer review or Lean formalization is claimed.
