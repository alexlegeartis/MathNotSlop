# The Fourier Matrix of Order Nine Has No Complete Coupling

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Lyons asked whether a single random permutation of a cyclic group can realize the determinantal laws of all partial sums of its characters. The answer is negative for the cyclic group of order nine. Two-point laws constrain the support of the permutation. A statistic of four-point images is at least $-4$ on this support, whereas the Fourier minors require its mean to be less than $-4$. The finite check uses only integer arithmetic. The obstruction passes to every finite group with a cyclic quotient of order nine.

## 1. The question

For a finite group $G$, decompose $\ell^2(G)$ into the isotypic subspaces of the complex regular representation. For any subspace $H$ of dimension $k$, its projection determinantal law chooses a $k$-element subset $B$ of $G$ with probability $|\det U[B,:]|^2$, where the columns of $U$ are an orthonormal basis of $H$. A *complete coupling* partitions $G$ into random sets indexed by the isotypic subspaces so that every union of parts has the projection law of the sum of their subspaces.

Lyons [1, Section 11] asked whether these couplings always exist, in particular for the cyclic groups $\mathbb Z_n$. He reported positive computational tests through $n=7$. For $\mathbb Z_n$ each part is a singleton because the irreducible characters are one-dimensional. Thus a complete coupling is a random permutation $\sigma$ from character indices to group elements such that

$$
\Pr(\sigma(A)=B)=|\det U_n[A,B]|^2,\qquad
 (U_n)_{ab}=n^{-1/2}\exp(2\pi i ab/n),
$$

for all equicardinal subsets $A,B\subseteq\mathbb Z_n$. In the terminology of squared-minor polytopes, the question is whether the squared-minor vector of $U_n$ lies in the convex hull of those of permutation matrices. Eriksson [2] gives permutation measures for $U_4,U_5,U_6$.

**Theorem 1.** There is no complete coupling on $\mathbb Z_9$. Even the two- and four-element image laws above cannot hold simultaneously. Consequently there is no complete coupling on any finite group admitting a quotient isomorphic to $\mathbb Z_9$.

The requirement on all partial unions matters. This is not the separate question of coupling two orthogonal subspaces and their sum [1, Question 10.1].

## 2. A separating statistic

Work modulo nine and let $\zeta=\exp(2\pi i/9)$. For a two-element input $\{a,b\}$ and output $\{x,y\}$ the squared minor is

$$
9^{-2}|1-\zeta^{(a-b)(x-y)}|^2.
$$

Thus distinct inputs congruent modulo three cannot have congruent images modulo three. In particular, almost surely each input residue class modulo three maps to a transversal of the output classes. Call such a permutation admissible.

Let $H=\{1,4,7\}$, a multiplicative group modulo nine. For $r,s\in H$ set

$$
A_r=\{0,r,2r,3r\},\qquad B_s=\{0,3,s,s+3\}.
$$

For a permutation $\sigma$ let $N_\sigma(A,B)$ be the number of pairs $(u,v)\in\mathbb Z_9^2$ for which $\sigma(A+u)=B+v$. Define

$$
L(\sigma)=\sum_{r,s\in H}
    c(rs)\big[N_\sigma(A_r,B_s)+N_\sigma(B_s,A_r)\big],
 \qquad c(1)=1,\quad c(4)=-1,\quad c(7)=0 .
$$

**Lemma 2.** Every admissible permutation satisfies $L(\sigma)\ge -4$.

*Proof.* Here is the full finite enumeration. Subtracting $\sigma(0)$ from all outputs preserves admissibility and every $N_\sigma$ by reindexing $v$. We therefore normalize each individual permutation to fix zero. This does not condition the putative law.

Write $[A]$ for the collection of all translates of $A$. For each four-set there are nine distinct translates, since its translation stabilizer has order dividing both four and nine. With the notation $[A]$ the following pseudocode computes the histogram:

```text
count = empty counter
for p in permutations of (1,2,3,4,5,6,7,8):
    sigma = (0,p[0],...,p[7])
    if any {sigma[r+3*j] mod 3 : j=0,1,2} has size < 3
       for r in {0,1,2}: continue
    L = 0
    for r,s in {1,4,7} x {1,4,7}:
        for (C,D) in [(A_r,B_s),(B_s,A_r)]:
            for S in [C]:
                if {sigma[x] : x in S} in [D]:
                    L = L + c(r*s mod 9)
    count[L] = count[L] + 1
```

The complete tally, also reproducible with the accompanying [verify.py](verify.py), is

$$
\begin{array}{c|rrr}
 L & -4 & 2 & 8\\\hline
 \text{frequency}&1944&3024&216.
\end{array}
$$

The sum is $5184=6^6/9$: assign each input class bijectively to the three output classes, then assign the three incoming indices in each output class to its three elements. Normalizing the output removes a factor of nine. □

**Lemma 3.** The four-element image laws imply $\mathbb E L=4(\cos(8\pi/9)-\cos(2\pi/9))$.

*Proof.* Translations of rows and columns change the Fourier minor only by phases and signs. Transposition also preserves its absolute value. With $d=rs\bmod 9$, the unnormalized minor for $(A_r,B_s)$ is a Vandermonde determinant with nodes

$$
1,\quad \zeta^3,\quad \zeta^d,\quad \zeta^{d+3},
$$

since $3r=3$ modulo nine. Write $D_j=|1-\zeta^j|^2$. The six squared differences multiply to

$$
D_3^2 D_d^2 D_{d+3}D_{d-3}=27D_d,
$$

because $D_3=3$ and $D_dD_{d+3}D_{d-3}=|1-\zeta^{3d}|^2=3$. Each direction therefore contributes $9^2\cdot27D_d/9^4=D_d/3$ in expectation. Each product $d$ occurs three times. Summing gives $2(D_1-D_4)$, as required. □

*Proof of Theorem 1.* Since $\cos(2\pi/9)>1/2$ and $\cos(8\pi/9)<-1/2$, the mean in Lemma 3 is strictly below the bound in Lemma 2. This proves the cyclic assertion.

Let $\pi:G\to\mathbb Z_9$ be a surjective homomorphism with kernel of size $m$. In a complete coupling on $G$, retain the nine singleton parts for the characters $g\mapsto\zeta^{a\pi(g)}$ with $a\in\mathbb Z_9$. Their selected points project to distinct residues almost surely: two points in one fiber give equal evaluation rows and a zero two-point determinant.

These projected points thus define a permutation. For $|A|=|B|=k$ there are $m^k$ lifts of $B$ taking one point in each indicated fiber. The evaluation matrix on each lift has entries scaled by $m^{-1/2}$ relative to $U_9$, so each probability is $m^{-k}|\det U_9[A,B]|^2$. Summing over lifts gives the forbidden image laws. □

**AI usage.** OpenAI Dot found the separating statistic, wrote the integer check, and drafted the argument.

## References

1. R. Lyons. [Determinantal probability measures](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=41). Publ. Math. IHES 98 (2003), 167–212, Section 11, pp. 205–206.

2. L. Eriksson. [The squared-minor polytope hierarchy for the Marcus-de Oliveira conjecture](https://airr.science/papers/ARR-2026-5B9HFZVHVM8NDS5N/). Working paper, AIRR, 8 December 2026.
