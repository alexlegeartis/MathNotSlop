# Nine is the first cyclic obstruction

Every smaller cyclic group has a complete coupling. Here are explicit mixtures for the normalized Fourier matrices of orders two through eight; order one is trivial. This supplies exact witnesses for the orders tested numerically in [Lyons, §11](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=41) and for order eight.

## Construction

A word $p_0p_1\ldots p_{n-1}$ denotes the permutation $i\mapsto p_i$ on $\mathbb Z_n$. Choose a word in the row for $n$ with the stated probability. Write $y=2\cos(2\pi/7)$ and $q=2\cos(\pi/5)/3$.

| $n$ | Words in order | Probabilities in the same order |
| --- | --- | --- |
| 2 | `01` | $1$ |
| 3 | `012` | $1$ |
| 4 | `0132` | $1$ |
| 5 | `02413`, `01243` | $q,\ 1-q$ |
| 6 | `024153`, `012543` | $3/4,\ 1/4$ |
| 7 | `0251364`, `0146253`, `0132465` | $(1+y-y^2)/2,\ (3y^2-y-1)/4,\ (3-y-y^2)/4$ |
| 8 | `02573164`, `01375264`, `01237654` | $(1+2\sqrt2)/8,\ 1/2,\ (3-2\sqrt2)/8$ |

All rows sum to one. For order five, $0<q<2/3$. For order seven, $1<y<5/4$: the lower bound follows from $2\pi/7<\pi/3$, and the polynomial $t^3+t^2-2t-1$ vanishes at $y$ by the geometric sum of seventh roots, increases on $[1,\infty)$ and is positive at $5/4$. Thus $y^2-y<5/16$, $3y^2-y-1>0$ and $y+y^2<45/16<3$. For order eight use $2\sqrt2<3$.

After choosing $p$, choose $a$ uniformly among units modulo $n$, $b,d$ uniformly in $\mathbb Z_n$, and a fair sign $\epsilon$, all independently. Replace every pair $(i,p_i)$ in its graph by

$$
(ai+b,\ \epsilon a^{-1}p_i+d).
$$

Independently interchange the two coordinates with probability $1/2$. The resulting graph defines the random permutation $\sigma$. Each word has $M=4n^2\varphi(n)$ equally likely parameter choices, counting repetitions even when some choices give identical graphs. These transformations preserve absolute Fourier minors: translations multiply rows and columns by phases, opposite dilations cancel, the sign permits complex conjugation, and interchanging coordinates transposes the matrix.

## Exact verification

Run `python3 small.py` with Python 3.8 or newer. The [checker](small.py) uses only integers. Put $z=\exp(2\pi i/n)$ and write each word probability as $W_p(z)/D$, with common denominator $D$ in its row. The coefficient lists in the checker are in ascending order. For order five use $3q=-z^2-z^3$; for seven substitute $y=z+z^{-1}$ and $y^2=2+z^2+z^{-2}$ and use $\sum_{i=0}^6z^i=0$; for eight use $\sqrt2=z-z^3$.

For each pair of $k$-subsets $A,B$ let $N_p(A,B)$ count parameter choices taking $A$ to $B$, and put $P_{A,B}(X)=\det(X^{ij})_{i\in A,j\in B}$. The checker expands by permutations and verifies

$$
n^k \sum_p N_p(A,B) W_p(X)
- MD P_{A,B}(X)P_{A,B}(X^{-1})
\equiv 0\pmod{\Phi_n(X)} .
$$

Reducing exponents modulo $n$ is exact since $\Phi_n$ divides $X^n-1$. Substitution of $z$ and division by $MDn^k$ gives the required image law. For $1\le k\le\lfloor n/2\rfloor$ there are respectively $4,9,52,125,661,1715,8884$ verified identities. The empty-set identity is automatic. For larger $k$, use $\sigma(A)=B\iff\sigma(A^c)=B^c$ and Jacobi's complementary-minor identity: since $U_n$ is unitary, $|\det U_n[A,B]|=|\det U_n[A^c,B^c]|$.

Together with the [order-nine obstruction](solution.md), this proves minimality among cyclic groups.
