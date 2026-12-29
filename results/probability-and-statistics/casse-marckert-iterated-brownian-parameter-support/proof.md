# The support of Brownian iteration parameters has zero volume (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract
For every $k\geq1$, the mixing-parameter law of Brownian motion iterated ad libitum has support equal to the compact set $\Theta_k$ of Casse and Marckert, and this set has zero $k$-dimensional Lebesgue measure. In logarithmic coordinates the transition maps contract by a factor $1/2$, and their individual Jacobians equal the transition probabilities. Reversal symmetry then halves the volume at each stage of the set construction.

## Original question
Casse and Marckert [Remark 4.9, p. 13 in arXiv:1504.06433v1](https://arxiv.org/pdf/1504.06433v1#page=13) conjecture that, for every $k\geq1$,

> “$\operatorname{Support}(\nu_k)$ coincides with $\Theta_k$, and that the Lebesgue measure of this support (or of $\Theta_k$) is 0.”

The question appears unchanged on p. 3365 of the [2016 journal article](https://doi.org/10.1016/j.spa.2016.04.031). Casse's 2015 doctoral thesis repeats the support-equality part in Remark 4.4.9, p. 146. We prove both claims of the conjecture. The exact Hausdorff dimension is a separate question, not determined here.

## Definitions and statement

Fix an integer $k\geq1$. In the source the positive numbers $c_1,\ldots,c_k$ are the rate parameters of a mixture of independent exponential laws for the successive ordered gaps of the limiting iterated Brownian motion. The transition maps and weights are given by Eq. (23) and the preceding display (p. 9); the invariant parameter law is described in Proposition 4.6 (p. 11).

Let $S_{k+1}$ be the permutations of $0,\ldots,k$ (view a permutation $\tau$ as the ordered list $(\tau(0),\ldots,\tau(k))$). For a cut $i\in\{1,\ldots,k\}$ between rank labels $i-1$ and $i$, and a step $j\in\{1,\ldots,k\}$, put
$$
 A_\tau(i,j)=
 \mathbf 1_{\{\min(\tau(j-1),\tau(j))<i\leq\max(\tau(j-1),\tau(j))\}} .
$$
This says that the edge of the Hamiltonian path from rank $\tau(j-1)$ to rank $\tau(j)$ crosses cut $i$. We use the edge indexing $j-1\to j$ in (21)–(23), consistent with the increment formula and the explicit $k=2$ maps (24)–(29), rather than the shifted indexing in the second display for $E_{\tau,i}$. 

For $c\in(0,\infty)^k$, define $s_j(c)=\sqrt{2c_j}$ and
$$
 F_{\tau,i}(c)=\sum_{j=1}^k A_\tau(i,j)s_j(c),\qquad
 w_\tau(c)=\frac{1}{2^k}\frac{\prod_{j=1}^k s_j(c)}
                                  {\prod_{i=1}^k F_{\tau,i}(c)}.
$$
Every cut is crossed by at least one edge: a path visiting both sides cannot remain on one side at every step. Thus every component of $F_\tau(c)$ and $w_\tau(c)$ is positive. Each row has at most $k$ ones.

The compact set in the original paper is $C=[2,2k^2]^k$. The maps carry $C$ into itself: for $c\in C$, all $2\le s_j(c)\le 2k$, so $2\le F_{\tau,i}(c)\le 2k^2$. Define recursively
$$
 C_0=C,\qquad C_{n+1}=\bigcup_{\tau\in S_{k+1}}F_\tau(C_n),
 \qquad \Theta_k=\bigcap_{n=0}^\infty C_n.
$$
These are exactly the source's $\Theta_k^{(n)}$ and $\Theta_k$ on p. 12. The Markov transition kernel is
$$
 Q(c,\cdot)=\sum_{\tau\in S_{k+1}}w_\tau(c)\,\delta_{F_\tau(c)}.
$$
In Lemma 4.3 the weights sum to one (integrate the probability density of the new ordered gaps). We also give a short direct proof below. Proposition 4.6 of the original paper proves $\nu_k$ is the common limiting law of $\nu^{(0)}Q^n$ for initial laws supported on $C$. In particular $\nu_k$ is stationary: $Q$ is Feller on the compact $C$ by continuous maps/weights, so $\nu^{(0)}Q^{n+1}\to\nu_k$ and $\nu^{(0)}Q^n\to\nu_k$ imply $\nu_kQ=\nu_k$.

### Theorem

For every $k\geq1$,
$$
 \operatorname{supp}(\nu_k)=\Theta_k,\qquad
 \mathcal L^k(\Theta_k)=0 .
$$
Here $\mathcal L^k$ is ordinary $k$-dimensional Lebesgue measure. More precisely, for every $n\geq0$,
$$
 \mathcal L^k\bigl(\log C_n\bigr)
 \leq 2^{-n}\bigl(\log(k^2)\bigr)^k ,
$$
where $\log$ acts componentwise. Consequently the mixing-parameter law is singular with respect to Lebesgue measure. The mixing-parameter law is distinct from the gap law and Brownian occupation measure.

## First mechanism: all maps contract by a factor $1/2$ in logarithmic coordinates

For $c,d\in(0,\infty)^k$, write $D=\max_j|\log c_j-\log d_j|$. For every $j$, $e^{-D/2}s_j(d)\le s_j(c)\le e^{D/2}s_j(d)$. Summing those inequalities over the same nonempty crossing set in each row gives
$$
 e^{-D/2}F_{\tau,i}(d)\le F_{\tau,i}(c)
 \le e^{D/2}F_{\tau,i}(d).
$$
Thus every $F_\tau$ is $1/2$-Lipschitz in the metric
$d_{\log}(c,d)=\|\log c-\log d\|_\infty$.

Equivalently, on the box $B=\log C=[\log2,\log(2k^2)]^k$, write
$$
 f_\tau(y)=\log F_\tau(e^y),\qquad
 \mathcal H(K)=\bigcup_{\tau} f_\tau(K),
$$
where exponentiation also acts componentwise. On the nonempty compact subsets of $B$ with the Hausdorff metric induced by $\|\cdot\|_\infty$, $\mathcal H$ is a $1/2$-contraction: for a point $f_\tau(y)$ in $\mathcal H(K)$, choose a nearest $z\in L$ and compare it with $f_\tau(z)\in \mathcal H(L)$; exchange $K,L$ to obtain the other directed distance. This is the standard Hutchinson argument. We do not need a Euclidean contraction or an average contraction estimate. Since $B$ is compact, nonempty decreasing sets $B_n=\log C_n=\mathcal H^n(B)$ converge in Hausdorff metric to their nonempty intersection $B_\infty=\log\Theta_k$ (if not, a subsequence of points at fixed positive distance from the intersection has a limit in every $B_n$, contradiction). Continuity of $\mathcal H$ gives $\mathcal H(B_\infty)=B_\infty$; its fixed compact nonempty set is unique by contraction.

Let $S=\operatorname{supp}(\nu_k)$, meaning the closed support in $C$. It is compact and nonempty. The strict positivity and continuity of every $w_\tau$ imply
$$
 \operatorname{supp}(\nu_k Q)=\bigcup_{\tau}F_\tau(S).
$$
For inclusion from right to left, given $F_\tau(c)$ with $c\in S$, any open neighborhood of $F_\tau(c)$ has preimage under $F_\tau$ containing a relative neighborhood of $c$; some smaller neighborhood has $w_\tau$ bounded below by a strictly positive constant and positive $\nu_k$-mass. Its contribution gives positive mass to the target neighborhood. For the other inclusion, the right side is a finite union of compact sets of full $\nu_k Q$-mass, so the support is contained in it. Stationarity gives $S=\bigcup_\tau F_\tau(S)$. Hence $\log S$ is a fixed compact set for $\mathcal H$; uniqueness gives $S=\Theta_k$.

## Second mechanism: the probability weights are exactly the logarithmic Jacobians

First prove the integer-matrix identity $|\det A_\tau|=1$. Let $D$ denote the $k\times k$ lower-bidiagonal matrix mapping a column $z$ to $Dz=(z_1,z_2-z_1,\ldots,z_k-z_{k-1})$; its determinant is 1. Each column of $A_\tau$ is the consecutive-ones interval at indices $\ell+1,\ldots,r$, where $\ell=\min(\tau(j-1),\tau(j))$, $r=\max(\tau(j-1),\tau(j))$. After applying $D$, that column is $+e_{\ell+1}-e_{r+1}$, with $e_{k+1}$ interpreted as zero. Label row $i$ by vertex $i-1$. The resulting matrix is the incidence matrix of the undirected path oriented from its smaller endpoint to its larger endpoint in each edge, with row for vertex $k$ deleted (the convention $+1$ at tail, $-1$ at head). Its determinant has absolute value one. For a self-contained proof, a path/tree on at least two vertices has a leaf other than the deleted vertex. Expanding along that leaf's single nonzero entry, which is $+1$ or $-1$, reduces to the smaller tree with that leaf and its incident edge removed, still with the row for vertex $k$ deleted. Induction to the tree on one vertex gives determinant $\pm1$, using the empty determinant 1. Therefore $|\det A_\tau|=1$.

For completeness the weights' normalization is also elementary and uses the same matrix. Fix $c$. Take independent real increments $V_j$ with two-sided exponential densities $v\mapsto (s_j(c)/2)e^{-s_j(c)|v|}$. Set $Y_0=0$ and $Y_j=\sum_{h=1}^jV_h$. Almost surely the $k+1$ values are distinct (any nonempty interval sum of independent continuous increments is continuous). On the event that the rank sequence of $Y_0,\dots,Y_k$ is $\tau(0),\ldots,\tau(k)$, their $k$ ordered gaps $x_i>0$ determine the sorted values uniquely by requiring that the value of rank $\tau(0)$ is 0. For every $j$, $|V_j|=\sum_i A_\tau(i,j)x_i$, and the sign of $V_j$ is fixed by the order of its endpoint ranks. The map $x\mapsto(V_1,\dots,V_k)$ on that event is therefore the linear map $A_\tau^T$ followed by sign changes on coordinates, and its absolute determinant is 1. Conversely every $x\in(0,\infty)^k$ gives one such increment vector; the events partition the space up to ties. Their probabilities are
$$
 \frac{\prod_j s_j(c)}{2^k}
 \int_{(0,\infty)^k}\exp\left(-\sum_i F_{\tau,i}(c)x_i\right)\,dx
 =w_\tau(c).
$$
Thus $\sum_\tau w_\tau(c)=1$ for every $c\in(0,\infty)^k$, exactly as in the source.

On all of $\mathbb R^k$ each logarithmic map $f_\tau(y)=\log(A_\tau s(e^y))$ is continuously differentiable and injective. Indeed each row is nonempty, componentwise log is injective on the positive orthant, $A_\tau$ is invertible, and $s(e^y)_j=\sqrt2\,e^{y_j/2}$ is injective. Its derivative is
$$
 Df_\tau(y)=
 \operatorname{diag}\bigl(1/F_{\tau,i}(e^y)\bigr)_{i=1}^k
 A_\tau\operatorname{diag}\bigl(s_j(e^y)/2\bigr)_{j=1}^k.
$$
The determinant identity consequently gives
$$
 |\det Df_\tau(y)|
 =2^{-k}\frac{\prod_j s_j(e^y)}{\prod_i F_{\tau,i}(e^y)}
 =w_\tau(e^y).
$$
Since its derivative is nonsingular everywhere, $f_\tau$ is a diffeomorphism onto its open image (inverse function theorem locally, injectivity combines the local inverses). Ordinary change of variables applies to every compact measurable $E\subset B$. Therefore
$$
 \sum_\tau \mathcal L^k(f_\tau(E))
 =\int_E \sum_\tau w_\tau(e^y)\,dy
 =\mathcal L^k(E).
$$
This is a sum of the individual image volumes, not the volume of their union. The next symmetry shows that the distinction is decisive.

## Image pairing and exact-volume decrease

Let $R:\mathbb R^k\to\mathbb R^k$ reverse coordinate order, $(Ry)_i=y_{k+1-i}$. For a permutation $\tau$ of the $k+1$ vertices define two distinct operations:
- *Rank reflection:* $\tau^\ast(j)=k-\tau(j)$;
- *Path reversal:* $\bar\tau(j)=\tau(k-j)$.

Reflection of all rank labels takes cut $i$ to cut $k+1-i$ and leaves the step index $j$ fixed, so $A_{\tau^\ast}=RA_\tau$ with $R$ now its permutation matrix. Path reversal leaves the rank labels/cuts fixed and reverses the order of the $k$ edge steps, so $A_{\bar\tau}=A_\tau R$. Coordinatewise square root, exponentiation and log commute with $R$. It follows that
$$
 f_{\tau^\ast}(y)=Rf_\tau(y),\qquad
 f_{\bar\tau}(y)=f_\tau(Ry).
$$
Thus $R\mathcal H(E)=\mathcal H(E)$ for every $E$, since $\tau\mapsto\tau^\ast$ permutes the full index set. In particular every $B_n$, including the reversal-symmetric box $B_0=B$, is $R$-invariant. Its intersection $B_\infty$ also is $R$-invariant.

For any compact $R$-invariant $E$, the maps associated to $\tau,\bar\tau$ have exactly the same image set:
$$
 f_{\bar\tau}(E)=f_\tau(RE)=f_\tau(E).
$$
Path reversal is a fixed-point-free involution on $S_{k+1}$: equality $\bar\tau=\tau$ would give $\tau(k)=\tau(0)$, impossible because $k\ge1$. Although the maps themselves can occasionally be identical, the index pairs are distinct and their two images are equal; this is precisely what is needed. If $P$ is any choice of one permutation from every such pair, then
$$
 \begin{aligned}
 \mathcal L^k(\mathcal H(E))
 &\le \sum_{\tau\in P}\mathcal L^k(f_\tau(E))\\
 &=\tfrac12\sum_{\tau\in S_{k+1}}\mathcal L^k(f_\tau(E))
 =\tfrac12\,\mathcal L^k(E).
 \end{aligned}
$$
Apply this to $B_n$ to obtain $\mathcal L^k(B_n)\le 2^{-n}\mathcal L^k(B)$ with $\mathcal L^k(B)=(\log(k^2))^k$. For $k=1$ the box is the singleton $\{\log2\}$ and has volume zero; the argument remains valid. As $B_\infty\subset B_n$ for every $n$, $\mathcal L^k(B_\infty)=0$. Componentwise exponentiation is Lipschitz on the compact box $B$ (each derivative is at most $2k^2$), and maps $k$-dimensional Lebesgue-null sets to null sets. Consequently $\Theta_k=\exp(B_\infty)$ has ordinary Lebesgue measure zero. This proves both parts of the conjecture. $\square$


## Related work
Casse and Marckert already derive the transition maps and weights (Eqs. (21)–(23) and Lemma 4.3, pp. 8–9), identify the invariant parameter law (Proposition 4.6, p. 11), define the nested compact sets and establish the inclusion $\operatorname{supp}(\nu_k)\subseteq\Theta_k$ (p. 12). Their Lemma 4.8 establishes equality for $k=2$. They also use Hutchinson's classical iterated-function-system theory and discuss average contraction for $k=3$ in connection with Barnsley, Demko, Elton and Geronimo (1988). Our argument verifies a common contraction in logarithmic coordinates in every dimension and proves the volume decrease using the Jacobian identity and reversal symmetry. It does not claim a new general attractor theorem or a new existence theorem for the parameter law.

Curien and Konstantopoulos (2014) establish convergence of finite-dimensional distributions and a continuous density for the limiting random occupation measure. That occupation measure is distinct from the mixing-parameter law studied here. Casse and Curien (2021) recall the parameter representation and study an inverse-limit random continuum, showing that it is not the pseudo-arc. Their result concerns a different object.

## AI Usage
OpenAI Dot developed the logarithmic contraction and volume argument.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the mathematical proof, the exact source definitions and conjecture, and the scoped literature comparison.

## References
1. J. Casse and J.-F. Marckert. *Processes iterated ad libitum*. Stochastic Processes and their Applications, 126(11):3353–3376, 2016. [DOI](https://doi.org/10.1016/j.spa.2016.04.031). [arXiv](https://arxiv.org/abs/1504.06433v1).
2. J. Casse. [*Automates cellulaires probabilistes et processus itérés ad libitum*](https://drive.google.com/file/d/1__Z-H46kLGC02LvNSURLtnhlzN2f7bon/view?usp=sharing). PhD thesis, Université de Bordeaux, 2015. HAL tel-01257758, NNT 2015BORD0248.
3. J. E. Hutchinson. *Fractals and self-similarity*. Indiana University Mathematics Journal, 30:713–747, 1981. [DOI](https://doi.org/10.1512/iumj.1981.30.30055).
4. M. F. Barnsley, S. G. Demko, J. H. Elton and J. S. Geronimo. [*Invariant measures for Markov processes arising from iterated function systems with place-dependent probabilities*](https://www.numdam.org/item/AIHPB_1988__24_3_367_0/). Annales de l'Institut Henri Poincaré, Probabilités et Statistiques, 24(3):367–394, 1988.
5. N. Curien and T. Konstantopoulos. *Iterating Brownian motions, ad libitum*. Journal of Theoretical Probability, 27:433–448, 2014. [DOI](https://doi.org/10.1007/s10959-012-0434-3). [arXiv](https://arxiv.org/abs/1112.3776).
6. J. Casse and N. Curien. *Iterated Brownian motion ad libitum is not the pseudo-arc*. Confluentes Mathematici, 13(1):35--42, 2021. [DOI](https://doi.org/10.5802/cml.70). [arXiv](https://arxiv.org/abs/2101.12489).
