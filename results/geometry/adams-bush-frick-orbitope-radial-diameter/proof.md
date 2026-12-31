# Maximal diameter obstruction to the orbitope radial homotopy (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The support-diameter conjecture of Adams, Bush and Frick for the symmetric moment curve is false throughout every open higher-scale band. For every integer $k\ge 2$ and every $2\pi(k-1)/(2k-1)<r<2\pi k/(2k+1)$, we construct a measure with $2k-1$ support points of diameter less than $r$ whose radially projected and lifted measure has support diameter $2\pi(k-1)/(2k-1)$. The two supports nevertheless contain an antipodal pair, so their union has the largest possible diameter $\pi$. Consequently the proposed linear interpolation leaves the Vietoris–Rips metric thickening at every nontrivial interpolation parameter.

## Original question
Let $S^1=\mathbb R/2\pi\mathbb Z$ carry its geodesic distance. Write $\mathrm{VR}^m(S^1;r)$ for its Vietoris–Rips metric thickening, whose elements are finitely supported probability measures with support diameter at most $r$. Define
$$
  \mathsf m_k(t)=(\cos t,\sin t,\cos 3t,\sin 3t,\ldots,
      \cos((2k-1)t),\sin((2k-1)t))
$$
and $\mathsf m_k(\mu)=\int\mathsf m_k(t)\,d\mu(t)$. Let $\mathcal B_{2k}=\operatorname{conv}\mathsf m_k(S^1)$ be the centrally symmetric orbitope. It is centrally symmetric about $0$ because $\mathsf m_k(t+\pi)=-\mathsf m_k(t)$, and $0$ is in its interior since the independent Fourier harmonics imply that the curve spans $\mathbb R^{2k}$. Denote by $p$ the radial projection of a nonzero vector onto the boundary of $\mathcal B_{2k}$, and by $\iota$ the lift of a boundary point to its representation as a finitely supported probability measure on the generating curve.

The map $\mathsf m_k$ is denoted by $\mathrm{SM}_{2k}$ in the source. Conjecture 22 of Adams, Bush and Frick [1] states:
> Given $2\pi(k-1)/(2k-1)\leq r<2\pi k/(2k+1)$ and $\mu\in\mathrm{VR}^m(S^1;r)$, we conjecture
> $$
>  \operatorname{diam}(\operatorname{supp}\mu)=
>  \operatorname{diam}\bigl(\operatorname{supp}\mu\cup
>        \operatorname{supp}(\iota\circ p\circ\mathrm{SM}_{2k}(\mu))\bigr).
> $$

[Adams, Bush and Frick, arXiv:1907.06276v1/v2, p. 15, Conjecture 22](https://arxiv.org/pdf/1907.06276v2#page=15).
The source's Corollary 12 and Lemma 20 give the facial lift $\iota$, and Theorem 5 ensures that the moment vector is nonzero at these scales. The conjecture is repeated in Bush's dissertation [2, Question 3.2.5, second clause]. We answer the universal conjecture negatively, with counterexamples at all noncritical scales in the bands for $k\ge2$.

## A maximal diameter obstruction
**Theorem.**
For every integer $k\ge2$ and every
$$
 d_0=\frac{2\pi(k-1)}{2k-1}<r<\frac{2\pi k}{2k+1},
$$
there exists a probability measure $\mu$ with exactly $2k-1$ support points such that, writing $\nu=(\iota\circ p\circ\mathsf m_k)(\mu)$,
$$
\begin{split}
 \operatorname{diam}(\operatorname{supp}\mu)&<r,\\
 \operatorname{diam}(\operatorname{supp}\nu)&=d_0,\\
 \operatorname{diam}(\operatorname{supp}\mu\cup\operatorname{supp}\nu)&=\pi.
\end{split}
$$
In particular, $(1-s)\mu+s\nu\notin\mathrm{VR}^m(S^1;r)$ for every $0<s<1$.

**Proof.**
Put $N=2k-1$, and let $\Sigma=\{\sigma_j:0\le j<N\}$, where
$$
 \sigma_j=\pi+\frac{2\pi j}{N}\pmod{2\pi}.
$$

### The exposed simplex.

The highest-frequency cosine coordinate of $\mathsf m_k(t)$ is at least $-1$, with equality precisely at the $N$ angles in $\Sigma$. It follows that
$$
 F=\operatorname{conv}\{\mathsf m_k(\sigma_j):0\le j<N\}
$$
is the exposed face with that coordinate equal to $-1$. Any convex representation of a point of $F$ uses only these generators, since every positively weighted term must have highest-frequency cosine coordinate equal to $-1$.

Write $V=\{(a_1,b_1,a_3,b_3,\ldots,a_N,b_N):b_N=0\}$. This is an $N$-dimensional vector space. For $v\in V$ define
$$
 L_j(v)=\frac{1}{N}\left(-a_N+
 2\sum_{\substack{1\le\ell<N\\\ell\ {\rm odd}}}
 (a_\ell\cos(\ell\sigma_j)+b_\ell\sin(\ell\sigma_j))\right).
 \tag{1}
$$
The odd integers $1,3,\ldots,N-2$ and their negatives give each nonzero residue modulo $N$ exactly once. Indeed a coincidence between a positive and a negative residue would require two odd positive integers to sum to the odd integer $N$. The functionals are the cardinal trigonometric interpolation coordinates on the regular polygon $\Sigma$. Fourier orthogonality therefore gives
$$
 1+2\sum_{\substack{1\le\ell<N\\\ell\ {\rm odd}}}
 \cos\!\left(\frac{2\pi\ell(q-j)}{N}\right)=N\mathbf 1_{q=j},
 \qquad L_j(\mathsf m_k(\sigma_q))=\delta_{jq}.
$$
Consequently the $N$ vectors $\mathsf m_k(\sigma_q)$ form a basis for $V$, with
$$
 v=\sum_j L_j(v)\mathsf m_k(\sigma_j),\qquad \sum_j L_j(v)=-a_N.
$$
Thus $F$ is a simplex. Whenever all $L_j(v)>0$, let $S=\sum_j L_j(v)>0$. The point $v/S$ belongs to the relative interior of $F$; any larger multiple of $v$ violates the supporting inequality on the highest-frequency cosine coordinate. Since $0$ lies in the interior of the orbitope, $v/S$ is its unique boundary point on the positive ray through $v$. The corresponding lift is
$$
 \iota(p(v))=\sum_{j=0}^{N-1}\frac{L_j(v)}{S}\delta_{\sigma_j}.
 \tag{2}
$$
In particular it charges every angle in $\Sigma$.


### Perturbing a missing vertex.

Formula (1) also defines a linear functional on the whole ambient space by ignoring the last sine coordinate. Since $\sigma_0=\pi$, for $t\notin\pi\mathbb Z$,
$$
\begin{split}
 L_0(\mathsf m_k(t))
 &= -\frac{\cos(Nt)+2\sum_{\substack{1\le\ell<N\\\ell\ {\rm odd}}}\cos(\ell t)}{N}\\
 &= -\frac{\sin(Nt)\cot t}{N}.
\end{split}
\tag{3}
$$
Indeed, $2\sum_{\ell=1,3,\ldots,N-2}\cos(\ell t)=\sin((N-1)t)/\sin t$, and adding $\cos(Nt)$ yields the final expression. At integer multiples of $\pi$, the original finite sum, rather than the cotangent formula, defines the value. At $t=0$, oddness of the curve gives $\mathsf m_k(0)=-\mathsf m_k(\pi)$, so $L_j(\mathsf m_k(0))=-\delta_{j0}$.

The regular polygon $\Sigma$ has diameter $\pi(N-1)/N=d_0$. Delete $\pi$ and denote the remaining set by $\Sigma_*$. This set is symmetric under $t\mapsto -t$, and its two points closest to $0$ are $\pm\theta_0$, where $\theta_0=\pi/N$. Every vertex of $\Sigma_*$, including these two, lies at distance at most $\pi-2\pi/N<d_0$ from $0$. Thus $\Sigma_*\cup\{0\}$ has diameter at most $d_0$.

For a small $\delta>0$, move the two vertices $\pm\theta_0$ to $\pm(\theta_0+\delta)$, leaving the other vertices unchanged. Require
$$
 2\delta<r-d_0,\qquad
 \delta<\min\{\pi/N,\ \pi/2-\theta_0\}.
 \tag{4}
$$
The bounds are positive for every $N\ge3$. The points remain distinct and different from $0$. Let $\mu_\delta$ be the uniform probability measure on the $N-1$ resulting points. Its moment vector belongs to $V$ because all sine moments vanish by reflection symmetry.

At $\delta=0$, the coordinates $L_j(\mathsf m_k(\mu_0))$ for $j\ne0$ equal $1/(N-1)$, and the coordinate for $j=0$ vanishes. By continuity, choose $\delta$ small enough that the former remain positive. By (3), the latter becomes
$$
 A_\delta:=L_0(\mathsf m_k(\mu_\delta))
 =\frac{2\sin(N\delta)\cot(\theta_0+\delta)}{N(N-1)}>0.
$$
This sign follows from $0<N\delta<\pi$ and $0<\theta_0+\delta<\pi/2$. Only the two moved vertices contribute to $A_\delta$, and their contributions are equal.

Now let
$$
 \mu=(1-\varepsilon)\mu_\delta+\varepsilon\delta_0,
 \qquad 0<\varepsilon<\frac{A_\delta}{1+A_\delta}.
$$
All face coordinates of $\mathsf m_k(\mu)\in V$ remain positive. For $j\ne0$ they are multiplied by $1-\varepsilon$, as $L_j(\mathsf m_k(0))=0$; for $j=0$ the coordinate equals $(1-\varepsilon)A_\delta-\varepsilon>0$. In particular the moment vector is nonzero, and (2) shows that the lifted radial projection has support exactly $\Sigma$.

The $N$ input support points are obtained from $\Sigma_*\cup\{0\}$ by moving at most two points a distance $\delta$. The triangle inequality, also for pairs involving $0$, gives input diameter at most $d_0+2\delta<r$. The lifted measure has support diameter exactly $d_0$. The union contains the antipodes $0$ and $\pi$, so its diameter is $\pi$. Every convex interpolation with both coefficients positive has this full union as its support, and $r<\pi$. This proves all assertions.
$\square$

## Related Work
Bush's earlier master's thesis [3, Conjecture 4.4.7] developed the homotopy strategy. Adams, Bush and Frick [1] formulate the exact diameter equality and show in Theorem 23 why it would imply that their linear interpolation is a homotopy. Their proof covers the first range $k=1$ and the critical scale $r=2\pi/3$ for $k=2$ (Proposition 30). Our result excludes all higher open bands, but makes no new assertion at their critical endpoints.

The homotopy types themselves were subsequently determined by Moy [4]. His construction uses other homotopies, including deformations with moving support points. The counterexamples above refute the specific fixed-support linear interpolation, not the homotopy-type theorem or the possible existence of another homotopy for the radial map. The original paper already supplies the facial inclusion of the orbitope, drawing on the centrally symmetric polytope and face literature [5, 6]; the finite Fourier inversion here is elementary. The essential step is a perturbation that makes the missing antipodal vertex acquire positive mass under radial projection. The distinct Čech assertion in Bush's 2021 dissertation is not addressed.

## AI Usage
OpenAI Dot developed the counterexample and its general proof, and examined the relevant literature.

## AI Reviewers
A separate OpenAI Dot researcher independently checked the original question, the complete argument, and relevant prior work.


## References

1. Henry Adams, Johnathan Bush and Florian Frick. *Metric Thickenings, Borsuk–Ulam Theorems, and Orbitopes*. Mathematika 66(1), 79–102 (2020). [arXiv:1907.06276](https://arxiv.org/abs/1907.06276); [DOI](https://doi.org/10.1112/mtk.12010).
2. Johnathan E. Bush. *Topological, geometric, and combinatorial aspects of metric thickenings*. PhD dissertation, Colorado State University (2021). [Thesis](https://people.clas.ufl.edu/henry-adams/files/JohnBush_PhdThesis2021.pdf); [DOI](https://doi.org/10.25675/3.03624).
3. Johnathan E. Bush. *Vietoris–Rips thickenings of the circle and centrally-symmetric orbitopes*. Master's thesis, Colorado State University (2018). [Thesis](https://people.clas.ufl.edu/henry-adams/files/JohnBush_MastersThesis2018.pdf).
4. Michael Moy. *Vietoris–Rips metric thickenings of the circle*. Journal of Applied and Computational Topology 7(4), 831–877 (2023). [arXiv:2206.03539](https://arxiv.org/abs/2206.03539); [DOI](https://doi.org/10.1007/s41468-023-00130-z).
5. Alexander Barvinok and Isabella Novik. *A centrally symmetric version of the cyclic polytope*. Discrete & Computational Geometry 39, 76–99 (2008). [DOI](https://doi.org/10.1007/s00454-007-9034-x).
6. Cynthia Vinzant. *Edges of the Barvinok–Novik orbitope*. Discrete & Computational Geometry 46(3), 479–487 (2011). [DOI](https://doi.org/10.1007/s00454-011-9351-y).
