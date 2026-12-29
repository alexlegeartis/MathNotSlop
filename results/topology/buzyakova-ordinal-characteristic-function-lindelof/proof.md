# A Lindelöf criterion for characteristic-function spaces on ordinal subspaces (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

December 29, 2026

## Abstract

For a subspace $X$ of an ordinal, the space $C_p(X,2)$ of continuous two-valued functions is Lindelöf if and only if $X$ is first countable and its derived set has countable extent. The sufficiency follows by replacing isolated gaps with countably many markers per derived point and parametrizing the remaining choices by a compact Boolean cube. This answers Question 3.3 of Buzyakova (2006) affirmatively.

## Original question

Let $2=\{0,1\}$ with the discrete topology, and let $C_p(X,2)$ be the set of continuous maps from $X$ to $2$, with the topology of pointwise convergence. Write $X'$ for the set of nonisolated points of $X$. A space has countable extent if all its closed discrete subspaces are countable. For ordinal subspaces, Buzyakova proved in Theorem 2.9 that first countability and countable extent of $X$ imply Lindelöfness of $C_p(X,2)$ [1]. Her Theorem 3.2 establishes that first countability of $X$ and countable extent of $X'$ are necessary. She asked whether these necessary conditions suffice.

> Let $X$ be a first-countable subspace of an ordinal and let the derived set $X'$ have countable extent. Is $C_p(X,2)$ Lindelöf?
>
> Buzyakova, Question 3.3, p. 607 [1], [journal PDF p. 9](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0604/buzyrau.pdf#page=9).

## Result and proof

**Theorem.** For every subspace $X$ of an ordinal, $C_p(X,2)$ is Lindelöf if and only if $X$ is first countable and $X'$ has countable extent.

Necessity is Theorem 3.2 of [1]. We prove sufficiency. Assume that $X$ is first countable and that $D=X'$ has countable extent. If $D=\varnothing$, then $X$ is discrete and $C_p(X,2)=2^X$ is compact. This includes $X=\varnothing$.

We use the inherited ordinal order, not an assumption that $X$ is order-complete. Every point $w\in X$ has a local base of relative left intervals $X\cap(\beta,w]$ ($\beta<w$), allowing $X\cap[0,w]$ at the lower endpoint. These intervals are open in the relative topology. Consequently, a sequence converging to $w$ is eventually at most $w$ and eventually above every ordinal $\beta<w$.

### Isolated gaps and markers
Let $T=\{x\in X:D\cap[x,\infty)=\varnothing\}$ be the isolated tail. For $x\notin T$ put
$$
 r(x)=\min\bigl(D\cap[x,\infty)\bigr).
$$
The root $r(x)$ exists by well-ordering and $r(z)=z$ for $z\in D$. The set $T$ is open, as all its points are isolated; its complement is open since each $x\notin T$ belongs to the relative open initial segment $X\cap[0,r(x)]$ disjoint from $T$.

For $z\in D$ define $G_z=\{x\in X\setminus(T\cup D):r(x)=z\}$ and $H_z=G_z\cup\{z\}$. Every $G_z$ consists of isolated points below $z$. The sets $H_z$ are pairwise disjoint and convex in the inherited order of $X$. If $z<z'$, then every point of $H_z$ is below every point of $H_{z'}$, since $x\le z\in D$ implies $r(x)\le z$ whenever $r(x)$ is defined.

If $G_z$ is nonempty, fix $u\in G_z$. There is no derived point in $[u,z)$, and $X\cap(u,z)\subseteq G_z$. Because $z$ is nonisolated, every sufficiently small left neighborhood of $z$ meets $G_z$ below $z$. A decreasing countable local base at $z$ therefore permits a strictly increasing sequence
$$
 y_{z,1}<y_{z,2}<\cdots<z,\qquad
 y_{z,j}\in G_z,\qquad y_{z,j}\longrightarrow z.
$$
At each stage choose a point in the next neighborhood above $u$ and the preceding marker. This sequence is cofinal in $G_z$. Define the layers
$$
\begin{aligned}
 A_{z,1}&=\{x\in G_z:x\le y_{z,1}\},\\
 A_{z,j}&=\{x\in G_z:y_{z,j-1}<x\le y_{z,j}\}
      \quad(j\ge2).
\end{aligned}
$$
They are disjoint convex sets partitioning the gap. If $x\in A_{z,j}$, let $m(x)=y_{z,j}$ be its marker. Thus $x\le m(x)<r(x)$. Empty gaps require no markers or layers. Let
$$
 Y=D\cup\{y_{z,j}:G_z\ne\varnothing,\ j\ge1\}.
$$
It is a first-countable ordinal subspace.

We will use a simple order property of the two families of disjoint convex sets, namely the fibers $H_z$ and the layers $A_{z,j}$. For any ordinal $\beta$, at most one member of either family meets both $\{x:x\le\beta\}$ and $\{x:x>\beta\}$. Indeed, distinct disjoint nonempty convex subsets of a linear order are ordered with every point of one below every point of the other.

### Countable extent of the marker space
Suppose an uncountable closed discrete $C\subseteq Y$ existed. Each $z\in D$ has at most countably many points of $Y$ in $r^{-1}(z)$, so $r(C)$ is uncountable. Since $D$ has countable extent, $r(C)$ has an accumulation point $w\in D$; otherwise it would be itself closed discrete. First countability and the Hausdorff property yield distinct $z_n\in r(C)\setminus\{w\}$ with $z_n\to w$.

Choose $x_n\in C$ satisfying $r(x_n)=z_n$. These points are distinct, and eventually $x_n\le z_n\le w$. For each $\beta<w$, eventually $z_n>\beta$. If also $x_n\le\beta$, then the fiber $H_{z_n}$ meets both sides of $\beta$, which is possible for at most one of the distinct $z_n$. It follows that eventually $x_n>\beta$, hence $x_n\to w$ in $Y$. This contradicts closed discreteness of $C$. Thus $Y$ has countable extent, and Theorem 2.9 of [1] makes $C_p(Y,2)$ Lindelöf.

### A continuous parametrization
The product $K=2^{X\setminus D}$ is compact. Identify $2$ with the field $\mathbb F_2$ for the following arithmetic. For $g\in C_p(Y,2)$ and $a=(a_x)_{x\in X\setminus D}\in K$, define $\Phi(g,a)=h$ by
$$
 h(x)=
 \begin{cases}
  g(x),&x\in D,\\
  a_x,&x\in T,\\
  g(r(x))+a_x\bigl(g(m(x))+g(r(x))\bigr),
       &x\in G_z,\ z\in D .
 \end{cases}
 \tag{1}
$$
We first verify that $h$ is continuous. All points outside $D$ are isolated. At $w\in D$, consider a sequence $x_n\to w$. Eventually $x_n\le w$, so $x_n\notin T$. Terms in $D$ satisfy $h(x_n)=g(x_n)\to g(w)$. For terms belonging to gaps, we have
$$
 x_n\le m(x_n)<r(x_n)\le w.
$$
Hence their markers and roots converge to $w$ in $Y$. Since $g$ is continuous into a discrete space, their two $g$-values eventually both equal $g(w)$, and (1) gives $h(x_n)=g(w)$ regardless of $a$. The same conclusion holds for mixed sequences, proving continuity by first countability. Formula (1) uses only finitely many $g$- and $a$-coordinates for each $x$, so $\Phi:C_p(Y,2)\times K\to C_p(X,2)$ is continuous in the pointwise topologies.

### Surjectivity
Let $f\in C_p(X,2)$. Set $g(z)=f(z)$ on $D$. For each layer define a bit
$$
 e_{z,j}=
 \begin{cases}
  1,& f(x)\ne f(z)\text{ for some }x\in A_{z,j},\\
  0,& f(x)=f(z)\text{ for all }x\in A_{z,j}.
 \end{cases}
$$
Put $g(y_{z,j})=f(z)+e_{z,j}$. Thus the marker value records whether its layer needs any individual adjustment, relative to the value at the root; it need not be the restriction of $f$.

We claim that $g$ is continuous. Its markers are isolated. Let $y_n$ be any sequence of markers converging to $w\in D$. Eventually $y_n<w$, and the roots $z_n=r(y_n)$ satisfy $y_n\le z_n\le w$, so $z_n\to w$. If infinitely many corresponding bits were $1$, pass to those terms and choose $x_n$ in the layer of $y_n$ with $f(x_n)\ne f(z_n)$. For each $\beta<w$, we eventually have $y_n>\beta$. If $x_n\le\beta$, the layer of $y_n$ meets both sides of $\beta$. There is at most one such layer, and its sole marker, being different from $w$, cannot occur infinitely often in the convergent sequence $y_n$. Therefore eventually $x_n>\beta$; together with $x_n\le y_n\le w$, this gives $x_n\to w$. Continuity of $f$ into $2$ now implies $f(x_n)=f(w)=f(z_n)$ eventually, a contradiction. Hence the bits are eventually $0$, and $g(y_n)=f(z_n)\to f(w)=g(w)$. For a sequence in $D$, continuity follows directly from $g|_D=f|_D$. These two cases also cover mixed sequences, so $g\in C_p(Y,2)$.

Finally choose $a_x=f(x)$ for $x\in T$ and $a_x=f(x)+f(r(x))$ on each gap. If $e_{z,j}=0$, all the values of $f$ on $A_{z,j}$ equal $f(z)$; if $e_{z,j}=1$, then $g(m(x))+g(r(x))=1$ there. In either case (1) equals $f(x)$, and equality on $D$ and $T$ is immediate. Thus $\Phi$ is onto.

### Conclusion
The product of a Lindelöf space and a compact space is Lindelöf. Indeed, given an open cover of the product, each vertical compact fiber is covered by finitely many members. The tube lemma gives a neighborhood of its first coordinate over which these same members cover the entire fiber. Lindelöfness of the first factor selects countably many such neighborhoods and therefore countably many cover members. Applying this to $C_p(Y,2)\times K$ and then taking its continuous image under $\Phi$ proves the sufficiency.

The extension beyond Theorem 2.9 is genuine. Take $X$ to be the successor ordinals below $\omega_1\cdot\omega$, together with the point $\omega_1\cdot\omega$. All successors are isolated, and $\omega_1\cdot\omega$ has a countable local base and is the sole nonisolated point of $X$. Thus $X'$ has countable extent, whereas the successors below $\omega_1$ form an uncountable closed discrete subspace of $X$. The earlier sufficient condition does not apply to $X$, but the theorem does.

## Related Work

Buzyakova's earlier result for first-countable countably compact ordinal subspaces concerns real-valued function spaces [2]. Theorem 2.9 of [1] is the sufficient condition used here; Theorem 3.2 supplies the necessary condition. The marker construction above permits $X$ itself to have uncountable extent.

Bernal-Santos and Tamariz-Mascarúa [3] studied the stronger Menger property of $C_p(X,2)$. In the ordinal case their characterization retains Lindelöfness as a separate hypothesis and requires countable compactness, not countable extent, of the derived set. In his October 2015 thesis, Bernal-Santos [4, Theorem 2.32, p. 27] gives the corresponding criterion for finite powers and explicitly restates Buzyakova's Question 3.3 on p. 29, before asking a related Menger question. The thesis provides a direct later record of the precise question considered here. The subsequent Menger-property paper of Sakai [5] is related through its available abstract; its full text was not recovered for the priority comparison.

Jafari's October 2026 preprint [6] ([author PDF](https://www.researchgate.net/profile/Saeid-Jafari-7/publication/416902148_On_Questions_of_Arhangelskii_and_Buzyakova/links/6adfabe31ad3626457d6aace/On-Questions-of-Arhangelskii-and-Buzyakova.pdf)) concerns condensations of locally compact spaces and topological groups onto separable compact spaces and compact groups (Questions 2.7 and 2.8), not the ordinal characteristic-function criterion. The 2006 question and the relevant prior theorems are identified above; an absolute claim of historical priority is not made.

## AI Usage

OpenAI Dot led the mathematical derivation, source search and preparation of this note.

## AI Reviewers

Two independent OpenAI Dot agents checked the mathematical argument, the exact 2006 question, and relevant earlier literature. The second review was blinded to the first review and its verdict. Neither review found a mathematical defect; the first also recovered the full 2015 thesis and the 2026 preprint cited above. This note does not claim a formal proof-assistant verification.

## References

1. R. Z. Buzyakova, [Spaces of continuous characteristic functions](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0604/buzyrau.pdf), *Commentationes Mathematicae Universitatis Carolinae* **47**(4) (2006), 599–608.
2. R. Z. Buzyakova, [In search for Lindelöf $C_p$'s](https://dml.cz/bitstream/handle/10338.dmlcz/119443/CommentatMathUnivCarolRetro_45-2004-1_11.pdf), *Commentationes Mathematicae Universitatis Carolinae* **45**(1) (2004), 145–151.
3. D. Bernal-Santos and Á. Tamariz-Mascarúa, The Menger property on $C_p(X,2)$, *Topology and its Applications* **183** (2015), 110–126. [doi:10.1016/j.topol.2014.12.022](https://doi.org/10.1016/j.topol.2014.12.022).
4. D. Bernal-Santos, [The Menger and Rothberger properties in $C_p(X,2)$](https://tesiunamdocumentos.dgb.unam.mx/ptd2015/octubre/0736543/0736543.pdf), PhD thesis, Universidad Nacional Autónoma de México, October 2015.
5. M. Sakai, Remarks on the Menger property of $C(X,2)$, *Topology and its Applications* **258** (2019), 32–46. [doi:10.1016/j.topol.2019.02.059](https://doi.org/10.1016/j.topol.2019.02.059).
6. S. Jafari, On Questions of Arhangelskii and Buzyakova, preprint, October 26, 2026. [doi:10.13140/rg.2.2.23973.87520](https://doi.org/10.13140/rg.2.2.23973.87520).
