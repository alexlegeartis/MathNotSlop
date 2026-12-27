# Unitary Gerschgorin intersections can exceed the norm by order √n (1997)

[Original source](https://pdfs.semanticscholar.org/90f1/aa89a967eb666c6beea2476841ac5fea5965.pdf#page=11). Complete negative answer to Question 3, printed p.437, with sharp dimensional order; the general-containment clause of Question 2 follows negatively and is not counted as another whole original question. No characterization for arbitrary individual A, exact optimal multiplicative constant, or least counterexample dimension.

For a complex matrix $A=(a_{ij})\in M_n(\mathbb C)$, write
$$
 G(A)=\bigcup_{i=1}^n
 \left\{z:|z-a_{ii}|\le\sum_{j\ne i}|a_{ij}|\right\},
 \qquad Z(A)=\bigcap_{U\in U(n)} G(U^*AU).
$$
Here $G(A)$ is the union of the ordinary row discs, not their convex hull and not a symmetrized row-column construction. The notation $\|A\|$ denotes the operator norm for the Euclidean vector norm. The numerical range is $W(A)=\{x^*Ax:\|x\|_2=1\}$. By the Gerschgorin theorem, $Z(A)$ is nonempty and compact and contains the spectrum.

### Theorem
There is an absolute constant $b>0$ such that, for every sufficiently large $n$, there exists a complex $n$-by-$n$ contraction $B$ with
$$
 \{z:|z|\le b\sqrt n\}\subset Z(B).
$$
For all $n$ and all $A$,
$$
 Z(A)\subset\{z:|z|\le\sqrt n\|A\|\}.
$$
In particular, writing
$$
 M_n=\sup_{A\ne0}
       \frac{\max\{|z|:z\in Z(A)\}}{\|A\|},
$$
we have $M_n=\Theta(\sqrt n)$.

### A basis-uniform row-sum criterion
For a matrix $C$ let $L(C)=\sum_{i\ne j}|c_{ij}|$. If $\|A\|\le K$ and
\begin{equation}\label{criterion}
 \inf_{U\in U(n)} L(U^*AU)\ge n(R+K),
\end{equation}
then in every orthonormal basis some row has off-diagonal sum at least $R+K$. The modulus of its diagonal entry is at most $K$, so the whole centered disk of radius $R$ lies in its row disc. Therefore~\eqref{criterion} implies $\{z:|z|\le R\}\subset Z(A)$.

### A bounded random matrix
Let the entries of $A$ be independent complex Gaussian variables with planar density $(n/\pi)e^{-n|z|^2}$. The joint density is proportional to $e^{-n\operatorname{tr}(A^*A)}$, so the law is invariant under unitary conjugation.

A Euclidean $1/4$-net of the unit sphere of $\mathbb C^n$ can be chosen with at most $9^{2n}$ points by packing disjoint radius-$1/8$ balls in a ball of radius $9/8$ in real dimension $2n$. For fixed unit vectors $x,y$, $y^*Ax$ is a complex Gaussian of variance $1/n$, and
$$
 \mathbb P(|y^*Ax|>t)=e^{-nt^2}.
$$
Approximating $x,y$ by the net points incurs an error of at most $\|A\|/2$. Hence $\|A\|$ is at most twice the maximum of $|y^*Ax|$ over net pairs. The union bound gives
\begin{equation}\label{normbound}
 \mathbb P(\|A\|>8)\le 9^{4n}e^{-16n}\longrightarrow0.
\end{equation}

### Small-ball estimate
Put $m=n(n-1)$. For any fixed unitary $U$, the off-diagonal entries of $U^*AU$ are $m$ independent complex Gaussian variables. Their joint density is bounded by $(n/\pi)^m$. The volume of the complex one-norm ball of radius $t$ is
$$
 (2\pi)^m
 \int_{\substack{r_i\ge0\\\sum r_i\le t}}\prod_{i=1}^m r_i\,dr_i
 =\frac{(2\pi)^m t^{2m}}{(2m)!}.
$$
The simplex integral follows, for example, by successive elementary beta integrals. Therefore
$$
 \mathbb P(L(U^*AU)\le t)
 \le\frac{(2n)^m t^{2m}}{(2m)!}.
$$
Use $(2m)!\ge(2m/e)^{2m}$ and substitute $t=2cn^{3/2}$ with $c>0$. For $n\ge2$,
\begin{equation}\label{smallball}
 \mathbb P(L(U^*AU)\le2cn^{3/2})
 \le\left(\frac{2e^2c^2n^4}{m^2}\right)^m
 \le (8e^2c^2)^m.
\end{equation}

### Uniformity over the unitary group
For any $\delta>0$, there is an operator-norm $\delta$-net of $U(n)$ with at most $(1+2\pi/\delta)^{n^2}$ elements. Indeed every unitary is $e^{iH}$ for a Hermitian matrix $H$ with $\|H\|\le\pi$. The Hermitian matrices form a real $n^2$-dimensional normed space, whose radius-$\pi$ ball has a $\delta$-net of the stated size by the same volume argument. The map $H\mapsto e^{iH}$ is $1$-Lipschitz in operator norm on Hermitian matrices, since
$$
 e^{iH}-e^{iK}
   =i\int_0^1 e^{i(1-s)H}(H-K)e^{isK}\,ds.
$$
All exponential factors are unitary.

If $\|A\|\le8$ and $U,V$ are unitary, Cauchy--Schwarz and the Frobenius norm bound yield
$$
\begin{split}
 |L(U^*AU)-L(V^*AV)|
 &\le n\|U^*AU-V^*AV\|_F\\
 &\le n^{3/2}\|U^*AU-V^*AV\|\\
 &\le16n^{3/2}\|U-V\|.
\end{split}
$$
Choose $\delta=c/16$. On the event $\|A\|\le8$, if some $U$ has $L(U^*AU)<cn^{3/2}$, a net point $V$ satisfies $L(V^*AV)<2cn^{3/2}$. The net bound and~\eqref{smallball} give
\begin{equation}\label{union}
 \mathbb P\bigl(\|A\|\le8,\ \inf_U L(U^*AU)<cn^{3/2}\bigr)
 \le (1+32\pi/c)^{n^2}(8e^2c^2)^{n^2-n}.
\end{equation}
Fix $c>0$ so small that $(1+32\pi/c)8e^2c^2<1$. The logarithm of the right side divided by $n^2$ converges to the strictly negative logarithm of this product; consequently~\eqref{union} converges to zero. No independence across different unitaries is assumed.

Combining~\eqref{normbound} and~\eqref{union}, with probability tending to one as $n$ grows, $\|A\|\le8$ and $\inf_U L(U^*AU)\ge cn^{3/2}$. For all sufficiently large $n$, criterion~\eqref{criterion} shows that $Z(A)$ contains the centered disk of radius $c\sqrt n-8$. Set $B=A/8$. Then $\|B\|\le1$, and $Z(B)$ contains the centered disk of radius $c\sqrt n/8-1$, which contains the disk of radius $b\sqrt n$ for $b=c/16$ and sufficiently large $n$.

### The matching upper bound
For any point $z$ in the $i$-th disc of $G(A)$,
$$
 |z|\le |a_{ii}|+\sum_{j\ne i}|a_{ij}|
 \le\sqrt n\left(\sum_j|a_{ij}|^2\right)^{1/2}
 \le\sqrt n\|A\|.
$$
The claimed upper bound follows for $Z(A)$; together with the lower construction this proves $M_n=\Theta(\sqrt n)$.

### Consequences and related work
For large enough $n$, the contraction $B$ has $Z(B)$ extending outside the unit disk. This fully refutes Question~3. Since $W(B)\subset\{z:|z|\le\|B\|\}$, it also refutes the universal containment clause of Question~2, by an arbitrarily large factor. We do not give a per-matrix characterization for the first clause of Question~2, or a sharp multiplicative constant or least counterexample dimension.

Chang, Gau, Wang and Wu (see chang) explicitly discuss the earlier question, but use the convex hull of discs with symmetrized off-diagonal row and column sums. Their results on equality with the numerical range concern that different region, whose intersection contains the numerical range, rather than the intersection of ordinary row-disc unions considered here. The same-year dissertation cited in (see zmz) could not be inspected in full.

## AI Usage

An OpenAI research agent derived the dimension-sharp Gaussian small-ball and unitary metric-entropy proof, and inspected the original question and related literature.

## AI Reviewers

An independent OpenAI mathematical reviewer checked the rendered primary Questions 2–3, the exact ordinary row-disc scope, the Gaussian density and simplex-volume estimates, the operator-norm unitary net, and the resulting dimension order. No formal verification is claimed.
