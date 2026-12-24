# The conjectures

For a convex body $C\subset\mathbb R^n$, let $r(C)$ be the infimum of $\lambda$ admitting $B\subset C\subset B'$, where $B$ is an orthogonal rectangular parallelotope and $B'$ is a positive homothetic image of $B$ of ratio $\lambda$. Let $r'(C)$ be its variant requiring the two boxes to have the same center. Write $\mathcal M^n$ for centrally symmetric convex bodies and $r(\mathcal M^n)$, $r'(\mathcal M^n)$ for the respective suprema. On p. 117 of (Lassak 1993), Lassak conjectures $$r'(\mathcal M^n)=r(\mathcal M^n)=n$$ and proposes as an extremizer the convex hull of $n$ perpendicular common-center segments of lengths $1,2,\ldots,2^{n-1}$.

**Theorem 1**. *For every $n\ge1$, $$r'(\mathcal M^n)=r(\mathcal M^n)=n.$$ The supremum is attained by $K_R=\operatorname{conv}\{\pm R^{i-1}e_i:1\le i\le n\}$ for every $R\ge8n^2$. Only the coordinate-aligned orientations minimize its ratio. For the proposed body $K_2$, if $n\ge3$, $$r(K_2)=r'(K_2)\le n-2+\frac{\sqrt{15}}2<n.$$ For $n=1,2$ the proposed body does attain $n$.*

# Centering and the fixed-orientation ratio

Translate a centrally symmetric body $C$ to have center zero. If $z+B_0\subset C\subset z'+\lambda B_0$ for a centered box $B_0$, reflect and average the inclusions: $B_0\subset C\subset\lambda B_0$. Thus $r(C)=r'(C)$. By John’s theorem (John 1948), $C$ contains a centered ellipsoid $E$ and lies in $\sqrt n E$. The box with half-widths equal to the principal semiaxes of $E$ divided by $\sqrt n$ is contained in $E$, and its $n$-fold dilation contains $\sqrt n E$. Hence $r(C)\le n$, as already observed in (Lassak 1993).

For $a_i>0$ let $K(a)=\{x:\sum_i |x_i|/a_i\le1\}$, and put $D=\operatorname{diag}(a_i)$. For $U=(u_{ij})\in O(n)$ with columns the box directions, the smallest centered outer box of that orientation is $$B_U=U\operatorname{diag}(h_j)[-1,1]^n,\qquad
h_j=\max_i a_i |u_{ij}|.$$ A ratio $\lambda$ at this orientation is feasible precisely when $\lambda^{-1}B_U\subset K(a)$. Since the gauge of $K(a)$ is $\|D^{-1}x\|_1$, its maximum on $B_U$ occurs at a vertex. Consequently, with $$M=D^{-1}U\operatorname{diag}(h_j),\qquad
L(U)=\max_{\varepsilon\in\{-1,1\}^n}\|M\varepsilon\|_1,$$ we have $r(K(a))=r'(K(a))=\min_{U\in O(n)}L(U)$, where compactness ensures attainment. Coordinate alignment gives $L(I)=n$.

# Refuting the ratio-two example

Choose $n=3$, $a=(1,2,4)$, and the orthonormal columns $$\frac{(1,\sqrt{15},-4)^T}{4\sqrt2},\qquad
 \frac{(-4,0,-1)^T}{\sqrt{17}},\qquad
 \frac{(-\sqrt{15},17,4\sqrt{15})^T}{4\sqrt{34}}.$$ Their three pairwise products vanish. The resulting half-widths are $2\sqrt2$, $4/\sqrt{17}$ and $4\sqrt{15}/\sqrt{34}$, respectively. The matrix from the fixed-orientation calculation is $$M=\begin{pmatrix}
 1/2 &-16/17&-15/34\\
 \sqrt{15}/4&0&\sqrt{15}/4\\
 -1/2&-1/17&15/34
 \end{pmatrix}.$$ If $\varepsilon_1=\varepsilon_3$, the middle row has absolute value $\sqrt{15}/2$, and the absolute values of the other two rows sum to $1$. Otherwise, the middle row is zero and the other absolute values sum either to $1$ or to $47/17$. Thus $$L(U)=1+\frac{\sqrt{15}}2<3$$ since $47/17<1+\sqrt{15}/2$. For $n>3$, use the block diagonal orientation with this $3$-dimensional matrix followed by $I_{n-3}$. The other coordinates contribute exactly one each, proving the asserted upper bound. We do not claim this orientation is globally minimizing for $K_2$.

In dimension two, by the sign reflections of $K_2$ and signed permutations of the box axes, every orientation can be represented by angle $0\le\theta\le\pi/4$. Put $c=\cos\theta$, $s=\sin\theta$. Then $h_1=\max(c,2s)$, $h_2=2c$. For the sign vector $(1,-1)$ in the orientation formula, the norm equals $2c^2+\frac32cs$ if $s/c\le1/2$, and this is at least $2$. If $s/c\ge1/2$, the norm is $4cs+c^2-s^2$. This is $2\sin(2\theta)+\cos(2\theta)$, a concave function of $2\theta$ on $[2\arctan(1/2),\pi/2]$, with endpoint values $11/5$ and $2$. Again it is at least $2$. Coordinate alignment attains $2$. Dimension one is immediate.

# Sharpness and rigid orientations for separated axes

Let $a_i=R^{i-1}$, $R\ge8n^2$, $n\ge2$. We prove that $L(U)\le n$ forces a signed permutation matrix. Every $|M_{ij}|\le L(U)$, by choosing signs to add all contributions in row $i$. Since $h_j\ge a_k|u_{kj}|$, for $i<k$ we get $$n\ge |M_{ij}|\ge(a_k/a_i)|u_{ij}u_{kj}|
 \ge R|u_{ij}u_{kj}|.
 \tag{1}$$ So any two distinct entries in a column have absolute product $\le n/R$. A largest entry of a unit column has magnitude at least $1/\sqrt n$, and the other entries then have magnitude at most $n\sqrt n/R$. Their total squared magnitude is at most $(n-1)n^3/R^2\le1/64$. The largest entry therefore has magnitude $>1/\sqrt2$. The largest entries of different columns must occur in different rows, since each row is unit length. Permute and sign-change columns to obtain $u_{jj}>1/\sqrt2$. By (1), $$m:=\max_{i\ne j}|u_{ij}|\le\sqrt2 n/R.$$ If $m=0$, the proof is complete. Otherwise some upper triangular entry $|u_{ij}|\ge m/2$, $i<j$. Indeed if a largest off-diagonal entry $u_{ji}$ is below the diagonal, orthogonality of columns $i,j$ gives $$u_{ii}|u_{ij}|\ge u_{jj}m-(n-2)m^2,$$ and thus $|u_{ij}|\ge(1/\sqrt2-(n-2)m)m\ge m/2$ by the bound on $m$.

Put $t_j=h_j/a_j$. Then $t_j\ge u_{jj}>1/\sqrt2$ and $t_j u_{jj}=M_{jj}\le n$ imply $t_j\le\sqrt2 n$. In the upper triangular position just found, $$|M_{ij}+M_{ji}|\ge
 \left(\frac R{2\sqrt2}-\frac{\sqrt2 n}{R}\right)m
 \ge \frac R4 m,$$ where the last inequality uses $R^2\ge24n$ and $1/(2\sqrt2)>1/3$.

On the other hand $\varepsilon^TM\varepsilon\le\|M\varepsilon\|_1\le L(U)$. Average over a uniform sign vector conditioned on $\varepsilon_i\varepsilon_j$ having the sign of $M_{ij}+M_{ji}$. All other off-diagonal products have mean zero. This gives $$\begin{aligned}
 L(U)&\ge\operatorname{tr}M+|M_{ij}+M_{ji}|\\
 &\ge\sum_j u_{jj}^2+Rm/4
 \ge n-n(n-1)m^2+Rm/4>n.
\end{aligned}$$ The strict inequality follows from $n(n-1)m\le 2n^3/R\le n/4<R/4$ and $m>0$. This contradicts $L(U)\le n$. The corrected family therefore attains the sharp value, with coordinate orientations as its only minimizers.

# Scope and priority

The upper bound $n$ is from John and Lassak, not a new ellipsoidal estimate. The contributions are exact attaining examples, orientation rigidity for the separated-axis family, and the explicit counterexample to the proposed ratio-two member. Targeted literature searches found no matching proof of the two p. 117 assertions. The recent survey (Lassak and Szarek 2026), §7.4, treats a separate unrestricted problem for bodies not necessarily symmetric. Our theorem concerns orthogonal rectangular boxes, not unrestricted affine parallelotopes or affine Banach–Mazur distance, and not the reciprocal-width question on p. 116 of (Lassak 1993).

# AI Usage

OpenAI Dot identified and distinguished both conjectures, developed the exact orientation formula, found the counterexample and the sign-conditioning rigidity proof, checked relevant literature, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer passed the original source, centering reduction, exact orthonormal matrix and sign evaluation, planar case, and the separated-axis argument including all constants. No formal verification is claimed.

## References

John, Fritz. 1948. “Extremum Problems with Inequalities as Subsidiary Conditions.” In *Studies and Essays Presented to r. Courant on His 60th Birthday*, 187–204. Interscience.

Lassak, Marek. 1993. “Approximation of Convex Bodies by Rectangles.” *Geometriae Dedicata* 47: 111–17. <https://doi.org/10.1007/BF01263495>.

Lassak, Marek, and Stanisław J. Szarek. 2026. “Banach-Mazur Distance and Related Methods of Comparing Convex Bodies.” <https://arxiv.org/abs/2611.21947>.

