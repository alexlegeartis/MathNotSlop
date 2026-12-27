::: slopquestion
Can Hermitian symmetry be removed from the hypothesis of Theorem 6, or can it always be achieved by composing the isometric identification with an onto isometry?
:::

Use the Hermitian pairing $\langle x,y\rangle=x^*y$. Set $$R=2^{1/4},\quad U=\frac1{\sqrt2}\begin{pmatrix}1&-1\\1&1\end{pmatrix},
 \quad J=U^2,\quad D=\operatorname{diag}(1,-1).$$ Then $U^4=-I$, $U^*=-UJ$, and $$\operatorname{Re}\langle Ux,x\rangle=|x|^2/\sqrt2,\qquad
 |\langle Ux,x\rangle|^2=
 \frac{|x|^4+4(\operatorname{Im}\bar x_1x_2)^2}{2}.$$ For relative conjugation, $|\langle Ux,\bar x\rangle|=|x_1^2+x_2^2|/\sqrt2\le |x|^2/\sqrt2$.

# An exact seed

Take $z=(6+2i,3i)$ and $w=(-2-2i,-4+5i)$. Let $S$ be the convex hull of all phase multiples of $Re_1,Re_2,Rz/8,Rw/8$ and their $J$ and conjugation images. This compact convex set contains a neighborhood of zero. It is invariant under $J$, conjugation and phases. We verify $$|\langle Ux,y\rangle|\le1\quad(x,y\in S).$$ By separate convexity it suffices to check orbit vectors. Axes against axes give one; against the other vectors the squared numerators of $|v_1\pm v_2|/8$ are at most $61$ and $53$ for $z,w$. For $M=\sqrt2 U$ put $b(a,c)=a^*Mc$ and take $a,c$ from the four-vector orbits of $z,w$, in order $v,Jv,\bar v,J\bar v$. Direct integer arithmetic gives the common squared-modulus matrix for each self orbit: $$\begin{pmatrix}3697&3697&1105&1105\\3697&3697&1105&1105\\
1105&1105&3697&3697\\1105&1105&3697&3697\end{pmatrix}.$$ For cross orbit $z,w$ the matrix is $$\begin{pmatrix}833&1377&3425&3969\\1377&833&3969&3425\\
3425&3969&833&1377\\3969&3425&1377&833\end{pmatrix};$$ the reversed cross matrix is obtained by swapping adjacent rows or columns, since $U^*=-UJ$. All entries are below $64^2$. Scaling by $R/8$ cancels the $\sqrt2$, proving the pairing bound. In contrast, $b(z,DJw)=-11-64i$; since $M^*D=MDJ$ this gives $$|\langle U(Rz/8),D(Rw/8)\rangle|^2=4217/4096>1.$$ No set satisfying the pairing bound and containing $S$ is invariant under $D$.

# Twisted polarity

Let $K$ be an inclusion-maximal circular convex body containing $S$, invariant under $J$ and conjugation, and satisfying the pairing bound. Such a body exists: all candidates are inside the bounded set $U^{-1}S^\circ$, where $K^\circ=\{y:|\langle y,x\rangle|\le1,\ x\in K\}$; an increasing chain has a closed-union upper bound satisfying the same conditions. We have $UK\subset K^\circ$.

If $x\in U^{-1}K^\circ$, all its orbit points obey the constraint against old points of $K$ in either order (use $U^*=-UJ$ and $J$-invariance). Put $q=|\langle Ux,x\rangle|$. If $q\le1$, orbit points also obey the constraint among themselves: reducing by phases and $J$ gives odd powers of $U$, hence $\pm U$ or $\pm U^*$; their unconjugated self modulus is $q$, and the relative conjugate modulus is at most $|x|^2/\sqrt2\le q$. Adjoining the orbit and taking its convex hull therefore forces $x\in K$ by maximality. If $q>1$, the point $x'=x/\sqrt q$ belongs to $U^{-1}K^\circ$ and has self modulus one, so $x'\in K$. But $|\langle Ux,x'\rangle|=\sqrt q>1$, a contradiction. Thus $UK=K^\circ$.

# No Hermitian identification

Equip $\mathbb C^2$ with the Minkowski norm of $K$. The conjugate-linear map $\Phi(x)=\langle Ux,\cdot\rangle$ identifies this space isometrically with its complex-linear dual, and its diagonal has strictly positive real part for $x\ne0$. The real slice of $K$ equals the diamond $\Delta=\operatorname{conv}\{\pm Re_1,\pm Re_2\}$: it contains $\Delta$, and $U\Delta=\Delta^\circ$ in the real plane, so testing against $\Delta$ in the pairing bound yields the reverse inclusion. Thus the parallelogram law fails.

Every $x\in K$ has $|x|\le R$. At equality the self-pairing formula gives $\operatorname{Im}\bar x_1x_2=0$, so a phase makes $x$ real. Its real representative belongs to $\Delta$, and only diamond vertices have radius $R$. Hence the maximal-radius point set comprises precisely the two coordinate-axis circles.

Any complex-linear onto norm isometry $T$ is Euclidean unitary. Indeed the Lebesgue second moment $\int_K xx^*dx$ is positive definite, real symmetric by conjugation and scalar by $J$-invariance. The change of variables under $T$ (whose real determinant has modulus one by volume preservation) proves unitarity. Preserving the maximal-radius circles makes $T$ monomial. If $\Phi\circ T$ is Hermitian then $UT=(UT)^*$. For diagonal $T=\operatorname{diag}(\alpha,\beta)$ this forces $\alpha,\beta\in\{\pm1\}$ with $\beta=-\alpha$, i.e. $T=\pm D$. For antidiagonal $T=\left(\begin{smallmatrix}0&\beta\\\alpha&0\end{smallmatrix}\right)$ it forces $\alpha=\beta=\pm1$, i.e. $T=\pm JD$. None is a norm isometry because $J,-I$ are isometries but $D$ is not. Any Hermitian isometric dual identification is conjugate-linear by symmetry and functional linearity, so would be $\Phi\circ T$ for just such an onto complex-linear isometry. This is impossible.

The earlier self-duality examples and the authors' stronger Birkhoff--James condition are distinct. The exact question appears in the 2009 preprint, not the shortened 2011 final version [@crj].

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the circular polar-completion argument and constructed the finite asymmetry seed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the polarity completion, duality convention, second-moment symmetry argument and Gaussian-integer certificate.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
