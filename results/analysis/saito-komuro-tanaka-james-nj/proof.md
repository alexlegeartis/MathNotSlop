#### The conjecture.

For a real normed space $X$ with unit sphere $S_X$ and dimension at least two, define $$J(X)=\sup_{x,y\in S_X}\min(\|x+y\|,\|x-y\|),\qquad
 C_{\mathrm{NJ}}(X)=\sup_{(x,y)\ne(0,0)}
 \frac{\|x+y\|^2+\|x-y\|^2}{2(\|x\|^2+\|y\|^2)}.$$ Let $F(s)=\sup\{C_{\mathrm{NJ}}(X):J(X)=s\}$. Saito, Komuro and Tanaka (Saito, Komuro, and Tanaka 2018, 77, Conjecture 3.7) conjectured that $F(\sqrt2)=4-2\sqrt2$. Their preceding Theorem 3.6 proves this value within the class of planar norms invariant under rotation by $\pi/2$.



**Theorem 1**. *There is a real normed plane with $J(X)=\sqrt2$ and $C_{\mathrm{NJ}}(X)>1.172>4-2\sqrt2$.*





*Proof.* Set $v_i=(\cos(i\pi/4),\sin(i\pi/4))$ for $i\bmod 8$, and define $$M=\frac{1}{1000}\begin{pmatrix}845&-490\\607&800\end{pmatrix},
 \qquad w_i=Mv_i,\qquad K=\operatorname{conv}\{v_i,w_i:i\bmod 8\}.$$ The centrally symmetric set $K$ contains the regular octagon and is therefore the unit ball of a norm. Its vertices in counterclockwise order are $p_{2i}=v_i,\ p_{2i+1}=w_i$. For each directed consecutive side every other vertex lies strictly to its left. The accompanying exact certificate checks these signs over $\mathbb Q(\sqrt2)$, checking eight sides by central symmetry.

On each of the eight edges from $v_i$ to $w_i$, take the point at the same fraction $t\in[0,1]$. The eight selected points have the form $((1-t)I+tM)v_i$. On the eight edges from $w_i$ to $v_{i+1}$ the analogous points are $((1-t)M+tR_{\pi/4})v_i$, where $R_{\pi/4}$ is the Euclidean rotation through $\pi/4$. Thus every boundary point belongs to an inscribed affine-regular octagon. For either octagon $(u_i)$, the identities $$u_i+u_{i+2}=\sqrt2\,u_{i+1},
 \qquad u_i-u_{i+2}=\sqrt2\,u_{i-1}$$ follow from the corresponding identities for $v_i$. In particular, each unit vector has a unit companion for which both sum and difference have norm $\sqrt2$. In a real normed plane the isosceles unit companion is unique up to sign (Komuro, Saito, and Tanaka 2017, Lemma 2.1); moreover $J(X)$ is the supremum of the common norm of sum and difference on isosceles unit pairs (Gao and Lau 1990). Hence $J(X)=\sqrt2$.

For every edge, the functional $$\ell_i(z)=\frac{\det(z,p_{i+1}-p_i)}{\det(p_i,p_{i+1})}$$ is bounded above by $\|z\|_K$. Put $x=v_7$ and $h=w_0/2$. The same exact certificate verifies $$\ell_{14}(x+h)>\frac{1295}{1000},\qquad
 \ell_{12}(x-h)>\frac{1125}{1000}.$$ Since $\|x\|_K=1$ and $\|h\|_K=1/2$, the defining quotient for $C_{\mathrm{NJ}}$ exceeds $((1295/1000)^2+(1125/1000)^2)/(5/2)>1.172$. The last comparison follows from $\sqrt2>1.414$. ◻



#### Scope.

The counterexample does not determine the true value of $F(\sqrt2)$. The isosceles-orthogonality description and nonsymmetric examples with $J=\sqrt2$ were already known (Komuro, Saito, and Tanaka 2017). The construction here uses two interlacing octagons to produce the stronger von Neumann–Jordan inequality.

# AI Usage

ChatGPT identified the conjecture, developed the two-octagon interpolation, searched for an explicit matrix and generated an exact integer certificate.

# AI Reviewers

An independent ChatGPT review checked the source and scope, the affine-octagon proof of the James constant, the supporting functionals and the exact arithmetic certificate.





Gao, Ji, and Ka-Sing Lau. 1990. “On the Geometry of Spheres in Normed Linear Spaces.” *Journal of the Australian Mathematical Society, Series A* 48: 101–12.





Komuro, Naoto, Kichi-Suke Saito, and Ryotaro Tanaka. 2017. “On the Class of Banach Spaces with James Constant $\sqrt{2}$, III.” *Mathematical Inequalities & Applications* 20 (3): 865–87. <https://doi.org/10.7153/mia-20-55>.





Saito, Kichi-Suke, Naoto Komuro, and Ryotaro Tanaka. 2018. “On the Structure of Banach Spaces with James Constant $\sqrt{2}$.” *RIMS Kôkyûroku* 2073: 72–79. <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2073-10.pdf>.




