For an injective linear map $T:X\to Y$ between real or complex inner product spaces, define its orthogonality defect by $$\delta(T)=\sup_{\substack{\|x\|=\|y\|=1\\x\perp y}}
   \frac{|\langle Tx,Ty\rangle|}{\|Tx\|\,\|Ty\|}.$$ Between Hilbert spaces, if $\delta(T)\le\varepsilon<1$, the isometry $U$ in the polar decomposition of $T$ satisfies $$\|T-\|T\|U\|\le (1-\sqrt{(1-\varepsilon)/(1+\varepsilon)})\,\|T\|$$ (Turnšek 2007). Turnšek (Turnšek 2010, Question 1, p. 180) asks: *“Is the Theorem 1.3 true also for unitary (pre-Hilbert) spaces?”* The answer is no, even if one asks only for the existence of an isometric embedding, with no bound on its distance to $T$.

#### An elementary counterexample to the stated estimate.

Let $H=\ell_2(\mathbb N,\mathbb F)$, with $\mathbb F=\mathbb R$ or $\mathbb C$, and let $c_{00}$ be its finitely supported vectors. Fix $0<r<1$. In $H\oplus H$ take the dense subspaces $$X=\{(u,v):u-v\in c_{00}\},\qquad
 Y=\{(a,b):a-b/r\in c_{00}\}.$$ The isomorphism $T:X\to Y$, $T(u,v)=(u,rv)$, has norm one and defect $\varepsilon=(1-r^2)/(1+r^2)$, by the two-dimensional calculation below. Equality there uses only finite-support unit vectors. The proposed estimate would give a linear isometric embedding $U:X\to Y$ with $\|T-U\|\le1-r$. Extend $U$ isometrically to $H\oplus H$. For every unit $w=(0,e_j)$ we have $\|Uw-rw\|\le1-r$. Squaring and using $\|Uw\|=\|w\|=1$ shows $Uw=w$. Thus $U$ fixes the second summand pointwise and, by preservation of orthogonality, has the form $U_1\oplus I$. For every $v\in H$ the pair $(v,v)$ lies in $X$, so its image $(U_1v,v)$ lies in $Y$. We get $$(U_1-r^{-1}I)H\subset c_{00}.$$ But $I-rU_1$ is invertible by its Neumann series since $\|rU_1\|=r<1$. This contradicts $c_{00}\ne H$.

In this example an isometry carrying $X$ onto $Y$ does exist: a fixed rotation of the two coordinates takes the line of slope $1$ to the line of slope $r$ and preserves $c_{00}\oplus c_{00}$. What fails is the required distance bound. The next construction excludes *every* linear isometric embedding.



**Theorem 1**. *Let $\mathbb F=\mathbb R$ or $\mathbb C$. There exist dense algebraic hyperplanes $X_s\subset\ell_2(\mathbb N,\mathbb F)$, indexed by $1<s<2$, with the following properties whenever $s\ne t$:*

1.  *There is no linear isometric embedding $X_s\to X_t$ and no nonzero linear map $X_s\to X_t$ preserving orthogonality.*

2.  *There is a bounded linear isomorphism $T_{s,t}:X_s\to X_t$ with $$\delta(T_{s,t})=\frac{|s^2-t^2|}{s^2+t^2}.$$*





**Lemma 1**. *In $H=\ell_2(\mathbb N,\mathbb F)$ there is a dense algebraic hyperplane $V$ containing $c_{00}$ such that if $B\in\mathcal B(H)$ and $B(V)\subset V$, then $B-\lambda I$ has finite rank for some $\lambda\in\mathbb F$.*





*Proof.* Set $\mathfrak c=2^{\aleph_0}$. There are at most $\mathfrak c$ bounded operators on $H$, as each is determined by its values on the coordinate vectors. Let $\mathcal A$ consist of those $B$ for which $B-\lambda I$ has infinite rank for every scalar $\lambda$. For each such $\lambda$, this rank is in fact $\mathfrak c$: the restriction to $\ker(B-\lambda I)^\perp$ is injective, and every infinite-dimensional separable Hilbert space has Hamel dimension $\mathfrak c$. For the latter assertion the vectors $(1,u,u^2,\ldots)$, $0<u<1$, are linearly independent by the Vandermonde determinant; the upper bound follows from cardinality.

Suppose $B\in\mathcal A$ and $W\subset H$ is a linear subspace of Hamel dimension less than $\mathfrak c$. We claim that $x+W,Bx+W$ are linearly independent for some $x$. Otherwise, with $\pi:H\to H/W$ the quotient map, $\pi Bx$ belongs to the line through $\pi x$ whenever $x\notin W$. For $w\in W$ compare $x+w$ with $x$: then $\pi Bw$ belongs to this same line for *every* $x\notin W$. As $H/W$ has dimension at least two, $\pi Bw=0$. Now $B$ induces an operator on $H/W$ that maps every vector into its own line. Applying it to two independent vectors and their sum shows that it is scalar. Thus $(B-\lambda I)H\subset W$ for some $\lambda$, contrary to its rank.

Well order $\mathcal A$ with order type its initial cardinal, and start with the zero linear functional on $c_{00}$. Before stage $\alpha$ the assigned domain $W$ has dimension at most $\max(\aleph_0,|\alpha|)<\mathfrak c$, even when the continuum is singular. For the operator $B$ at this stage, choose $x$ as above. Extend the functional by giving $x$ value $0$ and $Bx$ value $1$; independence modulo $W$ makes this consistent. Take unions at limit stages and extend the resulting functional to a linear functional $\ell$ on all of $H$ using a Hamel basis. It is not zero ($\mathcal A$ contains, for example, the unilateral shift). Its kernel $V$ is a proper hyperplane, contains $c_{00}$, and fails to be invariant under every member of $\mathcal A$. ◻





*Proof of Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a>.* Write $H=H_1\oplus H_2$ using its odd and even coordinate subspaces. Put $A_s=I_{H_1}\oplus sI_{H_2}$ and $X_s=A_s V$, with $V$ from Lemma <a href="#lem:hyperplane" data-reference-type="ref" data-reference="lem:hyperplane">1</a>. Each $X_s$ is a dense algebraic hyperplane containing $c_{00}$.

A linear isometric embedding $X_s\to X_t$ would extend to a linear isometric embedding $U:H\to H$, not necessarily onto. Then $B=A_t^{-1}UA_s$ would preserve $V$. By the lemma, $B=\lambda I+F$ with $F$ of finite rank. Consequently $U=\lambda D+G$ for $D=A_t A_s^{-1}=I_{H_1}\oplus(t/s)I_{H_2}$ and $G$ of finite rank. Since $U^*U=I$, the operator $I-|\lambda|^2D^2$ would have finite rank. Its two diagonal entries $1-|\lambda|^2$ and $1-|\lambda|^2(t/s)^2$ both occur with infinite multiplicity. They cannot both vanish.

Any nonzero linear orthogonality preserver is a scalar multiple of an isometry, without any completeness assumption. Indeed, given unit vectors $u,v$, choose $|\omega|=1$ so $\langle u,\omega v\rangle$ is real (take $\omega=1$ over $\mathbb R$). The vectors $u+\omega v$ and $u-\omega v$ are orthogonal. The real part of their image inner product is $\|Tu\|^2-\|Tv\|^2$, hence vanishes. Thus $\|Tu\|$ is constant on the unit sphere.

Finally, $T_{s,t}=D|_{X_s}$ maps $X_s$ onto $X_t$. Write $r=t/s$. For an orthonormal pair $x,y$ in $X_s$, compress $D^2$ to their span. Its matrix in this basis has diagonal entries $a,b$, an off-diagonal entry $c$, and eigenvalues $m,M$ in $[\min(1,r^2),\max(1,r^2)]$. Then $ab=mM+|c|^2$ and $2|c|\le M-m$ by the discriminant formula. It follows that $$\frac{|\langle Dx,Dy\rangle|}{\|Dx\|\,\|Dy\|}
 =\frac{|c|}{\sqrt{mM+|c|^2}}
 \le\frac{M-m}{M+m}
 \le\frac{|r^2-1|}{r^2+1}.$$ The two vectors $(e_1+e_2)/\sqrt2$ and $(e_1-e_2)/\sqrt2$ belong to $X_s$ and give equality. ◻



#### Scope.

The distortion formula is consistent with the general Hilbert-space angular-defect formula of Zhang, Chen, Hadwin and Kong (Zhang et al. 2015); the obstruction is that the isometry need not take values in the original, incomplete target. The polar isometry for the displayed diagonal operator on the completions is simply the identity. General normed-space counterexamples for Birkhoff–James orthogonality (Mojškerc and Turnšek 2010) do not give this conclusion for inner product spaces. The construction uses the axiom of choice, not the continuum hypothesis.

#### AI Usage.

OpenAI Dot developed the diagonal counterexample to the stated estimate, the invariant-hyperplane construction and its application to diagonal deformations of pre-Hilbert spaces; it derived the defect of the example and checked the original question and related literature.

#### AI Reviewers.

An independent OpenAI Dot review checked the source question, equality on the fixed summand and the Neumann-series contradiction in the elementary example, the transfinite construction, the rank argument on the quotient, the impossibility of nonsurjective and complex isometric embeddings, and the sharp angular defect in the example. No human review or proof-assistant verification is claimed.





Mojškerc, Blaž, and Aleksej Turnšek. 2010. “Mappings Approximately Preserving Orthogonality in Normed Spaces.” *Nonlinear Analysis: Theory, Methods & Applications* 73 (12): 3821–31. <https://doi.org/10.1016/j.na.2010.08.007>.





Turnšek, Aleksej. 2007. “On Mappings Approximately Preserving Orthogonality.” *Journal of Mathematical Analysis and Applications* 336: 625–31. <https://doi.org/10.1016/j.jmaa.2007.03.016>.





———. 2010. “Stability of Mappings Approximately Preserving Orthogonality and Related Topics.” In *Functional Equations, Difference Inequalities and Ulam Stability Notions*, edited by John Michael Rassias, 177–89. Nova Science Publishers.





Zhang, Ye, Yanni Chen, Don Hadwin, and Liang Kong. 2015. “AOP Mappings and the Distance to the Scalar Multiples of Isometries.” *Journal of Mathematical Analysis and Applications* 431 (2): 1275–84. <https://doi.org/10.1016/j.jmaa.2015.05.031>.




