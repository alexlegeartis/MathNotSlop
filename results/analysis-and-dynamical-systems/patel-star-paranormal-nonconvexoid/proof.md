# Patel (1978), final Remark: a nonconvexoid *-paranormal operator
Status: complete refutation, independently reviewed mathematically and against the primary source by a separate OpenAI Dot parent reviewer. ★4, one original; no invertible-subclass claim.
Canonical key: patel-1978-remark-p27-h2-star-paranormal-convexoid
Attempt ID: topology-20261225-patel-star-paranormal-rank-one-edge-01

## Exact original
S. M. (Sharandas M.) Patel, A class of non-hyponormal operators on Hilbert spaces, Rivista di Matematica della Università di Parma (4), 4 (1978), 23–27. Manuscript received 29 November 1974. Primary scanned publisher PDF visually checked printed pp23–24 and 27: https://www.rivmat.unipr.it/fulltext/1978-4/1978-4-023.pdf#page=5.
Class (H;k) in §1 is defined by ||T^k v|| ||v||^{k−1}≥||T* v||^k, for every v. In particular (H;2) is modern *-paranormal, not the ordinary paranormal class (N;2), which has ||Tv|| on the right. Theorem 2 proves (H;2)⊂(N;3) (3-paranormal). After Theorem 7 final Remark p27 notes that these classes need not obey growth condition (G1), then explicitly asks: “However whether these operators are convexoid remains as an open problem.” The statement names the classes, not only invertible members. Convexoid means closure of numerical range equals convex hull of spectrum.

## Theorem
Let U be the unilateral shift on ℓ²(N_0), e=e_0 and P=ee*, A=aI+U with a=19/20, and c=√x>0 with x=101/1000. On H=ℓ²(N_0)⊕C set
\[
T=\begin{pmatrix}A&ce\\0&0\end{pmatrix}.
\]
Then T is of class (H;2) and consequently (N;3), but is not convexoid. The original source asks all operators; this witness is not invertible and no narrower invertibility assertion is claimed. (Earlier preliminary parameter a=.99, x=.0201 also works; the simpler rational a=.95, x=.101 is used below.)

## Spectrum and numerical range
The block triangular inverse formula away from zero and the usual unit disk spectrum of U imply σ(T)=σ(A)={λ:|λ−a|≤1}, since 0 lies inside this disk. Let δ=1−a=1/20, s=99/100, u_j=(−s)^j, j≥0, and y=−c/(2δ). The vector u is square-summable. Directly,
\[
\begin{aligned}
\operatorname{Re}\langle T(u,y),(u,y)\rangle
 -(a-1)(\|u\|^2+|y|^2)
 &=\|u\|^2+\operatorname{Re}\langle Uu,u\rangle + c y+\delta y^2\\
 &=\frac{1}{1+s}-\frac{x}{4\delta}
 =\frac{100}{199}-\frac{101}{200}<0.
\end{aligned}
\]
Thus a normalized version has numerical range real part strictly smaller than a−1, the minimum real part of σ(T). It follows T is nonconvexoid.

## Verification of class (H;2)
Patel's Theorem 1 (p23) says equivalently Q_t=T^{*2}T²−2t TT*+t²I≥0 for every real t>0, by elementary minimization of scalar quadratic forms. We prove it including t=0.

Set B=A*A=(a²+1)I+a(U+U*), M=B−tI, D=a²+2t(1−x)>0, and h=a(1+t). Since A*A−AA*=P and A*P A=a²P,
\[
A^{*2}A²=B²+a²P,\qquad AA*+xP=B+(x-1)P.
\]
Also A^{*2} A e=(a³+2a)e+a² e_1=aM e+h e. Direct block multiplication gives
\[
Q_t=\begin{pmatrix}
M²+D P & c(aM e+h e)\\
c(aM e+h e)^* & x(a²+1)+t²
\end{pmatrix}.
\]
Writing the top quadratic form as ||Mv||²+D|v_0|² and applying Cauchy–Schwarz to the vector (Mv,√D v_0) and (ae,h/√D) gives a sufficient bound
\[
|\langle aM e+h e,v\rangle|²\le (a²+h²/D)(\|Mv\|²+D|v_0|²).
\]
Consequently Q_t≥0 if its scalar bottom is at least x(a²+h²/D); the difference is
\[
F(t)=x(a²+1)+t²-x(a²+h²/D)
=\frac{t[(1-x)t(a²+2t)+2x(1-x-a²)]}{D}.
\]
Let t_0=1/800. Here 1−x−a²=−7/2000=−0.0035. For t≥t_0 we have
(1−x)a²t_0 > 0.001 > 2x·0.0035 =0.000707,
so F(t)≥0. The comparison proves Q_t≥0 for all t≥t_0, even when M is not invertible.

For 0≤t≤t_0, M≥[(1−a)²−t]I≥(1/800)I because (1−a)²=1/400. We sharpen the Cauchy estimate by orthogonal projection. The vector (Mv,√D v_0) is perpendicular to q=(−√D M^{-1}e,1). Thus the coefficient a²+h²/D in that inequality can be reduced by the squared norm of the component of (ae,h/√D) along q. If k_1=⟨M^{-1}e,e⟩ and k_2=||M^{-1}e||², it is reduced by
\[
\frac{(h-Da k_1)^2}{D(1+Dk_2)}.
\]
This is simply |⟨(ae,h/√D),q⟩|²/||q||². Hence it suffices to show
\[
F(t)+\frac{x(h-Da k_1)^2}{D(1+Dk_2)}\ge0.
\]

The Jacobi resolvent is explicit:
\[
M^{-1}e=(r/a)((-r)^j)_{j\ge0},
\quad a²+1-t=a(r+r^{-1}),\quad r\in[a,1).
\]
Indeed the homogeneous recurrence holds at indices j≥1, the index-zero equation is normalized to 1, and M is boundedly invertible. Therefore a k_1=r and k_2=r²/[a²(1−r²)]. The function t(r)=a²+1−a(r+r^{-1}) increases on [a,1), and t(39/40)=(a−39/40)(a−40/39)>1/800. It follows a≤r<39/40, k_2<23. Also
0.9<D≤a²+2t_0=0.905<1 and h−D r≥a−(a²+2t_0)(39/40)=0.067625>0.05.
All constants written as finite decimals mean exact rationals. Thus
\[
\frac{x(h-Da k_1)^2}{D(1+Dk_2)}>\frac{(0.1)(0.05)^2}{24}>10^{-5}.
\]
Whereas
\[
F(t)\ge-\frac{2x(0.0035)t_0}{0.9}>-10^{-6}.
\]
The positive correction exceeds any negative deficit, proving Q_t≥0 also for t≤t_0. All t≥0 are covered. By Patel's exact criterion, T∈(H;2). By his Theorem 2, T∈(N;3), so his single convexoidity question for both displayed classes is answered negatively.

## Priority and distinction
Takayuki Furuta, On the class of paranormal operators, Proc Japan Acad 43 (1967) 594–598, posed the analogous ordinary paranormal convexoidity problem. Jaime Rodríguez Montes, Extreme points of numerical ranges of quasihyponormal operators, Rev Colombiana Mat 27 (1993) 223–230, §4 pp229–230, primary publisher https://revistas.unal.edu.co/index.php/recolma/article/download/33605/33573/124865#page=7 directly gives the same block *form* T with a=c=1, proves quasihyponormality (hence ordinary paranormality) and nonconvexoidity. He explicitly credits Rao 1987 as earlier related, and Furuta's 2001 book Example 4 gives this classical ordinary example. The parameters a=c=1 do NOT give the (H;2) condition: for t=2 the above block form is M=U+U*, D=1, h=3, bottom 6. With v=(1,0,−2/3,0,1/3,0,...) and scalar y=−1/2, ||Mv||²+|v_0|²=4/3 and ⟨Me+3e,v⟩=3; the full form is 4/3−3+3/2=−1/6. Thus that prior stronger-than-paranormal quasihyponormal construction does not settle Patel's separate modern *-paranormal question. We explicitly adapt its known block mechanism with different parameters and prove the exact missing adjoint norm inequality on every vector.
Modern n-*-paranormal and related spectral theory articles concern normaloidity, Weyl theorems, SVEP and subclasses under translation conditions; targeted searches found no direct exact later refutation of the 1978 adjoint condition convexoidity. The 2008 Filomat numerical range article has a statement about *ordinary* paranormal convexoidity, which is not the current claim. We do not make a blanket claim about that article. No unconditional firstness claim.
Main actual MathNotSlop catalogue 586f79373aa6f8928f0b2ece70a8af50c4bd8886 (712868 chars), exact source and topic zero. Complete official Left to Solve 88902 rows, exact title and *-paranormal/convexoid semantic zero.

AI Usage: independent OpenAI Dot mathematical research agent derived parameter adjustment, Cauchy projection verification and numerical range witness, and inspected exact primary/source priority. Independent AI reviewer checked the source definitions and exact closing Remark, matrix multiplication, both positivity regimes and sharp rational estimates, and numerical range/spectrum comparison. No human or Lean review claimed.
