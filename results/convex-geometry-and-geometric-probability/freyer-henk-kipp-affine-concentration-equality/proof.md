# Complete equality in affine subspace concentration


**Theorem.** Let K be a full-dimensional convex body in R^n, translated so that its centroid is 0, and A a nonempty proper affine subspace, k=dim A. Let V_K be cone-volume measure, K* its polar, π radial projection, and define V_K[A]=V_K(π(∂K*∩A)). Then
 V_K[A] ≤ ((k+1)/(n+1)) |K|.
Equality iff there is an affine subspace A' complementary to A (A∩A'=∅, aff(A∪A')=R^n and dim A+dim A'=n−1; equivalently their homogenized linear spans are complementary) such that
 K*=conv((K*∩A)∪(K*∩A')).
In particular for polytopes this is precisely Wu's side-normal criterion for all centered polytopes, and for arbitrary K it is a complete equality characterization. No claim about lattice inputs, log-Minkowski existence, or stability.

## 1. An exponential cone replaces the infinite pyramid limit

Use N=n+1, t the last coordinate, C={(t x,t):x∈K,t≥0}. It is a closed proper convex cone with nonempty interior. Since K is bounded, t(z)≥c|z| on C for a positive c. Weight by e^{-t(z)}; total mass M=∫_C e^{-t}dz=n!|K| and weighted centroid b=(0,n+1), by horizontal slices tK and ordinary Gamma integrals. Put
 E=span{(a,−1):a∈A}, F=E^⊥, d=dim E=k+1, p=P_E, y0=p b .
Write W(z)=p z−y0 as a vector in E. For almost every boundary point, unique unit normal ν_C exists. On the regular lateral boundary parametrized by z=(t x,t), t>0, x∈∂K regular, outward normal is
 ν_C=(ν_K(x),−h)/sqrt(1+h²),  h=<x,ν_K(x)>=h_K(ν_K(x))>0,
and area element is t^{n−1} sqrt(1+h²) dt dH^{n−1}(x). The latter follows from the tangent directions (t v,0) for v⊥ν_K and transverse derivative (x,1), whose component orthogonal to them has norm sqrt(1+h²), using the Lipschitz area formula on bounded t-intervals; the omitted apex and nonregular set are H^n-null. In particular ν_C∈E precisely when ν_K/h∈A, by the affine slice E∩{t=−1}=A×{−1}. Since <z,ν_C>=0 and W(z)∈E, the flux from this boundary part is exactly
 I_boundary=∫_{ν_C∈E} e^{-t}<W,ν_C>dH^n
           =(n+1)(n−1)!∫_{ν_K/h∈A} h dH^{n−1}
           =(n+1)n! V_K[A].
The total flux on all ∂C is dM: apply Gauss–Green to e^{-t}W, whose divergence is e^{-t}(d−<W,p e_N>); the second term integrates to 0 by the weighted centroid. Apply smooth ambient cutoffs then pass to the limit. The cone parametrization and t≥c|z| give finite first weighted moments both in volume and on boundary, so these limits hold with no extra boundary at infinity.

## 2. Exact interior flux and strictness

Let Q=closure(p C); let Ω=int Q=int(p C), a nonempty open convex cone (since p C convex, full-dimensional; p(int C)=int(p C)). A regular z∈∂C has pz∈∂Q iff ν_C(z)∈E: a supporting covector of Q at pz lifts to a supporting covector of C at z, so agrees with the unique normal direction; conversely a normal in E supports Q at pz. This works also if p C is not closed. Define
 w(y)=∫_F 1_C(y+v)e^{-t(y+v)}dv.
It is positive and finite on Ω and log-concave by Prékopa–Leindler. Its total mass is M and centroid y0∈Ω (a full-dimensional probability distribution cannot have its mean on a supporting hyperplane); ∂Q is Lebesgue-null. On Ω, log w and w are locally Lipschitz.

As a vector distribution on Ω, pushing the E-component of the weighted cone boundary measure down gives
 p_*(e^{-t} pν_C dH^n)|_Ω = −(∇w + w p e_N)dy.
Indeed D_E(e^{-t} 1_C)=−e^{-t}pν_C H^n|∂C−e^{-t}1_C p e_N dz. Test against φ(pz) for φ smooth compactly supported in Ω and use ambient radial cutoffs to justify integration; the exponential weighted integrability above lets cutoffs tend to 1. The projected volume part is w p e_N dy. Because all projected boundary pieces not already counted by I_boundary are inside Ω, the complementary flux is
 I_inner=−∫_Ω (y−y0)·(∇w+w p e_N)dy
        =−∫_Ω w(y)(y−y0)·∇log w(y)dy
(the p e_N term integrates to zero). Extension from compact interior test functions to y−y0 is justified by absolute integrability of the first moments of the pushed boundary measure and of w; the distribution identity makes ∇w a signed vector measure of finite first weighted variation there. Thus no actual boundary trace of w, smoothness, or bounded projection is assumed.

Let s be any supergradient of log w at y0 and put g(y)=log w(y)−log w(y0)−s·(y−y0)≤0. At a.e. y, the tangent inequality at y with target y0 gives (y−y0)·∇g(y)≤g(y)≤0. The s term integrates to zero. Therefore I_inner≥0, and if I_inner=0, then g=0 a.e., hence on Ω by continuity; conversely if log w affine, I_inner=0. Since I_boundary+I_inner=dM, the inequality and the exact equality condition “log w affine on Ω” follow.

## 3. Affine logarithmic marginal forces a cone splitting

For y∈Ω write C_y={v∈F:y+v∈C}; this is closed convex with nonempty relative interior in F (because y∈p(int C)). The functions f_y(v)=1_{C_y}(v)e^{-t(v)} have positive finite integrals e^{t(y)}w(y). If log w is affine, midpoint Prékopa–Leindler for f_y,f_{2y},f_{3y/2} is equality, since those logarithmic integrals are affine. By Dubuc's equality theorem (S. Dubuc, *Critères de convexité et inégalités intégrales*, Ann. Inst. Fourier 27(1) (1977), 135–165, Thm 12, DOI https://doi.org/10.5802/aif.645 ; compare Böröczky–Figalli–Ramos 2024 Thm1.1, DOI https://doi.org/10.4171/AIHPC/97), the first two densities differ a.e. by translation and a positive scalar. Their convex closed full-dimensional supports therefore are translates exactly, not just a.e. Homogeneity gives C_{2y}=2 C_y, so 2 C_y=C_y+a for some a∈F. Then C_y−a=2(C_y−a) is a closed convex cone: it contains 0 by iteration down and is invariant under every positive scalar by convexity and doubling. Its recession cone must be D=C∩F (view F as vectors in R^N): for nonempty closed convex fiber, directly C_y+D⊆C_y since C is a convex cone, and if v+t d belongs to C_y for all t≥0 then dividing (y+v+t d) by t and taking limits shows d∈C∩F. Thus C_y=v(y)+D, D full-dimensional in F and pointed. The translate v(y) is unique because D contains no lines. Also t>0 on D\{0} and v(s y)=s v(y).

Let I_D=∫_D e^{-t(v)}dv∈(0,∞). Then
 log w(y)=log I_D−t(y)−t(v(y)),
so t(v(y)) is affine. Convexity of C gives (1−θ)v(y)+θv(y')−v((1−θ)y+θ y') ∈ D, and this difference has t=0, so it is 0. Hence v is affine on Ω (the equality is for all y,y',θ, and Ω is open); homogeneity makes it the restriction of a linear T:E→F. Taking closures yields
 C = D ⊕ { y+Ty : y∈Q },
a direct sum in the complementary subspaces F and G=graph T. In particular K itself is also a join in the slices at t=1 of F and G, since t is positive on either nonzero summand. To justify closure, every point of C is a limit of interior points (add εz0 for any z0 in int C), whose projections belong to Ω, and Ω is dense in Q. The product cone on the right is closed and both summands are full-dimensional in their indicated subspaces.

## 4. Dual slice gives the join, and converse is exact

Use the nonpositive dual cone C°={ξ:<ξ,z>≤0 for z∈C}. The splitting above says C° is the direct sum of a full cone in D^⊥=E and a full cone in G^⊥: the first is the polar of the G-cone interpreted via the nondegenerate pairing E×G, the other is the polar of D under the analogous pairing. Both complementary summands are contained in C°. For nonzero ξ=(a,s)∈C° one has s<0, since (0,1)∈int C, so the slice s=−1 turns the direct sum into the convex hull of its two individual slices: divide each nonzero summand by its positive value of −s, giving convex coefficients whose sum is one. This identifies K*=conv((K*∩A)∪(K*∩A')), where A'= {a:(a,−1)∈ G^⊥}. The affine factor spaces are disjoint, complementary, and spanned by their sections because the dual summands are full-dimensional in complementary linear subspaces.

Conversely suppose K* is such a join. At every regular boundary point x of K, the normalized supporting covector is the unique point of contact of K* with the hyperplane {a:<a,x>=1}, so is exposed, hence appears in one of the two affine factor spaces (an independent convex combination of points in both cannot be extreme). Thus V_K[A]+V_K[A']=|K|, as the spaces are disjoint and each ray meets ∂K* once. Apply the now-proved inequality to both; the dimension bounds sum to |K|, proving equality for A and A'. No assumption that A meets its polar slice in an exposed face was needed in the proof (it follows at equality). For the 2022 Remark 3.2 (preprint p. 11) hyperplane with primal common intersection v outside K, equality is thus impossible: a join has its factor slice exposed, and an exposed polar hyperplane with equation <a,v>=1 corresponds to v∈K.

