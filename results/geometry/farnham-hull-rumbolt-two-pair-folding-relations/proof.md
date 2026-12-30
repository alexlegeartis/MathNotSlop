# Explicit Folding-Angle Relations for the Two-Pair Degree-Six Origami Vertex (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

For the degree-six origami vertex with two adjacent equal pairs of folding angles and two singleton angles, we reduce the rotational closure equations to a quadratic in the square of the sum of the two paired half-angle tangents, with their product as a parameter. The paired tangents are recovered by radicals and the singleton tangents by rational functions. A homogeneous rank-one formulation yields every boundary rotation, including the cases of folding angles equal to $\pm\pi$. The parametrization simplifies the trigonometric relations of Farnham, Hull and Rumbolt and separately admits a linear test for intersections of face interiors.

## Original question

Farnham, Hull and Rumbolt [1] consider rigid folding at a degree-six vertex with equal sector angles of $\pi/3$. The two-pair case has bracelet label $(112234)$: two adjacent pairs of creases have equal signed folding angles, while the other two crease angles are unrestricted. In the future-work discussion (§5, third item), they write:

> Since the two pair pattern is a 1-DOF rigid folding, it might have simple folding angle relationships yet to be discovered.

The question first appeared in [arXiv:2108.12483v1](https://arxiv.org/pdf/2108.12483v1#page=17) (27 August 2021, p. 17), and is repeated in [v2](https://arxiv.org/pdf/2108.12483v2#page=22) (21 January 2022, p. 22) and the [published article](https://doi.org/10.1098/rspa.2022.0051) (2022, §5). Their published Theorem 4.6 in §4(e), Eqs. (4.9)–(4.11), corresponds to Theorem 4.5 in the second preprint, Eqs. (14)–(16). The last equation is a long implicit trigonometric relation between the two paired angles. The discussion of this relation notes difficulties simplifying it by the half-angle substitution. We give explicit expressions for all real rotational closure states of this specific pattern. We do not address the other future-work questions or claim to classify admissible folding paths and layer orders.

## Parametrization
Write the six signed folding angles cyclically as $(\alpha,\alpha,\beta,\beta,\gamma,\delta)$, with all undeformed sector angles $\pi/3$. A cyclic relabeling puts the two adjacent equal pairs first (in Fig. 12 of arXiv v2, start at crease $c_5$, with pair values initially $\rho_2,\rho_1$ and singleton values $\rho_4,\rho_3$); the bracelet name is unaffected. A folding angle is zero in the flat, unfolded state; rotations are interpreted modulo $2\pi$, with signed lifts in $[-\pi,\pi]$.

For all angles in $(-\pi,\pi)$ put
$$
\begin{gathered}
a=\tan(\alpha/2),\quad b=\tan(\beta/2),\quad
c=\tan(\gamma/2),\quad d=\tan(\delta/2),\\
S=(a+b)^2,\qquad P=ab,\qquad U=1-a^2-b^2=1-S+2P.
\end{gathered}
$$
Define
$$
F(S,P)=S^2+(1-2P^2)S+2P^3-P^2-10P.
$$
Then the full rotation-closure condition is equivalent to
$$
\begin{gathered}
F(S,P)=0,\quad U\ne0,\\
c=\frac{2a-b-ab(a+b)}U,\quad d=\frac{2b-a-ab(a+b)}U.
\end{gathered}
$$
A single real parameter $P$, and finitely many sign choices, suffice:
$$
\Delta(P)=4P^4-8P^3+40P+1,\qquad
S=\frac{2P^2-1\pm\sqrt{\Delta(P)}}2.
$$
Retain $\Delta(P)\ge0,\ S\ge0,\ S-4P\ge0,\ U\ne0$. For either $T=\pm\sqrt S$, take
$$
(a,b)=\left(\frac{T+\eta\sqrt{S-4P}}2,\frac{T-\eta\sqrt{S-4P}}2\right),
\quad \eta\in\{1,-1\}.
$$
Recover $c,d$ by the displayed rational functions and each angle by twice the arctangent. Repeated outputs at degenerate sign choices represent the same state. This enumerates exactly every finite half-angle kinematic state, including the origin and degeneracies, without solving a higher-degree polynomial or an implicit trigonometric equation. An independent projective completion below gives all boundary half-angles.

## Derivation from a rank-one quaternion equation
Identify the imaginary part of the real quaternion algebra with $\mathbb R^3$, so $(s,v)(t,w)=(st-v\cdot w,sw+tv+v\times w)$. Unit vectors $u_j=(\cos((j-1)\pi/3),\sin((j-1)\pi/3),0)$ represent the undeformed cyclic axes. A quaternion $1+t_j u_j$ is a nonzero scalar multiple of the unit quaternion for rotation through angle $2\arctan t_j$ about $u_j$. Closure requires the product of the six rotations to be identity (the closure equation of Farnham, Hull and Rumbolt, Eq. (2.3) in the published paper and Eq. (3) in arXiv v2, equivalent to the product about the undeformed axes since sector rotation conjugates each axis). The quaternion expression for identity is a nonzero real scalar, by the double-cover homomorphism after unit normalization. Hamilton multiplication applies in the indicated cyclic order (composition rightmost first); cyclic permutation conjugates the product, preserving identity.

Let
$$
Q=(1+a u_1)(1+a u_2)(1+b u_3)(1+b u_4)=w+x\mathbf i+y\mathbf j+z\mathbf k.
$$
The two pair products have scalar terms $1-a^2/2,1-b^2/2$ and vector terms $(3a/2,\sqrt3 a/2,\sqrt3 a^2/2)$, $(-3b/2,\sqrt3 b/2,\sqrt3 b^2/2)$, respectively. Multiplying gives
$$
w=1-(a^2+b^2+a^2b^2)/2+3ab/2,\quad x=3(a-b)/2,
$$
$$
y=\sqrt3[(a+b)/2-ab(a+b)],\qquad
z=\frac{\sqrt3}{2}(a^2+b^2+3ab-a^2b^2).
$$
The remaining pair product is
$$
\begin{split}
L&=(1+c u_5)(1+d u_6)\\
 &=\left(1-\tfrac12 cd,\tfrac12(d-c),-\tfrac{\sqrt3}{2}(c+d),\tfrac{\sqrt3}{2}cd\right).
\end{split}
$$
Hence closure is precisely $L=\lambda\overline Q$ for some nonzero real $\lambda$: all factors are nonzero and $Q\overline Q=|Q|^2>0$. Taking the scalar coordinate plus $z$-coordinate divided by $\sqrt3$ of $L$ gives 1; the corresponding expression for $\bar Q$ is $w-z/\sqrt3=U$. Thus $\lambda=1/U$ and $U\ne0$ is necessary. Equating the $x,y,z$ coordinates gives
$$
c=(x+y/\sqrt3)/U,\qquad d=(-x+y/\sqrt3)/U,\qquad cd=-2z/(\sqrt3 U).
$$
Conversely these imply every coordinate equation, including the scalar one. Substituting $c,d$ into the product condition yields
$$
y^2/3-x^2+2zU/\sqrt3=0.
$$
Using $a^2+b^2=S-2P$, $(a-b)^2=S-4P$, this left-hand side is
$$
S(1/2-P)^2-\frac94(S-4P)+(S+P-P^2)(1-S+2P)
=-F(S,P).
$$
This proves necessity and sufficiency. It also exposes a symmetric quadratic in the square of the sum when the product $P$ is fixed. The quadratic formula proves the radical description; conversely a real $T^2=S$ and discriminant $T^2-4P\ge0$ yield exactly the allowable two roots, including repeated or zero values.  As a consistency check Eq. (16) of arXiv v2 (Eq. (4.11) in the published version), with all terms brought to the left, is $128F((a+b)^2,ab)/[(1+a^2)^2(1+b^2)^2]$ under Weierstrass substitution. This is verified by $\cos(m\alpha+n\beta)=\mathrm{Re}((1+ia)^{2m}(1+ib)^{2n})/[(1+a^2)^m(1+b^2)^n]$ for nonnegative integers (use complex conjugate for negative integers), for all the frequencies up to two in (16), and expansion. This identity provides a check against the trigonometric equation, without entering the proof. Near zero, the lowest-order condition is $a^2+b^2-8ab=0$, consistent with the two tangent slopes $4\pm\sqrt{15}$; the full radical formula, not just this tangent calculation, is the result.

## Boundary: exact projective completion
Use homogeneous real half-angle lines $a=[A_0:A_1], b=[B_0:B_1], c=[C_0:C_1], d=[D_0:D_1]$, with each vector nonzero. Here a finite tangent is $A_1/A_0$, and infinity is $[0:1]$. Multiply the homogeneous pair factors $A_0+A_1u_1, A_0+A_1u_2, B_0+B_1u_3, B_0+B_1u_4$ for $Q=(w,x,y,z)$. The last pair gives
$$
\begin{split}
L=\bigl(&C_0D_0-C_1D_1/2,\ (C_0D_1-C_1D_0)/2,\\
&-\sqrt3(C_0D_1+C_1D_0)/2,\ \sqrt3 C_1D_1/2\bigr).
\end{split}
$$
The map from the four products of homogeneous coordinates to the four coordinates of $L$ is an invertible linear map. Inverting for $L$ proportional to $\bar Q$ gives the rank-one condition
$$
\begin{gathered}
M=\begin{pmatrix} w-z/\sqrt3 & -x+y/\sqrt3\\ x+y/\sqrt3 & -2z/\sqrt3\end{pmatrix},\\
\det M=0,\qquad (C_0,C_1)^{\mathsf T}(D_0,D_1)\propto M.
\end{gathered}
$$
The matrix $M$ is nonzero because $Q\ne0$ and this transformation is invertible. Every nonzero rank-one matrix factors into an outer product of nonzero real vectors, with each projective line uniquely determined by the column and row spaces; these recover exactly the singleton half-angles. This proves closure including all homogeneous boundary cases without division.

The exceptional possibilities can all be listed. If $a,b$ are finite but $U=0$, then $S=1+2P$ and
$$
F(1+2P,P)=-(2P-1)(P^2+2).
$$
Thus $P=1/2,S=2,a=b=\pm1/\sqrt2$; the off-diagonal entries of $M$ vanish while $-2z/\sqrt3\ne0$. Both singleton tangents are infinite. If $a=\infty$, $b$ finite, choose homogeneous $(A_0,A_1)=(0,1)$, $(B_0,B_1)=(1,b)$, so $Q=(-(1+b^2)/2,0,-\sqrt3 b,\sqrt3(1-b^2)/2)$, $M=\begin{pmatrix}-1&-b\\-b&-(1-b^2)\end{pmatrix}$. The determinant vanishes iff $b^2=1/2$, and $c=d=b$. By exchanging $a,b$ and $c,d$ the case $b=\infty,a$ finite is analogous (or substitute into the homogeneous pair multiplication). If $a=b=\infty$, $Q=(-1/2,0,0,-\sqrt3/2)$, so $M$ has only its bottom-right entry nonzero, and $c=d=\infty$. These lists cover every boundary possibility including all four tangent infinities. Each infinity corresponds to either signed endpoint $\pi$ or $-\pi$ at the level of rotations; equal paired labels require consistent signed value in each pair. The endpoint signs distinguish signed folding-angle lifts, and physical layer-order feasibility is separate from rotational closure.

## Distinguishing actual folds
In the original setup the algebraic closure system also permits self-intersection; the above equivalence is explicitly a result for rotation closures, as with the published closure equations. There is a simple separate, exact intersection evaluation for local face interiors. Let $R_j$ denote the given rotation about $u_j$ and $P_j=R_1\cdots R_j$, $P_0=I$. The folded crease rays are $v_j=P_{j-1}u_j=P_ju_j$, and $v_7=v_1$ by closure. Every pair $(v_j,v_{j+1})$ has dot product $1/2$, since both arise by applying $P_j$ to $u_j,u_{j+1}$. The interior of the sector face between these two rays, locally at the vertex, consists of positive combinations of those rays, truncated by the paper boundary. Thus interiors of faces $i\ne j$ intersect near the vertex if and only if there are strictly positive $s,t,p,q$ with
$$
s v_i +t v_{i+1}=p v_j+q v_{j+1}.
$$
A common scaling yields $s+t+p+q=1$; conversely any such common point may be scaled sufficiently close to the vertex to lie in both actual faces (the original pattern is a sheet containing a neighborhood of its single interior vertex). Therefore this is a finite linear feasibility test for precisely the stated intersection convention (Farnham, Hull and Rumbolt, endnote 1): two face interiors intersect. Apply this test to all fifteen unordered pairs. If boundary coincidences are to be disallowed too, analogous nonnegative combinations test them with the intended legal incidence exclusions; if flat stacked faces are permitted, their layer-order rules must be imposed separately. This does not claim that every kinematically closed tuple admits a nonintersecting folding path from the flat unfolded configuration, nor settle general layer-order characterization. It does provide the requested simpler folding-angle relationships for every actual folding as well as an exact description of the algebraic closure states, and a direct way to discard intersecting interior states. These distinctions correspond to the intersecting and nonintersecting regions plotted in the source.

## Related work

The product of rotations in the closure equation is prior. Quaternion modeling of rigid origami was developed by Wu and You [2]; their published abstract was available, but not the full article. Watanabe [3], p. 28, Eqs. (2)–(3), gives the cyclic quaternion closure condition and half-angle sine and cosine representation, independently of the two-pair calculation here. Farnham, Hull and Rumbolt already derive the pair-angle implicit equation and the singleton-angle relations. The contribution here is the short quadratic reduction in the sum and product of the paired tangents, the explicit radical parametrization and its projective completion. It does not depend on geometric reflection symmetry.

Grasinger, Gillman and Buskohl [4], § IV, give closed-form relations for degree-six vertices with reflection symmetry; their Eqs. (18)–(19) and Fig. 2 use that geometric symmetry, unlike the two-pair pattern studied here. Their subsequent multistability work [5] studies such symmetric configurations. The degree-four kinematic equations of Foschi et al. [6] and Hu et al. [7] and the semi-symmetric waterbomb analysis of Stüttgen et al. [8] address other geometries. Xi and Lien [9], §4.1, already distinguish closure from collision tests; the linear feasibility formulation above concerns the local face-interior convention in this specific example.

The general mobility framework of Li, Zhu and Qu [10] and the eigenfolding analysis of the Resch tessellation by Ha et al. [11] concern broader kinematics and multi-degree-of-freedom tessellations. Their published abstracts were compared; the full articles were not available. The broader literature comparison is thus scope-qualified. The explicit two-pair formulas established here constitute a mathematical simplification of the published implicit equations, not a new general theory of origami kinematics.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the original question and the related literature within the stated scope.

## References

1. Farnham, Johnna, Hull, Thomas C., Rumbolt, Aubrey. [*Rigid folding equations of degree-6 origami vertices*](https://doi.org/10.1098/rspa.2022.0051), Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 478 (2022), 20220051. [Author version](https://arxiv.org/abs/2108.12483v1).
2. Wu, Weina, You, Zhong. [*Modelling rigid origami with quaternions and dual quaternions*](https://doi.org/10.1098/rspa.2009.0625), Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 466 (2010), 2155–2174. [Author version](https://ora.ox.ac.uk/objects/uuid%3Abfa9cca0-70dc-4f40-a8c5-1210d690c589).
3. Watanabe, Naohiko. [*Quaternion expression of the condition for rigid origami*](https://cmma.mims.meiji.ac.jp/eng/pdf/ICMMA2016abst_w.pdf#page=32), ICMMA 2016, Abstracts (2016), 28.
4. Grasinger, Matthew, Gillman, Andrew, Buskohl, Philip R.. [*Lagrangian approach to origami vertex analysis: kinematics*](https://doi.org/10.1098/rsta.2024.0203), Philosophical Transactions of the Royal Society A 382 (2024), 20240203. [Author version](https://arxiv.org/abs/2408.15460v3).
5. Grasinger, Matthew, Gillman, Andrew, Buskohl, Philip R.. [*Lagrangian approach to origami vertex analysis: multistability*](https://doi.org/10.1098/rspa.2026.0429), Proceedings of the Royal Society A (2026). [Author version](https://arxiv.org/abs/2609.13724).
6. Foschi, Riccardo, Hull, Thomas C., Ku, Jason S.. [*Explicit kinematic equations for degree-4 rigid origami vertices, Euclidean and non-Euclidean*](https://doi.org/10.1103/PhysRevE.106.055001), Physical Review E 106 (2022), 055001. [Author version](https://arxiv.org/abs/2206.12691).
7. Hu, Yucai, Lin, Licheng, Zheng, Changjun, Bi, Chuanxing. [*Lorentz transformation for the kinematics of degree-4 rigid origami vertices and compatibility of rigid-foldable polygons*](https://doi.org/10.1016/j.ijsolstr.2025.113698), International Journal of Solids and Structures 325 (2026), 113698. [Author version](https://arxiv.org/abs/2408.08816).
8. Stüttgen, Sascha, Spartali, Homam, Niemeyer, Alice Catherine, Chudoba, Rostislav, Robertz, Daniel. [*Closed-form solution for semi-symmetric folding of waterbomb tessellations*](https://doi.org/10.1098/rspa.2026.0401), Proceedings of the Royal Society A 482 (2026), 20260401. [Author version](https://arxiv.org/abs/2611.08050).
9. Xi, Zhonghua, Lien, Jyh-Ming. [*Folding rigid origami with closure constraints*](https://doi.org/10.1115/DETC2014-35556), Proceedings of ASME IDETC/CIE (2014).
10. Li, Jihui, Zhu, Jinye, Qu, Shaoxing. [*A general mobility analysis framework to reveal nonintuitive kinematic characteristics of rigid origami*](https://doi.org/10.1073/pnas.2602778123), Proceedings of the National Academy of Sciences 123 (2026), e2602778123. [Author version](https://pubmed.ncbi.nlm.nih.gov/42446974/).
11. Ha, Changwoo, Chung, Jiook, Yang, Jinkyu, Paulino, Glaucio H.. [*Eigenfolding analysis of hexagonal Resch origami pattern*](https://doi.org/10.1016/j.ijnonlinmec.2026.105426), International Journal of Non-Linear Mechanics (2026), 105426.
