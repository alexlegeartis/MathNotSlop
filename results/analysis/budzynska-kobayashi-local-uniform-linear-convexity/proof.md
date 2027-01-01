# Uniform convexity of the Kobayashi metric on Banach unit balls (2003)

Note 1909. Alexey Kravatskiy. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

The open unit ball of a uniformly convex complex Banach space is locally uniformly linearly convex with respect to the Kobayashi distance. This answers a question of Monika Budzyńska (2003), whose reverse implication is known. We obtain a positive midpoint modulus depending only on the norm modulus, bounds on the center and radius, and a lower bound for the relative separation of the two endpoints.

Monika Budzyńska introduced local uniform linear convexity for the Kobayashi distance in [2, p. 368], with an application to fixed points of holomorphic maps. In a subsequent paper [1, Remark 4.2, p. 517], she asked the following question.

> Does uniform convexity of a complex Banach space imply local uniform linear convexity of its open unit ball in the Kobayashi distance?
>
> [Budzyńska, Remark 4.2, p. 517 (2003)](https://pdfs.semanticscholar.org/b6de/52d604e78c39c567d9e9b6e7339935446b83.pdf#page=5), paraphrased.

Uniformity is crucial: the endpoints and center vary in a bounded Kobayashi ball, so strict convexity alone does not suffice.

Let $X$ be a uniformly convex complex Banach space, $B=\{x:\|x\|<1\}$, and $k=k_B$, with the ordinary disk-chain definition: $k(u,v)$ is the infimum of total Poincaré distances of finite chains of holomorphic disks joining $u$ to $v$, where an edge has two parameters $\alpha,\beta\in\mathbb D$ and cost

$$
  \operatorname{atanh}\left|\frac{\alpha-\beta}{1-\overline\beta\alpha}\right|.
$$

This convention agrees with [1, (2.1)–(2.2)]. Taking each edge infimum first gives the same distance [5, p. 517], since finitely many infima can be approximated simultaneously. Reversing and concatenating chains gives symmetry and the triangle inequality. The Carathéodory distance is the supremum of $\operatorname{atanh}|\psi(v)|$ over holomorphic $\psi:B\to\mathbb D$ with $\psi(u)=0$, by disk automorphism normalization.

For $X\ne\{0\}$ define the closed-ball modulus

$$
  d_X(t)=\inf_{\|u\|,\|v\|\le1,\;\|u-v\|\ge t}
  \left(1-\left\|\frac{u+v}{2}\right\|\right).
$$

The set is nonempty for $0<t\le2$ (use antipodal unit vectors). By uniform convexity in its closed-ball formulation, $d_X(t)>0$; for $t<1$, $d_X(t)\le t/2$ by taking a unit vector $u$ and $(1-t)u$. In the zero space positive separation is impossible, so one may take $D=1$.

**Theorem 1.** For nonzero $X$, fix $R_1>0$, $0<R_2\le R_3$ and $e_1>0$. There is $D>0$, depending only on these parameters and $d_X$, such that for every $R\in[R_2,R_3]$ and $z,x,y\in B$ satisfying

$$
 k(0,z)\le R_1,\qquad k(z,x),k(z,y)\le R,\qquad
 k(x,y)\ge e_1R,
$$

we have $k(z,(x+y)/2)\le (1-D)R$. This implies Budzyńska’s definition (2.3)–(2.4), which asks for a common positive modulus over $0<e_1\le e\le e_2<2$ with $k(x,y)\ge eR$.

**Proof.** The Milman–Pettis theorem gives reflexivity of $X$ [6] (see also [7, §4, Theorem 6]). Consequently the two-point attainment results of Dineen, Timoney and Vigué [5, Lemma 1.3 and Theorems 2.5, 4.3(i)] apply to $B$: the Carathéodory and Kobayashi distances coincide, and any pair $u,v\in B$ is joined by a holomorphic disk with $f(0)=u$, $f(\tanh k(u,v))=v$. Normalize the complex geodesic in Theorem 4.3(i) by a disk automorphism and rotation; reflexivity ensures the required weakly compact ball closure. Lemma 1.3 supplies an attained scalar extremal vanishing at $u$ for distinct endpoints (its printed $f(x)=\sigma>0$ meant $f(w)=\sigma$ at the second point). For equal endpoints take constant maps. In particular, Schwarz–Pick along chains bounds every scalar test by $k$; the scalar attainment gives equality.

We use two elementary norm estimates (compare [1, (2.2), (4.2)]). If $u,v\in B$ and $\|v-u\|<1-\|u\|$, the affine disk

$$
  f(\zeta)=u+\zeta\frac{1-\|u\|}{\|v-u\|}(v-u)
$$

maps the open unit disk into $B$ and reaches $v$ at $\zeta=\|v-u\|/(1-\|u\|)$, unless $u=v$, when the estimate is immediate. Thus

$$
  k(u,v)\le\operatorname{atanh}\frac{\|v-u\|}{1-\|u\|}.
  \tag{1}
$$

Taking $u=0$ gives the radial upper bound. For the reverse bound apply the vector-valued Schwarz lemma to an attained disk from $0$ to $x$ at $\tanh k(0,x)$. It gives $\|x\|\le\tanh k(0,x)$, and hence $k(0,x)=\operatorname{atanh}\|x\|$.

Write

$$
 \rho=\tanh(R_1+R_3),\quad
 d=(1-\rho)\tanh(e_1R_2),\quad
 \delta=d_X(d).
$$

By the triangle inequality and radial equality, $\|x\|\le\rho$ (and the same holds for $y$). If $\|x-y\|<d$, (1) would give $k(x,y)<e_1R_2\le e_1R$, a contradiction. Thus $\|x-y\|\ge d$. Notice $0<d<1$, so $0<\delta\le d/2<1$. This is the norm separation scale available uniformly over all eligible triples.

Let $r=\tanh R$ and $b=\tanh R_3$. Take attained disks from $z$ to $x$ and from $z$ to $y$ at their respective parameters, and precompose them with the dilations $\tanh k(z,x)/r$ and $\tanh k(z,y)/r$. This gives holomorphic disks $f,g:\mathbb D\to B$ such that $f(0)=g(0)=z$, $f(r)=x$, and $g(r)=y$. These dilations are between zero and one, including zero for coincident endpoints. The midpoint disk $H=(f+g)/2$ has image in $B$ by convexity.

To obtain a strict improvement over the distance-$R$ estimate at $H(r)$, first find an interior margin on a larger disk circle. Introduce

$$
 M=R_1+\operatorname{atanh}(1-\delta),\quad
 s=\tfrac12(1+\max\{b,\tanh M\}),\quad
 a=\frac{\tanh M}{s}.
$$

Thus $0<r\le b<s<1$ and $0\le a<1$. The choice $s>b$ permits a maximum-modulus argument, and $s>\tanh M$ gives a strict bound after division by the disk parameter. The vector-valued maximum-modulus principle for $f-g$ on the radius-$s$ disk gives $\xi$, $|\xi|=s$, such that

$$
 \|f(\xi)-g(\xi)\|\ge\|f(r)-g(r)\|=\|x-y\|\ge d .
$$

The norm modulus now yields $\|H(\xi)\|\le1-\delta$. By the triangle inequality and radial formula,

$$
  k(z,H(\xi))\le k(z,0)+k(0,H(\xi))\le M. \tag{2}
$$

This is the strict interior improvement that will be propagated to the desired argument $r$.

For every holomorphic scalar map $\psi:B\to\mathbb D$ with $\psi(z)=0$, put $h=\psi\circ H$ and $F(\zeta)=h(\zeta)/\zeta$ for $\zeta\ne0$, with its removable holomorphic value at zero. Schwarz's lemma gives $|F|\le1$ on the disk. Applying Schwarz to $\psi$ composed with an attained disk from $z$ to $H(\xi)$ yields $|\psi(H(\xi))|\le\tanh k(z,H(\xi))\le\tanh M$ by (2). In particular $|F(\xi)|\le a<1$. The maximum-modulus principle shows that $F$ takes values in the *open* disk, because attainment of modulus one elsewhere would force its modulus to be constant.

For clarity, let

$$
 p(w,v)=\frac{|w-v|}{|1-\overline v w|},\qquad
 A(u,v)=\frac{u+v}{1+uv}\quad(0\le u,v<1).
$$

Schwarz–Pick gives $p(F(r),F(\xi))\le p(r,\xi)$. It follows by applying Schwarz to the composition with the two usual disk involutions, which have the form $(v-w)/(1-\overline v w)$. We will use the two scalar inequalities

$$
 p(w,v)\le A(|w|,|v|),\qquad
 |w|\le A(|v|,p(w,v)).
$$

Indeed,

$$
 |1-\overline v w|^2=|w-v|^2+(1-|w|^2)(1-|v|^2).
$$

For fixed radii the squared ratio $p^2$ is increasing in $|w-v|^2$. Its upper bound follows from $|w-v|\le |w|+|v|$; if $|w|\ge |v|$, its lower bound follows from $|w-v|\ge |w|-|v|$, giving $p(w,v)\ge (|w|-|v|)/(1-|w||v|)$. Rearranging gives the second inequality; if $|w|\le |v|$ it follows directly from $A(|v|,p)\ge |v|$. The function $A$ is increasing in both arguments on $[0,1)$, and is strictly less than one there.

Set $q=A(b,s)$ and $\lambda=A(a,q)$. We obtain

$$
 p(F(r),F(\xi))\le p(r,\xi)\le A(r,s)\le q,\qquad
 |F(r)|\le A(|F(\xi)|,p(F(r),F(\xi)))\le\lambda<1.
$$

It follows that $|\psi((x+y)/2)|\le\lambda r$ for every normalized scalar map. Taking the supremum of the hyperbolic distances of their values, as in the definition of the Carathéodory distance, and using its equality with $k$, gives

$$
 k(z,(x+y)/2)\le\operatorname{atanh}(\lambda\tanh R)
 \le\lambda R.
$$

The last step is convexity of $\operatorname{atanh}$ on $[0,1)$, whose derivative $1/(1-t^2)$ is increasing there and whose value at zero is zero. Thus $D=1-\lambda>0$ is the explicit desired modulus.

Only $R_1,R_2,R_3,e_1$ and the norm deficit at the explicit separation scale enter the constants, so this same proof applies to a family with any common positive lower bound for $d_X(d)$ (chosen less than one). If the fixed source center is $w\in B$ rather than zero, replace $R_1$ by $R_1+k(0,w)$. Finally, $\epsilon R\ge e_1R$ for every $\epsilon\in[e_1,e_2]$, so the modulus is independent of the actual radius and separation parameter in (2.3)–(2.4). This proves the claimed implication. Together with [1, Theorem 4.1, p. 516], it gives the equivalence on complex Banach unit balls.
 $\square$

## Related work and scope

The original reverse implication [1, Theorem 4.1] and special examples do not establish the forward uniform conclusion. In [3], local uniform linear convexity is a hypothesis in results on common fixed points. Budzyńska, Kuczumow and Reich [4, Theorem 3.2, Definition 3.2 and §4] gave the equivalent fixed-separation formulation and introduced common moduli, with examples including families of balls in mixed Hilbert spaces. Our uniform statement over families uses a common positive lower bound for the norm deficit at the explicit separation scale. No claim is made about global metric uniform convexity, arbitrary domains or attainment for nonreflexive spaces.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b4d1e9a1a62a3e197d3f85bca1029c903fe3ade6/results/analysis/budzynska-kobayashi-local-uniform-linear-convexity/lean) uses the actual complex normed space, holomorphic maps and disk-chain distance, with two explicit established premises: Milman–Pettis reflexivity [6] and the disk and scalar attainment results [5, Lemma 1.3 and Theorems 2.5, 4.3(i)]. Equality with the scalar supremum, midpoint-disk estimates, explicit constants, arbitrary basepoints and the zero-space case are checked. All ten modules were independently replayed; twelve Main axiom reports give only standard Lean axioms, with both premises explicit. The known reverse implication is not formalized here. Milman–Pettis has already been formalized for real and complex scalars in [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/2f0f7a37c2b2e55ab5031d3ca9d21aeac34ea60e/TauCeti/Analysis/Convex/Uniform/Basic.lean#L147), and for real spaces in [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/d2c94a28c46fcfda4e2b6ccf297a23a39e0bca9b/lean/TopologyByExample/Theorems/Banach/Reflexivity/UniformConvex.lean#L138) under David R. MacIver's direction. Neither ingredient is imported or replayed here.

## AI Usage
OpenAI Dot developed and formalized the argument and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed Lean. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/3c518515b7e3450de10287db3f7c82b224a570e7/results/analysis/budzynska-kobayashi-local-uniform-linear-convexity/note.pdf) used the same midpoint-disk argument and constants. This revision details the attainments, zero case and prior results, and adds formal verification. The conclusions are unchanged.

## References

[1] Monika Budzyńska. Domains which are locally uniformly linearly convex in the Kobayashi distance. *Abstract and Applied Analysis*, 2003(8):513–519, 2003. [DOI](https://doi.org/10.1155/S1085337503212070)

[2] Monika Budzyńska. Local uniform linear convexity with respect to the Kobayashi distance. *Abstract and Applied Analysis*, 2003(6):367–373, 2003. [DOI](https://doi.org/10.1155/S1085337503212069)

[3] Monika Budzyńska and Tadeusz Kuczumow. A structure of common fixed point sets of commuting holomorphic mappings in finite powers of domains. *Annales Universitatis Mariae Curie-Skłodowska, Sectio A*, 57(3):23–33, 2003. [Full text](https://bc.umcs.pl/Content/23466/PDF/czas4050_57_2003_3.pdf)

[4] Monika Budzyńska, Tadeusz Kuczumow, and Simeon Reich. The common fixed point set of commuting holomorphic mappings in Cartesian products of Banach spaces. *Fixed Point Theory*, 16(1):49–66, 2015. [Full text](https://www.math.ubbcluj.ro/~nodeacj/download.php?f=151-Bud-Kuc-Reich-1219.pdf)

[5] Seán Dineen, Richard M. Timoney, and Jean-Pierre Vigué. Pseudodistances invariantes sur les domaines d’un espace localement convexe. *Annali della Scuola Normale Superiore di Pisa, Classe di Scienze*, 12(4):515–529, 1985. [Numdam](https://www.numdam.org/item/ASNSP_1985_4_12_4_515_0/)

[6] B. J. Pettis. A proof that every uniformly convex space is reflexive. *Duke Mathematical Journal*, 5:249–253, 1939. [DOI](https://doi.org/10.1215/S0012-7094-39-00522-3)

[7] András Zsák. *Part III Functional Analysis*. University of Cambridge lecture notes, Michaelmas 2025. [Notes](https://www.dpmms.cam.ac.uk/~az10000/2025-mich-partiii-func-anal-notes.pdf#page=19)
