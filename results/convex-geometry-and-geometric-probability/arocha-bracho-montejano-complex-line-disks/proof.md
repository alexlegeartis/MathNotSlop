# Proof

## Questions and construction

 Arocha, Bracho
and Montejano [@abm Theorems 2.4 and 2.6 and their following remarks]
define a complex symmetric body as a translate of a body invariant under
multiplication by all unit complex numbers. Their hyperplane-section
theorem requires complex dimension at least three; they suggest failure
for $n=2$. Their projection theorem uses subspaces of dimension at least
two and asks about complex lines. The latter question is repeated in
their survey [@survey].

Work in $\mathbb C^n$, $n\ge2$, with real Euclidean scalar product. On
the unit sphere set $$f(u)=\operatorname{Re}(u_1)|u_2|^2,\qquad
 c(v)=\overline{v_1}|v_2|^2.$$ For a unit vector $v$, identify its
complex line $L$ with $\mathbb C$ through $\zeta\mapsto\zeta v$. Under
phase rotations,
$$f(e^{it}v)=\operatorname{Re}(e^{it}\overline{c(v)}).$$ This is a first
harmonic on each complex circle. The function $f$ is odd, zero on every
coordinate complex line, but nonzero at $(e_1+e_2)/\sqrt{2}$; it is not
the restriction of a real linear functional. -2.8ex -0.8ex -.2ex 1.45ex
.2exA regularity observation If a positive analytic function
$q_\epsilon$ on the sphere converges to $1$ in $C^2$ as $\epsilon\to0$,
its homogeneous extension $Q_\epsilon(x)=|x|q_\epsilon(x/|x|)$ is convex
for small $\epsilon$, with $Q_\epsilon(0)=0$. Indeed the Hessian at a
unit vector has radial kernel and is
$\nabla^2_S q_\epsilon+q_\epsilon I$ on its tangent space, uniformly
positive for small $\epsilon$. Homogeneity gives a positive semidefinite
Hessian off the origin; on lines through zero the left and right slopes
at zero are $-q_\epsilon(-u)<0<q_\epsilon(u)$. Hence $Q_\epsilon$ is
sublinear. Its support body has analytic positively curved boundary
parametrized by $\nabla Q_\epsilon(u)$, with principal radii given by
the positive tangent Hessian.

Its sublevel body $\{Q_\epsilon\le1\}$ is also analytic and positively
curved. Euler's identity gives $\nabla Q_\epsilon(x)\cdot x=1$ on the
level, so the radial Hessian kernel is transverse to the level tangent
space. The second fundamental form is the Hessian restricted to that
tangent space divided by the nonzero gradient norm, thus positive
definite. -2.8ex -0.8ex -.2ex 1.45ex .2exDisk projections without
symmetry Let $K_P$ be the body with support function on the sphere
$$h_P(u)=1+\epsilon f(u)$$ for small nonzero $\epsilon$. The observation
gives the analytic, positively curved body. Orthogonal projection to $L$
restricts support to the unit circle of $L$, on which the support is
$$1+\operatorname{Re}(e^{it}\overline{\epsilon c(v)}).$$ This is exactly
the support of the unit disk centered at $\epsilon c(v)$. Hence every
complex line projection is a unit disk; indeed the body has real
constant width two.

If $K_P$ had a real center of symmetry $a$, the odd part of its support
would equal $a\cdot u$. Here that odd part equals $\epsilon f(u)$, not a
real linear functional. Thus no real center exists, and in particular
there is no complex symmetry. -2.8ex -0.8ex -.2ex 1.45ex .2exDisk
sections through the origin without symmetry Let $K_S$ have radial
function $$\rho_\epsilon(u)=\epsilon f(u)+\sqrt{1+\epsilon^2f(u)^2}.$$
Its reciprocal $q_\epsilon(u)=\sqrt{1+\epsilon^2f(u)^2}-\epsilon f(u)$
is analytic, positive and converges to one in $C^2$. Use the homogeneous
gauge $Q_\epsilon$ from Section 2 and define $K_S=\{Q_\epsilon\le1\}$.
It is compact, convex, analytic and positively curved, with the origin
in its interior.

In $L$ the radial endpoint at phase $e^{it}$ is the positive root of
$$r^2-2\epsilon\operatorname{Re}(e^{it}\overline{c(v)})r-1=0 .$$ The
other root is negative. Equivalently the complete section is the disk
$$K_S\cap L=\{\zeta v:|\zeta-\epsilon c(v)|^2
 \le1+\epsilon^2|c(v)|^2\}.$$ Thus in dimension two every complex
hyperplane section through the origin is a disk.

Suppose a real center $a$ existed. A bounded body has at most one
center, because the composition of reflections in two distinct centers
would give a nonzero preserving translation. The unitary involution
$(u_1,u_2,\dots,u_n)\mapsto(u_1,-u_2,\dots,-u_n)$ preserves $f$ and
hence $K_S$. It must fix $a$; thus $a$ lies on the first coordinate
complex line. Its section there is the unit disk centered at zero, and
symmetry about $a$ restricts to that section. Consequently $a=0$. Yet
$\rho_\epsilon(u)\ne\rho_\epsilon(-u)$ when $f(u)\ne0$, a contradiction.

#### Scope.

Both examples have no real or complex center. The section example gives
disks through one fixed point only; it does not contradict the theorem
on all affine complex lines or the hyperplane theorem in higher complex
dimensions. The line projection example applies in all $n\ge2$;
dimension one is trivial. The 2022 survey's printed 2026 version was not
accessible in full; we anchor the questions to the 2021 original and do
not claim exhaustive priority.

#### AI Usage.

OpenAI Dot developed the first-harmonic support and radial
constructions.

#### AI Reviewers.

Independent mathematical and primary-source review checked the gauge,
curvature and symmetry obstructions.
