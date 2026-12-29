# Arithmetic independence posets need not be determined by the arithmetic matroid (2019)

**Abstract.** Pagaria and Paolini asked whether all representations of an arithmetic matroid have isomorphic arithmetic independence posets. We give two essential integer representations of a torsion-free arithmetic matroid on four elements with non-isomorphic posets. The underlying matroid is free. The construction encodes four parallel classes of lines in a finite affine plane; their projective cross-ratio is recovered from the unlabeled poset. For primes tending to infinity, the number of distinct posets for a single four-element arithmetic matroid can grow without bound.

## The question

A representation of an arithmetic matroid $(E,\operatorname{rk},m)$ consists of a finitely generated abelian group $G$ and vectors $v_i\in G$, $i\in E$, such that
$$
 \operatorname{rk}(I)=\operatorname{rk}\langle v_i:i\in I\rangle,\qquad
 m(I)=|\operatorname{Tor}(G/\langle v_i:i\in I\rangle)|
 \quad (I\subseteq E).
$$
Here $\operatorname{Tor}$ denotes the torsion subgroup. The representation is essential when $\operatorname{rk}(G)=\operatorname{rk}(E)$; an arithmetic matroid is torsion-free when $m(\varnothing)=1$. These conventions are those of ([Pagaria–Paolini (2021)](https://arxiv.org/abs/1908.04137v1), Definition 2.4).

When $G$ is free, the associated central toric arrangement consists of the hypertori $H_i=\{\chi\in\operatorname{Hom}(G,\mathbb C^*):\chi(v_i)=1\}$. Its arithmetic independence poset has elements $(I,W)$ where $I$ is an independent subset of $E$ and $W$ is a connected component of $\bigcap_{i\in I}H_i$. Its order is
$$
 (I,W)\le (I',W')\quad\Longleftrightarrow\quad
 I\subseteq I'\ \text{and}\ W\supseteq W'.
$$
Pagaria and Paolini ([Pagaria–Paolini (2021)](https://arxiv.org/abs/1908.04137v1), Definition 8.2 and Question 8.3) ask:

> Are the arithmetic independence posets of the representations of an arithmetic matroid always pairwise isomorphic?


See [arXiv:1908.04137v1, p. 18 (2019)](https://arxiv.org/pdf/1908.04137v1#page=18). The question is unchanged in the 2021 journal version and was repeated in ([Pagaria (2019 thesis)](https://www.dm.unibo.it/~roberto.pagaria/Thesis_phd.pdf), Question 3.5.5, p. 105). We answer it negatively.

**Theorem.**
For every prime $p\ge7$, a torsion-free arithmetic matroid on $E=\{1,2,3,4\}$ with free underlying matroid and multiplicities
$$
 m(I)=
 \begin{cases}
 1,&|I|\le2,\\
 p,&|I|=3,\\
 p^2,&|I|=4
 \end{cases}
$$
admits at least $\lceil(p-2)/6\rceil$ pairwise non-isomorphic arithmetic independence posets from essential integer representations. In particular two non-isomorphic posets occur for $p=7$.


## Integer representations and component groups

Fix $p\ge7$, put $V=\mathbb F_p^2$, and choose $\lambda\in\mathbb F_p\setminus\{0,1\}$. Let $\phi_\lambda:\mathbb Z^4\to V$ be the surjection sending the standard basis vectors to
$$
 h_1=(1,0),\quad h_2=(0,1),\quad h_3=(1,1),\quad h_4=(1,\lambda).
$$
Taking the integer representative $2\le\lambda\le p-1$, the kernel $L_\lambda$ has lattice basis
$$
 (p,0,0,0),\ (0,p,0,0),\
 (-1,-1,1,0),\ (-1,-\lambda,0,1).
$$
Indeed the two defining congruences are $n_1+n_3+n_4=0$ and $n_2+n_3+\lambda n_4=0$ modulo $p$. Let $G_\lambda=\operatorname{Hom}(L_\lambda,\mathbb Z)$ and restrict the four standard coordinate functionals $v_i=e_i^*|_{L_\lambda}$ to this lattice. In the dual basis the column matrix is
$$
 A_\lambda=
 \begin{pmatrix}
 p&0&0&0\\
 0&p&0&0\\
 -1&-1&1&0\\
 -1&-\lambda&0&1
 \end{pmatrix}.
$$
It has determinant $p^2$. Thus every subset of columns is independent and the representation is essential in a free group of rank four. Each column is primitive, so its hypertorus is connected.

We give an elementary component description, a special case of the layer-group construction in ([Lenz (2017)](https://arxiv.org/abs/1708.06646v2)). Identify the complex torus $T_\lambda$ with $\mathbb C^4/L_\lambda$: in the displayed lattice basis this is the usual coordinatewise exponential description of $(\mathbb C^*)^4$. The character $v_i$ is $z\mapsto e^{2\pi\mathrm{i} z_i}$, and $H_i$ is its kernel.

For $I\subseteq E$, put $J=E\setminus I$, and let $V_J=\operatorname{span}_{\mathbb F_p}\{h_j:j\in J\}$ with $V_\varnothing=0$. Write $\mathbb C^J$ and $\mathbb Z^J$ for the corresponding coordinate subspaces and integer subgroups. The inverse image of the intersection of the $H_i$, $i\in I$, is $\mathbb Z^4+\mathbb C^J$.

The connected components of this intersection are indexed by
$$
 \mathbb Z^4/(L_\lambda+\mathbb Z^J)\cong V/V_J.
$$
To see this, on $\mathbb Z^4+\mathbb C^J$ the coordinates indexed by $I$ are integers. They determine, modulo $L_\lambda+\mathbb Z^J$, the class of any integer offset $n$ in the expression $n+\mathbb C^J$. This class is well-defined on the torus, locally constant, and takes every value of the quotient. Each fiber is the image of one affine coordinate subspace $n+\mathbb C^J$ and is connected. The fibers are therefore exactly the connected components.

In terms of characters the simultaneous kernel is
$\operatorname{Hom}(G_\lambda/\langle v_i:i\in I\rangle,\mathbb C^*)$.
By the structure theorem for finitely generated abelian groups, its number of connected components is the order of the torsion subgroup of the quotient group, namely $m(I)$. As the four directions $h_j$ are distinct, any two span $V$. Consequently $|V/V_J|$ is $1$, $p$, or $p^2$ according as $|J|\ge2$, $|J|=1$, or $|J|=0$. This proves the claimed common multiplicity function for all $\lambda$.

## Recovering four directions from the poset

The component description also specifies incidence. If $I\subseteq I'$, write $J=E\setminus I$ and $J'=E\setminus I'$. A component indexed by $a+V_J$ contains the component indexed by $b+V_{J'}$ exactly when
$$
 b+V_{J'}\subseteq a+V_J.
$$
Indeed, if $b-a\in V_J$, the integer offsets of their affine lifts can be chosen to differ by an element of $L_\lambda+\mathbb Z^J$, placing the smaller coordinate subspace with directions $J'$ inside the larger one. Conversely containment implies equality of the images in $V/V_J$.

The elements below $(I,W)$ correspond to the subsets of $I$: each such subset specifies the unique component of the corresponding intersection containing $W$. Thus the poset is graded with rank $|I|$. Every element is below a rank-four element, since each coset $a+V_J$ contains a point. The rank-four elements are the $p^2$ points of $V$, while the rank-three elements are the $4p$ affine lines of directions $\mathbb F_p h_j$, $1\le j\le4$. A rank-three element is below precisely the rank-four points on its line. This identifies a point-line incidence structure intrinsically in the poset.

Distinct lines of the same direction have disjoint point sets, whereas lines of different directions meet at one point. Hence the four parallel classes can be recovered from incidence alone. In particular an abstract isomorphism of the two posets would preserve ranks and induce a point bijection that maps the four classes of lines onto the four target classes, possibly permuting them.

**Such a point bijection is affine.**
Consider an isomorphism between two of these four-direction incidence structures. Translate the target to send the image of zero to zero. Choose any three direction classes and the three corresponding target classes. An invertible linear change of coordinates in each plane sends the three selected directions, in their chosen order, to horizontal, vertical, and slope one: choose basis vectors in the first two directions, then rescale them using the two nonzero coordinates of the third direction. After these changes the point bijection preserves each of the three named line classes.

Since horizontal and vertical lines are preserved, the map has the form
$f(x,y)=(g(x),h(y))$, where $g,h$ are permutations of $\mathbb F_p$ fixing zero. Preservation of the diagonal through zero gives $g=h$. Each line $y=x+d$ is sent to another line of slope one, so $g(x+d)-g(x)$ is independent of $x$. Setting $x=0$ gives
$$
 g(x+d)=g(x)+g(d).
$$
The field is prime, so $g(x)=g(1)x$ with $g(1)\ne0$. Undoing the coordinate changes and translation proves that the original point map was affine, with invertible $\mathbb F_p$-linear part. Its action on directions is projective linear.

Conversely, an affine map carrying one four-direction set to another induces a matching permutation of $E$. It sends the rank-three line cosets and rank-four point cosets to their counterparts; for $|I|\le2$ the coset is unique. The containment criterion above therefore makes it an isomorphism of the full posets. We have proved that these independence posets are isomorphic exactly when their unordered four direction sets are projectively equivalent.

## The cross-ratio obstruction

In slope coordinates the directions are
$$
 D_\lambda=\{\infty,0,1,\lambda\}\subset\mathbb P^1(\mathbb F_p).
$$
The projective cross-ratio is the value of the fourth entry after the unique projective map taking the first three ordered entries to $\infty,0,1$. Permuting the four entries changes this value only within the set
$$
 \left\{\lambda,\frac{1}{\lambda},1-\lambda,\frac1{1-\lambda},
       \frac{\lambda}{\lambda-1},\frac{\lambda-1}{\lambda}\right\}.
$$
For completeness, the normalized parameter for an ordered quadruple $(a,b,c,d)$ is $(d-b)(c-a)/((d-a)(c-b))$, with the usual limiting expressions when an entry is infinity. The three adjacent transpositions act by $u\mapsto1/u,\ u\mapsto1-u,\ u\mapsto1/u$, respectively. These transformations generate exactly the displayed set of possible values.

For $p=7$ this set is $\{2,4,6\}$ when $\lambda=2$, and $\{3,5\}$ when $\lambda=3$. The orbits are disjoint. Thus $A_2$ and $A_3$ represent the same arithmetic matroid but give non-isomorphic arithmetic independence posets. More generally, each projective-equivalence class contains at most six of the $p-2$ possible parameters. There are at least $\lceil(p-2)/6\rceil$ distinct posets, as required.

## Relation to the poset of layers

In general, the poset of layers forgets the independent index set and remembers only the connected component, ordered by reverse containment. It need not agree with the arithmetic independence poset. In our free-matroid examples, however, each component $W$ of an intersection indexed by $I$ has dimension $4-|I|$. If $W$ were contained in an extra hypertorus $H_j$, $j\notin I$, it would lie in an intersection of dimension $3-|I|$, impossible by independence of $I\cup\{j\}$. Consequently $I$ is exactly the set of hypertori containing $W$. If $W\supseteq W'$, every hypertorus containing $W$ also contains $W'$, so the corresponding index sets satisfy $I\subseteq I'$. Forgetting $I$ is an order-isomorphism from the independence poset to the layer poset.

The same example thus disproves the literal statement of ([Pagaria (2019 thesis)](https://www.dm.unibo.it/~roberto.pagaria/Thesis_phd.pdf), Theorem 3.2.7, p. 90), which asserts that all representations of a torsion-free arithmetic matroid with modular underlying matroid have isomorphic layer posets. Our matroid is torsion-free since $m(\varnothing)=1$; its free underlying matroid is modular because $\operatorname{rk}(I)=|I|$ and the set cardinality modular identity holds for all subsets.

We can locate the difficulty in the proof of that theorem. The preceding ([Pagaria (2019 thesis)](https://www.dm.unibo.it/~roberto.pagaria/Thesis_phd.pdf), Lemma 3.2.5, pp. 89–90) claims that compatible bijections on all pairwise pushouts of quotient maps suffice to lift to one compatible bijection on the original groups. Take $V=V'=\mathbb F_7^2$ with quotient maps $q_1(x,y)=x$, $q_2(x,y)=y$, $q_3(x,y)=x+y$ on both sides. Take the coordinate bijections $f_1=f_2=\operatorname{id}$ and $f_3(z)=2z$. Each pairwise pushout is the trivial group, since each pair of distinct kernels spans $V$, so the lemma's pairwise compatibility holds. But a joint lift $f:V\to V'$ would satisfy $q_1 f=q_1$ and $q_2 f=q_2$, hence $f=\operatorname{id}$. It cannot satisfy $q_3 f=2q_3$. In the asserted inductive step, replacing the first two quotients by their pullback gives a new pairwise compatibility condition with the third quotient which the original pairwise conditions do not ensure. This explains why the thesis theorem does not preclude the counterexample. This observation is a correction to the cited theorem, not an additional original open question.

## Related results and scope

The layer-group viewpoint and arithmetic independence-poset framework appear in ([Lenz (2017)](https://arxiv.org/abs/1708.06646v2); [Lenz (2017)](https://arxiv.org/abs/1709.03834); [D'Alì–Delucchi (2021)](https://doi.org/10.4171/JCA/53)). Earlier, Pagaria ([Pagaria (2019)](https://arxiv.org/abs/1804.05767v3)) gave non-isomorphic layer posets for the same arithmetic matroid of rank three on four elements. The motivating example in ([Pagaria–Paolini (2021)](https://arxiv.org/abs/1908.04137v1), Section 8) has exactly those kinds of layer differences, but all its arithmetic independence posets are isomorphic. The present construction instead uses a free matroid and a four-direction incidence structure to obtain non-isomorphic independence posets. We classify only the representations in this family up to poset isomorphism, not every representation of the arithmetic matroid. Classical cross-ratio classification is not claimed new. The related poset-of-torsions framework for a fixed realization is generalized in ([Borzì–Martino (2019)](https://arxiv.org/abs/1909.00332)); Bibby's matroid schemes ([Bibby (2022)](https://arxiv.org/abs/2203.15094v2)) address a different structure and cite the earlier layer-poset non-determination. The uniqueness theorem for weakly multiplicative arithmetic matroids ([Lenz (2019)](https://arxiv.org/abs/1704.08607)) does not apply here, because the unique basis has multiplicity $p^2$, whereas the product of its singleton multiplicities is $1$.

## AI Usage
OpenAI Dot developed the four-direction construction and proof.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematics, exact original question and scoped prior work, and identified the contradiction to the earlier thesis theorem and the faulty pairwise compatibility lemma. No human peer review or proof-assistant verification is claimed.
