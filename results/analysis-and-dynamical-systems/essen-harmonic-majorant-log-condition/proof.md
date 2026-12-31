# Harmonic majorants and the logarithmic endpoint (1990)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 25 December 2026; revised 31 December 2026.

**Abstract.** We prove a sharp logarithmic threshold for an explicit family of planar domains and their cylinders in every dimension $n\ge2$. The examples show that the linear-growth hypothesis in Essén's 1990 sufficient theorem for a logarithmically weighted harmonic majorant is not necessary. They also exhibit the failure of the endpoint previously established by Brossard and Chevalier. The conformal family is a modification of an earlier logarithmic example of Essén, Shea and Stanton.

For an unbounded domain $D\subset\mathbb R^n$, write $x=(x_1,\ldots,x_n)$ and let $\Psi$ denote the least harmonic majorant of $|x_1|$ when it exists. Write $\Phi(u)=|u|\log^+|u|$, with $\Phi(0)=0$. Essén [6, Theorem 2(b), p. 83] proved that if $|x|$ has a harmonic majorant and $\Psi(x)=O(|x|)$ as $|x|\to\infty$ in $D$, then $\Phi(x_1)$ has a harmonic majorant. In Remark 2 he asked the existence question and whether the extra growth condition was necessary. Hayman and Lingham restated these questions and asked how the planar growth condition relates to their counting condition (3.8).

> Is the linear-growth condition on $\Psi$ necessary? In the plane, how does it compare with condition (3.8)? Does there exist a domain on which $|x|$ has a harmonic majorant but $\Phi(x_1)$ does not?

Essén (1990), Remark 2, p. 84 [6]; Hayman–Lingham (2019), Problem 3.31, pp. 76–77 [10] (paraphrased).

The published Update 3.31 credits Brossard and Chevalier [1] with an example answering the last question. The 2018 preprint of the problem book did not yet record this result. We give an explicit family that treats both sides of the endpoint and compares the growth and counting conditions. No priority claim is made for the earlier existence result.

**Theorem 1.** *For every $p>1$ and every $n\ge2$ there is an unbounded domain $D_{p,n}\subset\mathbb R^n$ containing the origin on which $|x|$ has a harmonic majorant, while $\Phi(x_1)$ has a harmonic majorant if and only if $p>2$. For every such $p$ the least majorant $\Psi$ of $|x_1|$ fails the linear-growth hypothesis. In the plane, under the norm-majorant and normalized covering-map hypotheses of Problem 3.31, that growth condition implies but is strictly stronger than (3.8).*

*Proof.* *The conformal family.* The logarithmic model is suggested by the expression $iw/\log^2(1+w)$ at the end of [8, §6, p. 146], with $w=(1+z)/(1-z)$. As printed, this expression also has a pole at $w=0$ on the boundary. We shift the logarithm to avoid that singularity, and the large shift makes the maps conformal for all $p>1$. Fix $C>1$ with $\log C\ge8\pi p+4$. In the right half-plane put

$$
L(w)=\log(C+w),\qquad G_s(w)=wL(w)^{-s},\qquad
 F(z)=i\left(G_p\left(\frac{1+z}{1-z}\right)-G_p(1)\right).
$$

All logarithms and complex powers use the principal branch. Both $C+w$ and $L(w)$ lie in the right half-plane even for $\Re w=0$, so the expressions are regular at every finite imaginary-axis point. For $\Re w\ge0$,

$$
|L|\ge\Re L\ge\log C,\quad |\Im L|\le\frac\pi2,
 \quad |\arg L|\le\frac{\pi}{2\log C}.
$$

Differentiation gives

$$
G_p'(w)=L(w)^{-p}\left(1-\frac{pw}{(C+w)L(w)}\right).
$$

Since $|w|\le|C+w|$, the second factor differs from 1 by at most $1/4$. The phase of the first factor has modulus at most $1/8$, so its real part is at least $3/4$ of its modulus. Hence $\Re G_p'>0$. For distinct $w_1,w_2$ in the half-plane the quotient $(G_p(w_2)-G_p(w_1))/(w_2-w_1)$ is the average of $G_p'$ along their segment; its real part is positive. Thus $F$ maps the disk conformally onto the domain $D_{p,2}=F(\mathbb D)$ and $F(0)=0$. It is a proper domain, since otherwise the inverse would be a bounded entire function. Its unboundedness will follow from the growth estimate below.

*A harmonic upper bound.* Write $q=p-1>0$, $w=a+ib$ with $a\ge0$, and $\alpha=\arg L$. The sign of $\alpha$ is the sign of $b$. Since $|q\alpha|\le1/8$,

$$
\Re G_q(w)=|L|^{-q}(a\cos(q\alpha)+|b|\,|\sin(q\alpha)|)
 \ge \frac{a}{2|L|^q}.
$$

When $|b|\ge C+a$, we have $|\Im L|=|\arg(C+w)|\ge\pi/4>1/2$. Thus $|\alpha|\ge |\sin\alpha|\ge1/(2|L|)$, and $|\sin(q\alpha)|\ge2q|\alpha|/\pi\ge q/(\pi |L|)$. Also $|w|\le2|b|$, which gives $|G_p|\le(2\pi/q)\Re G_q$. If $|b|<C+a$ and $a\ge C$, then $|w|\le3a$ and $|L|\ge1$, so $|G_p|\le6\Re G_q$. In the remaining case $a<C$ and $|b|<C+a$, we have $|w|\le3C$ and $|G_p|\le3C$. Combining the cases,

$$
|G_p(w)|\le \left(6+\frac{2\pi}{p-1}\right)\Re G_{p-1}(w)+3C. \tag{1}
$$

After composition with the Cayley map and addition of $|G_p(1)|$, the right side is a harmonic majorant of $|F|$ on the disk. Its constant radial means prove $F\in H^1$, and composition with $F^{-1}$ gives the required norm majorant on $D_{p,2}$.

*The endpoint.* In the imaginary-axis boundary coordinate $it$, put $B(t)=i(G_p(it)-G_p(1))$. Since $G_p(1)$ is real, $|\Re B(t)|=|t|\Re L(it)^{-p}$. For sufficiently large $|t|$, $\log|t|\le |L(it)|\le 2\log|t|$, and the phase bound above gives

$$
\frac{3}{4\cdot2^p}\frac{|t|}{(\log|t|)^p}
 \le |\Re B(t)|\le\frac{|t|}{(\log|t|)^p}. \tag{2}
$$

Indeed $|C+it|\ge |t|$, while $\log|C+it|\le\log(2|t|)$ for $|t|\ge C$ and $|\Im L|\le\pi/2$. In particular $\log|\Re B(t)|$ is comparable to $\log|t|$ for large $|t|$. The harmonic measure from $w=1$ is $dt/[\pi(1+t^2)]$. The trace is continuous at finite $t$, and (2) on both tails gives

$$
\int_{\mathbb R}\frac{\Phi(\Re B(t))}{\pi(1+t^2)}\,dt<\infty
 \quad\Longleftrightarrow\quad
 \int^\infty\frac{dt}{t(\log t)^{p-1}}<\infty
 \quad\Longleftrightarrow\quad p>2. \tag{3}
$$

The boundary theorem for $H^1$ functions identifies the finite continuous trace with the radial boundary values almost everywhere and recovers $\Re F$ by the Poisson formula [5, Chapter 2]. The nonnegative function $\Phi$ is convex: on $[0,\infty)$ it is the nondecreasing convex function $\max(u\log u,0)$, composed with absolute value. If the integral in (3) is finite, its Poisson extension is finite at every disk point, by comparability of the kernel at each fixed point with that at the center. Jensen's inequality shows that it majorizes $\Phi(\Re F)$. Conversely, any harmonic majorant, pulled back to the disk, dominates the radial means of $\Phi(\Re F)$ at the center, so Fatou's lemma forces the boundary integral to be finite. This proves the exact threshold on $D_{p,2}$.

*Least-majorant growth.* Apply the same Poisson argument to the convex function $|u|$. Its integrable boundary data give a harmonic majorant; it is the least one, since any harmonic majorant dominates this Poisson integral by applying the Poisson formula on smaller disks and then Fatou's lemma. In the corresponding half-plane coordinate the least majorant is therefore

$$
\Psi\bigl(i(G_p(w)-G_p(1))\bigr)
 =\int_{\mathbb R}\frac{\Re w}{\pi[(\Re w)^2+(t-\Im w)^2]}
 |\Re B(t)|\,dt.
$$

For $R>0$ define $X_R=i(G_p(R)-G_p(1))$. Since $G_p(R)=R/[\log(C+R)]^p$, we have $|X_R|\to\infty$ and, eventually, $|X_R|\le2R/(\log R)^p$. The first assertion follows from $\log(C+R)\le2\log R$ for large $R$ and $R/(\log R)^p\to\infty$. Restrict the integral defining $\Psi(X_R)$ to $t\ge R$. With $a_p=3/(4\cdot2^p)$, (2) yields, for large $R$,

$$
\Psi(X_R)\ge\frac{a_p R}{2\pi}\int_R^\infty\frac{dt}{t(\log t)^p}
 =\frac{a_p}{2\pi(p-1)}\frac{R}{(\log R)^{p-1}}. \tag{4}
$$

It follows that $\Psi(X_R)/|X_R|\to\infty$ for every $p>1$. In particular $p=3$ shows the linear-growth condition is not necessary; $p=2$ gives the negative endpoint.

*Comparison with the counting condition.* For a normalized universal covering $f:\mathbb D\to D$ in the plane, let $N(1,iv;f)$ denote the radius-one Nevanlinna counting function. The condition in Hayman–Lingham's Problem 3.31 is

$$
\int_{\mathbb R}N(1,iv;f)\log^+|v|\,dv<\infty. \tag{5}
$$

Here $f(0)=0$; the convention at the sole value $v=0$ with a central preimage does not affect the weighted integral. The norm-majorant assumption gives $f\in H^1$ by harmonic mean values. If the growth hypothesis holds, Essén's Theorem 2(b) gives a harmonic majorant of $\Phi(x_1)$; pulling it back bounds the radial integrals defining $\Re f\in L\log L$. Essén–Shea–Stanton [8, Theorem 1, p. 128] give precisely the equivalence of this condition with (5) for $f\in H^1$. Conversely, the conformal map $F$ for $p=3$ has (5), by the same theorem and the established log-majorant, but fails the growth hypothesis by (4). For the counting theorem we use the statement in Theorem 1; the later erratum [9] corrects an equation concerning noncovering maps in §5, not this theorem.

*Cylinders in all dimensions.* For $n>2$ set $D_{p,n}=D_{p,2}\times\mathbb R^{n-2}$. These are connected open domains. For Brownian motion $B_s$ starting at $X\in D_{p,n}$, the cylinder exit time $\tau$ is exactly the exit time of its planar projection. Burkholder's exit-time theorem [2, Theorem 1] (see also [3]) gives $\mathbb E_X\sqrt\tau<\infty$ at every starting point: precomposition by a disk automorphism preserves the norm-majorant property just proved and hence $H^1$, with the starting point subtracted if necessary. By the Burkholder–Davis–Gundy inequality [4, Theorem 1.1 and §5] at bounded stopping times and monotone convergence, $\mathbb E_X\sup_{s\le\tau}|B_s-X|<\infty$. Uniform integrability then gives $\mathbb E_X B_\tau=X$. Thus $H(X)=\mathbb E_X|B_\tau|$ is finite and majorizes $|X|$ by Jensen. The strong Markov property gives the mean-value property at every interior ball with compact closure in the domain, so $H$ is harmonic.

Planar harmonic functions lift to harmonic functions independent of the last $n-2$ coordinates. To see that the least first-coordinate majorant in the cylinder is the lift of $\Psi$, let $h$ be any harmonic majorant of $|x_1|$ there. For $r<1$, with the starting planar point in $F(r\mathbb D)$, stop when the planar projection exits $F(r\mathbb D)$. Positivity of $h$ and localization of its harmonic martingale, followed by Fatou, show that $h(X)$ dominates the expected absolute first coordinate at that exit. Conformal invariance of planar harmonic measure identifies this expectation with the disk Poisson integral on radius $r$. The radial $H^1$ boundary values converge in $L^1$, and for each fixed starting point the smaller-disk kernels converge uniformly to the disk kernel. As $r\uparrow1$ the expectations converge to the planar least majorant at the starting planar point. Hence every such $h$ dominates the lift and the lift is least.

For $p>2$, lifting the planar log-majorant proves existence. For $1<p\le2$, applying the same optional-sampling inequality to any putative nonnegative majorant of $\Phi(x_1)$ at $X=0$, and then Fatou on the radial means, would imply the finite integral in (3), a contradiction. Finally the points $(X_R,0,\ldots,0)$ in the cylinder have the same norms and same least-majorant values as $X_R$ in the plane. Thus the growth obstruction and unboundedness hold in every dimension. □

## Related work and scope

Essén and Haliste [7] obtain harmonic-majorization thresholds for approximately conical domains. Essén–Shea–Stanton [8, §6] study related regions and the logarithmic prototype used here. The literal example on p. 146 is singular also at $w=0$, whereas our shifted family is regular there. Brossard and Chevalier's 1993 result is credited in the 2019 edition of the problem book as resolving existence of a norm-majorant without a log-majorant. We have not recovered that full paper, so do not claim priority for the remaining comparison or for the parameterized construction. Our theorem supplies a single explicit family with an exact logarithmic threshold and a least-majorant growth estimate. It is not a new necessary and sufficient geometric criterion for general domains.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/1f4eae8139de51f4701e7210e563fdf70dd525d2/results/analysis-and-dynamical-systems/essen-harmonic-majorant-log-condition/lean) verifies the exact conformal family, the harmonic bound (1), the two-sided boundary estimates and integrability threshold, the quantitative lower bound (4), the strict planar implication and the cylinder extension in every dimension. The statements are checked from explicit external classical inputs: open mapping, holomorphic inverse and Liouville; Hardy $H^1$ boundary convergence, Poisson harmonicity and Jensen/Fatou comparison; connected products and harmonic lifts; Brownian exit-law and moment theorems, stopped martingale inequalities, optional sampling, strong Markov and planar exit distributions; and Essén's sufficient theorem and the counting theorem. The analytic and stochastic inputs are stated as general typed hypotheses, not as conclusions specialized to this family. The construction, threshold and strict failure of linear growth are proved from them. The ten exact modules were independently replayed using Lean 4.33.1 and Mathlib; Brownian motion itself and the external classical theorems are not formalized end to end.

## AI Usage

OpenAI Dot selected the question and developed the original analytic proof. A separate formalization used the explicit harmonic bound (1) and quantitative estimates in place of the earlier angular-integrability argument. This revision follows that proof.

## AI Reviewers

Separate OpenAI Dot researchers checked the original questions, mathematical argument, classical premises and literature. An independent formalization reviewer replayed the exact ten modules and checked the theorem statements and their hypotheses.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/essen-harmonic-majorant-log-condition/note.pdf) used an angular upper envelope for $H^1$ and boundary asymptotic equivalents. This revision follows the formalized harmonic upper bound and explicit two-sided estimates, adds the independent verification, corrects the attribution using the published 2019 Update 3.31 and the earlier logarithmic prototype, and corrects Haliste's given name. The mathematical conclusions are unchanged; the historical existence result is not claimed as new.

## References

[1] Jean Brossard and Lucien Chevalier. Majoration harmonique et mouvement Brownien. *Illinois Journal of Mathematics*, 37(1):33–48, 1993. [DOI](https://doi.org/10.1215/ijm/1255987247)

[2] Donald L. Burkholder. $H^p$ spaces and exit times of Brownian motion. *Bulletin of the American Mathematical Society*, 81(3):556–558, 1975. [DOI](https://doi.org/10.1090/S0002-9904-1975-13736-0)

[3] Donald L. Burkholder. Exit times of Brownian motion, harmonic majorization, and Hardy spaces. *Advances in Mathematics*, 26(2):182–205, 1977. [DOI](https://doi.org/10.1016/0001-8708(77)90029-9)

[4] Donald L. Burkholder, B. J. Davis, and R. F. Gundy. [Integral inequalities for convex functions of operators on martingales](https://digicoll.lib.berkeley.edu/nanna/record/113227/files/math_s6_v2_article-16.pdf). In *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, vol. II: Probability Theory, pp. 223–240. University of California Press, 1972.

[5] Peter L. Duren. *[Theory of $H^p$ Spaces](https://shop.elsevier.com/books/theory-of-h-superscript-p-spaces/duren/978-0-12-225150-4)*. Academic Press, New York, 1970.

[6] Matts Essén. A generalization of the M. Riesz theorem on conjugate functions and the Zygmund $L\log L$-theorem to $\mathbb R^d$, $d\ge2$. *Annales Academiae Scientiarum Fennicae, Series A I Mathematica*, 15:83–105, 1990. [DOI](https://doi.org/10.5186/aasfm.1990.1509)

[7] Matts Essén and Kersti Haliste. A problem of Burkholder and the existence of harmonic majorants of $|x|^p$ in certain domains in $\mathbb R^d$. *Annales Academiae Scientiarum Fennicae, Series A I Mathematica*, 9:107–116, 1984. [DOI](https://doi.org/10.5186/aasfm.1984.0906)

[8] Matts Essén, Daniel F. Shea, and Charles S. Stanton. A value-distribution criterion for the class $L\log L$ and some related questions. *Annales de l’Institut Fourier*, 35(4):127–150, 1985. [DOI](https://doi.org/10.5802/aif.1030)

[9] Matts Essén, Daniel F. Shea, and Charles S. Stanton. Erratum: A value-distribution criterion for the class $L\log L$ and some related questions. *Annales de l’Institut Fourier*, 35(4):1, 1985. [DOI](https://doi.org/10.5802/aif.1035)

[10] Walter K. Hayman and Eleanor F. Lingham. *Research Problems in Function Theory*. Springer, Cham, 2019. [DOI](https://doi.org/10.1007/978-3-030-25165-9) · [arXiv:1809.07200v1](https://arxiv.org/abs/1809.07200v1)
