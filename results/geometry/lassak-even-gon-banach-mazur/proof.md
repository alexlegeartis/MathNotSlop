# The remaining even-gon distances from a square

Original question: [Lassak (2020/2021)](https://arxiv.org/pdf/2008.01653v2#page=9).

## The conjectured distances

Let $P_N$ denote the regular $N$-gon in the unit circle, with one vertex $(1,0)$. Lassak Lassak (2020/2021), Section 4 following Theorem 2, conjectures equality in his two upper bounds for $\delta_{BM}(P_4,P_{8j+2})$ and $\delta_{BM}(P_4,P_{8j+6})$. The hexagon and multiples of four are already treated in the source. We prove the two conjectured families. For symmetric bodies it suffices to find a centered inscribed parallelogram $Q$ with $P_N\subset\lambda Q$; centering general affine containment follows by averaging the inclusions with their negatives.

#### Theorem.

For $N=4k+2\ge6$ put $t=\pi/N$, $c=\cos t$, $s=\sin t$. Let $\alpha=\pi/4-t/2$ if $N\equiv2\pmod8$, and $\alpha=\pi/4+t/2$ if $N\equiv6\pmod8$. Then writing $C=\cos\alpha$, $S=\sin\alpha$, $$\delta_{BM}(P_4,P_N)=L=C+S/c.$$

## Upper bound and angular localization

The diamond $Q_0=\operatorname{conv}\{\pm(1,0),\pm(0,c)\}$ lies in $P_N$. Its gauge is $|z_1|+|z_2|/c$, whose maximum on $P_N$ occurs at the first-quadrant vertex closest in angle to $\gamma=\arctan(1/c)$. Since $\pi/4\le\gamma\le\pi/4+t/2$, that vertex has angle $\alpha$. Thus the covering factor is $L$, and $L\le\sqrt2/c$. In the first congruence class, $\sin(2\alpha)=c$ gives $S/c=1/(2C)$; in the second, $c=\sin((4j+2)\pi/N)$. These are exactly Lassak’s formulas.

For the converse, after centering, move each pair of opposite parallelogram vertices radially out to the boundary of $P_N$. This preserves inscription and can only improve the covering factor. Write $Q=\operatorname{conv}\{\pm x,\pm y\}$, let $\delta\in(0,\pi)$ be the angle from $x$ to $y$, and let $D=\det(x,y)>0$. Its gauge gives $$\lambda=\max_{z\in P_N}\frac{|\det(z,y)|+|\det(x,z)|}{D}.$$ Since the disk of radius $c$ lies in $P_N$ and $\|x\|,\|y\|\le1$, $$\lambda\ge c\frac{\max(\|x+y\|,\|x-y\|)}{D}
 \ge c\sqrt{\frac{2}{1-|\cos\delta|}}.$$ For the last inequality, after division by $\|x\|\|y\|$ the squared maximum numerator is at least $2+2|\cos\delta|$. If $|\delta-\pi/2|\ge t$, this lower bound exceeds $\sqrt2/c\ge L$ because $c^4-(1-s)=s(1-2s+s^3)>0$ for $0<s\le1/2$. Hence assume $|\delta-\pi/2|<t$.

By dihedral symmetry arrange the angle $a$ of $x$ in $[0,t]$, with $y$ chosen at angle $b=a+\delta$. Then $\pi/2-t<b<\pi/2+2t$. If $b\le\pi/2+t$, the two boundary vertices lie on the edges with endpoint angles $0,2t$ and $\pi/2-t,\pi/2+t$. Otherwise interchange them by $(x',y')=(Ry,-Rx)$ with $R$ rotation through $-(\pi/2+t)$, a multiple of $2t$. The new angles lie in $[0,t]$ and $[\pi/2-t,\pi/2]$. Thus always $$x=(p,q),\quad p=1-q\tan t,\quad 0\le q\le sc,
 \qquad y=(r,c),\quad -s\le r\le s.$$

## Two vertex inequalities

Testing the gauge at the two actual regular vertices $(C,S)$ and $(-C,S)$ and taking the appropriate signs gives $$\lambda D\ge cC+pS+|qC+rS|,$$ where $D=pc-qr$. Subtracting $LD$ yields $$D(\lambda-L)\ge c(1-p)C+qrL+|qC+rS|.\tag{1}$$ For $r\ge0$ the right side is nonnegative, proving the bound. Otherwise put $q=scu$, $r=-sw$, $0\le u,w\le1$, and $\kappa=cC$, $\beta=S$, $M=\kappa+\beta$. Then $p=1-s^2u$ and the right side of (1) divided by $s$ becomes $$F(u,w)=su(\kappa-Mw)+|\kappa u-\beta w|.$$ A second legitimate normalization exchanges $x,y$, rotates by $-(\pi/2+t)$ and reflects in the horizontal axis; direct substitution gives parameters $(1-w,1-u)$ and the same $D$. Thus $D(\lambda-L)\ge sF(1-w,1-u)$ too.

If $\lambda<L$, both $F(u,w)$ and $F(1-w,1-u)$ are strictly negative. The first implies $w>\kappa/M$, and the second implies $u<\beta/M$. Write $p_*=\kappa/M$. In this rectangle $\kappa u-\beta w<0$, and hence $$F(u,w)=(\beta-suM)(w-p_*)+\kappa(1-p_*-u)>0,$$ since $s\le1/2$ and $u<\beta/M$. This contradiction proves $\lambda\ge L$. The matching upper bound completes the theorem.

## Centered boundary-inscribed equality cases

For $\lambda=L$ and $r\ge0$, (1) forces $q=r=0$. If $r\le0$, the two nonpositive $F$ inequalities similarly force, on the square boundary, $(u,w)=(0,0)$ or $(1,1)$, corresponding to the same diamond up to symmetry. In its interior they force $u=\beta/M,w=\kappa/M$ by the nonnegative expression above. This second diamond also attains equality. Indeed, put $e=-1$ in the first congruence class and $e=1$ in the second. Then $\tan\alpha=(1+es)/c$, $u=1/(2-es)$, $w=(1-es)/(2-es)$. With $v=sw$, the two signed support vectors in the gauge, after first-quadrant reflection, are $$(c-q,p+v),\qquad(c+q,p-v).$$ Their slopes are $(1+s)/c$ and $(1-s)/c$ respectively. One direction is $\alpha$ and the other is adjacent to it by exactly $t$, halfway between consecutive regular vertices. Both support functions therefore attain their maxima at $(C,S)$. Equation (1) is exact there, with $F=0$, so the second diamond attains $L$. This classifies centered boundary-inscribed optimizers, not general translated or non-boundary-inscribed minimizers. The known hexagon case is recovered; odd-gon distances and other polygon pairs are not addressed.

## AI Usage

OpenAI Dot selected and screened Lassak’s conjectures and derived the angle localization, paired determinant inequalities and centered equality classification.

## AI Reviewers

The root independently checked the primary formulas, centering, angle normalization and both signed support inequalities, exchange symmetry and equality cases. No human peer review or formal verification is claimed.

Bibliographic details and citations are in the [TeX source](note.tex) and [references](refs.bib).
