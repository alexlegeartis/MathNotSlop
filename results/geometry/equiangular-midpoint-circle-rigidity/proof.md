# Original question

A circumscribed polygon has each side on a support line of the convex curve. In the equiangular case the outward normals advance in steps of $2\pi/n$. For fixed $n\geq5$, Aguilar-Arteaga and coauthors assumed that for every such $n$-gon

> “the midpoints of its sides belong to $\gamma$. Then $\gamma$ is a circle.” *[Aguilar-Arteaga et al., Conjecture 1, manuscript p. 14](https://www.researchgate.net/publication/276170579_On_evolutoids_of_planar_convex_curves_II) (Aguilar-Arteaga et al. 2015).*

# Support functions and the midpoint test

Let $K$ be a planar convex disk with differentiable boundary, interpreting differentiability as the existence of a unique supporting tangent at each boundary point. Write $u(\theta)=(\cos\theta,\sin\theta)$, $v(\theta)=u'(\theta)$, and $h(\theta)=\max_{x\in K}x\cdot u(\theta)$. This function is Lipschitz. At every angle of differentiability of $h$, a contact point $p$ satisfies $p\cdot v(\theta)=h'(\theta)$: the function $h(\phi)-p\cdot u(\phi)$ has its minimum zero at $\phi=\theta$.

For $\delta=2\pi/n$, take the support lines with normals $u(\theta+j\delta)$ in order. All $n$ lines are actual side lines, not merely redundant inequalities: at a contact point for one line all the other inward inequalities are strict, by uniqueness of the tangent. The intersection is bounded, since the normals positively span the plane. The endpoints of its $\theta$-side are therefore the intersections with the preceding and following support lines. Writing a point of the side as $h(\theta)u(\theta)+s v(\theta)$, the endpoint values of $s$ are $$\frac{h(\theta)\cos\delta-h(\theta-\delta)}{\sin\delta},
 \qquad
 \frac{h(\theta+\delta)-h(\theta)\cos\delta}{\sin\delta}.$$ Thus at almost every angle the signed offset from the side midpoint to the supporting contact point is $$\label{eq:offset}
 d(\theta)=h'(\theta)-
 \frac{h(\theta+\delta)-h(\theta-\delta)}{2\sin\delta}.$$ The expression does not require the Gauss map to be differentiable, and flat boundary segments are allowed.



**Theorem 1**. *Let $R+c\cdot u(\theta)$ be the constant and first harmonics of $h$. Then $$\label{eq:stability}
 \|h-R-c\cdot u\|_{L^2}
 \leq \frac{\|d\|_{L^2}}{2-2\cos(2\pi/n)} .$$ The constant is sharp, and $d=0$ forces $K$ to be a disk.*





*Proof.* On the Fourier mode $e^{im\theta}$, the map in <a href="#eq:offset" data-reference-type="eqref" data-reference="eq:offset">[eq:offset]</a> has multiplier $i\lambda_m$, where $\lambda_m=m-\sin(m\delta)/\sin\delta$. Modes $0,\pm1$ vanish. For $m\geq2$, $$\lambda_{m+1}-\lambda_m
 =1-\frac{\cos((2m+1)\pi/n)}{\cos(\pi/n)}\geq0 .$$ Indeed, every odd multiple of $\pi/n$ is at least $\pi/n$ from a multiple of $2\pi$. Since $\lambda_2=2-2\cos\delta>0$ and negative frequencies have the opposite multipliers, Parseval gives <a href="#eq:stability" data-reference-type="eqref" data-reference="eq:stability">[eq:stability]</a>. Smooth strictly convex support functions $h(\theta)=R+\varepsilon\cos 2\theta$, with $0<3|\varepsilon|<R$, give equality, because $h+h''>0$ and only frequency $2$ and its negative contribute to both norms. The midpoint hypothesis gives $d=0$, so $h=R+c\cdot u$ everywhere by continuity. Since $R>0$, this is a disk’s support function. ◻



# Unequal normal gaps

More generally, fix a cyclic list of distinct normals with each gap in $(0,\pi)$. Suppose all rotated support polygons with this list have the midpoint property. If the preceding and following gaps at a particular side are $a,b$, the two endpoint calculations give $$2h'(\theta)=
 \frac{h(\theta+b)-\cos b\,h(\theta)}{\sin b}
 +\frac{\cos a\,h(\theta)-h(\theta-a)}{\sin a}.$$ Integrating over $\theta$ forces $R[\tan(b/2)-\tan(a/2)]=0$, so $a=b$. This holds at every side. The normals must be equally spaced, and the same Fourier proof (valid from $n=3$) gives the disk. Conversely, an equally spaced list gives polygons touching a disk at their side midpoints.

# Related Work

The 2015 paper credits Bezdek–Connelly for the equilateral-triangle case (Bezdek and Connelly 1997), and Khassa and Groemer for rectangles (Khassa 1977; Groemer 1995). Groemer already used Fourier series and obtained a stability result for rectangles. Here the exact centered difference and its sharp multiplier bound apply to every $n\geq5$. This does not assert rigidity from regular circumscribed polygons alone, and is not a classification of rotors. Searches through December 2026 for the exact conjecture did not locate an earlier general proof.

# AI Usage

OpenAI Dot derived the support-line midpoint formula, the sharp Fourier bound, and the argument for arbitrary fixed normal gaps.

# AI Reviewers

A separate OpenAI Dot review verified the exact conjecture, that the support inequalities give genuine sides, the endpoint computations, the Fourier gap, and the unequal-gap argument.



9 V. A. Aguilar-Arteaga, R. Ayala-Figueroa, I. González-García, and J. Jerónimo-Castro. *On evolutoids of planar convex curves II*. Aequationes Math. 89 (2015), 1433–1447. [doi:10.1007/s00010-015-0352-4](https://doi.org/10.1007/s00010-015-0352-4). K. Bezdek and R. Connelly. *Minimal Translation Covers for Sets of Diameter 1*. Period. Math. Hungar. 34 (1997), 23–27. [doi:10.1023/A:1004268322787](https://doi.org/10.1023/A:1004268322787). D. S. Khassa. *Relation between Maximal Chords and Symmetry for Convex Sets*. J. London Math. Soc. 15 (1977), 541–546. [doi:10.1112/jlms/s2-15.3.541](https://doi.org/10.1112/jlms/s2-15.3.541). H. Groemer. *On a Characterization of Circles and Spheres*. Beitr. Algebra Geom. 36 (1995), 211–218. [Journal archive](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.36/no.2/).







Aguilar-Arteaga, V. A., R. Ayala-Figueroa, I. González-García, and J. Jerónimo-Castro. 2015. “On Evolutoids of Planar Convex Curves II.” *Aequationes Mathematicae* 89: 1433–47. <https://doi.org/10.1007/s00010-015-0352-4>.





Bezdek, Károly, and Robert Connelly. 1997. “Minimal Translation Covers for Sets of Diameter 1.” *Periodica Mathematica Hungarica* 34: 23–27. <https://doi.org/10.1023/A:1004268322787>.





Groemer, Helmut. 1995. “On a Characterization of Circles and Spheres.” *Beiträge Zur Algebra Und Geometrie* 36: 211–18. <https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.36/no.2/>.





Khassa, D. S. 1977. “Relation Between Maximal Chords and Symmetry for Convex Sets.” *Journal of the London Mathematical Society* 15: 541–46. <https://doi.org/10.1112/jlms/s2-15.3.541>.




