# A triangle refutes Grünbaum’s three-line asymmetry bound (1964)

[Original source](https://faculty.washington.edu/moishe/branko/BG45.Measure%20of%20asymmetry.pdf#page=6) · [PDF](note.pdf).

## Question

Grünbaum (Grünbaum 1964), p. 100, Remark 4(a), defines $g(K)$ as the supremum of $$g(K;L_1,L_2,L_3)=\max_{1\le i\le3}\frac{T}{E_i}$$ over triples of nonconcurrent lines with a central triangle $T$ in $K$, and six outer regions $E_i,V_i$ paired as in his Figure 1, subject to $E_i\le V_i$ for all $i$. Region symbols stand for their areas. The displayed conjectured bound in the original scan is $g(K)\le1/8$ (not $1/3$, as the OCR suggests). His theorem $f(K)\le 1/24$ for the different ratio $f=\sup T/(E_1+E_2+E_3)$ is not at issue.

> Does the inequality $g(K)\le1/8$ hold for every plane convex body?

## Counterexample

Let the lines be $x=0$, $y=0$, $x+y=1$, with the central triangle $T=\{x,y\ge0,\ x+y\le1\}$ of area $1/2$. Write $\lambda=(1-x-y,x,y)$ for barycentric coordinates. Region $E_i$ has $\lambda_i\le0$ and the other coordinates nonnegative; its opposite region $V_i$ has $\lambda_i\ge0$ and the other two nonpositive, all within $K$. This is precisely the original pairing (up to relabeling).

Take $$K=\{(x,y): x+y\le8/3,\quad 3x+5y\ge-12,\quad 5x+3y\ge-12\}.$$ It is the triangle with vertices $(-3/2,-3/2),(38/3,-10),(-10,38/3)$ and contains the central triangle in its interior. By the symmetry $x\leftrightarrow y$ it suffices to calculate $E_1,V_1,E_2,V_2$.

The region $E_1$ is simply $x,y\ge0$, $1\le x+y\le8/3$, so $$E_1=\tfrac12\big[(8/3)^2-1\big]=55/18 .$$ For $V_1$, reflect the two coordinates: $X=-x,\ Y=-y$. Its vertices become $$(0,0),\quad (12/5,0),\quad (3/2,3/2),\quad (0,12/5),$$ so $V_1=18/5$.

For $E_2$ put $X=-x$; the upper bound is $y\le1+X$ and the lower bound is $$y\ge\max\{0,(3X-12)/5,(5X-12)/3\}.$$ The lower bound equals zero up to $X=12/5$ and thereafter is $(5X-12)/3$, meeting the upper bound at $X=15/2$. Thus $$E_2=\int_0^{12/5}(1+X)\,dX+
 \int_{12/5}^{15/2}(5-2X/3)\,dX
 =279/20.$$ For $V_2$ set $z=x+y,\ Y=-y$. The Jacobian is one in absolute value and the domain is $1\le z\le8/3,\ 0\le Y\le6+3z/2$. Therefore $$V_2=\int_1^{8/3}(6+3z/2)\,dz=175/12.$$ The inequalities are strict: $$V_1-E_1=\frac{49}{90}>0,\qquad
 V_2-E_2=V_3-E_3=\frac{19}{30}>0.$$ Consequently the partition is admissible and $$\boxed{g(K)\ge\frac{T}{E_1}=\frac9{55}>\frac18.}$$ This refutes Remark 4(a). The strict partition also persists under small Hausdorff perturbations of $K$. No claim is made about the exact universal supremum or the separate central-symmetry question in Remark 4(b).

## Related work and priority

The introduction of Lillington’s 1974 paper (J. N. Lillington 1974) cites Grünbaum’s nonconcurrent partitions; its full text was not accessible. His accessible thesis (John Newman Lillington 1974), Chapter 6, p. 192, explicitly distinguishes this background from his own study of *concurrent* lines. Its later nonconcurrent construction on pp. 234–236 is used to prove an assertion for concurrent lines, not the $g$ bound. This distinction is also corroborated by Gardner–Kwapień–Laurie (Gardner, Kwapień, and Laurie 1982). The complete live Left to Solve export (87,997 rows) and targeted current searches found no exact match for the nonconcurrent $g$ question. The independent counterexample above is explicit; absolute historical priority is not claimed.

## AI Usage

OpenAI Dot’s independent geometry research lane selected the original problem, derived the counterexample, screened the sources, and prepared this exposition.

## AI Reviewers

An independent coordinating OpenAI Dot review verified the exact original question, region pairing, and complete rational-area calculation on 25 December 2026. No formal verification or human peer review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-gkl" class="csl-entry">

Gardner, R. J., S. Kwapień, and D. P. Laurie. 1982. “Some Inequalities Related to Planar Convex Sets.” *Canadian Mathematical Bulletin* 25: 302–10. <https://doi.org/10.4153/CMB-1982-042-7>.

</div>

<div id="ref-grunbaum" class="csl-entry">

Grünbaum, Branko. 1964. “A Measure of Asymmetry for Plane Convex Sets.” *Journal of the London Mathematical Society* 39: 95–102. <https://doi.org/10.1112/jlms/s1-39.1.95>.

</div>

<div id="ref-lillington" class="csl-entry">

Lillington, J. N. 1974. “Problems Related to a Conjecture by Grünbaum.” *Mathematika* 21: 45–54. <https://doi.org/10.1112/S0025579300005775>.

</div>

<div id="ref-thesis" class="csl-entry">

Lillington, John Newman. 1974. “Metrical Properties of Convex Sets.” PhD thesis, Royal Holloway College, University of London. <https://repository.royalholloway.ac.uk/items/db57ec90-9d0b-451b-b25a-836b4debe187/1/10097388.pdf>.

</div>

</div>
