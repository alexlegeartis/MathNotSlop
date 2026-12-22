# Original question

Jorge Urrutia’s open-problem list attributes the finite-mirror question to him and Joseph Zaks, in an August 1991 communication (Urrutia 1996). For a point source and a finite collection of disjoint two-sided segment mirrors, it asks whether

> “there is always a section of the plane with area greater than 0 that is not illuminated?” *Urrutia and Zaks, *Mirrors and shadows*, [author’s 1996 open-problem list](https://www.matem.unam.mx/~urrutia/openprob/Mirrors/) (Urrutia 1996).*

In the published formulation, the source is off the mirrors’ supporting lines, and the conclusion is that a shadow of *infinite* area always occurs (our translation of *Conjetura 5.1*) (Urrutia 1997, sec. 5). That paper’s reference \[16\] dates the communication to 1990; we use the author’s 1991 date from the web list.



**Theorem 1**. *Use the six rotations by $j\pi/3$, $j=0,\ldots,5$, of the closed mirror segment from $(1,\sqrt3/6)$ to $(1,3\sqrt3)$. They are pairwise disjoint. With the source at the origin, every point outside a finite union of lines is reached directly or after one specular reflection.*



# The arrangement

All six supporting lines are tangents to the unit circle. For two nonparallel tangents separated by angle $\theta$, their intersection has signed tangent coordinates $\tan(\theta/2)$ and $-\tan(\theta/2)$ in their respective rotated frames. This follows by solving $x=1$ and $\cos\theta\,x+\sin\theta\,y=1$. Every mirror uses strictly positive tangent coordinates, so even their endpoints are pairwise disjoint. The source is on no support.

Rescale the second coordinate of a rotated orthonormal frame by $1/\sqrt3$, and denote the resulting coordinates by $(u,v)$. When the local mirror zero is vertical, the six mirrors are given by this table with $1/6\le w\le 3$: $$\begin{array}{c|cc|c}
0&(1,w)&3&(-1,-w)\\
1&((1-3w)/2,(1+w)/2)&4&((-1+3w)/2,-(1+w)/2)\\
2&(-(1+3w)/2,(1-w)/2)&5&((1+3w)/2,(-1+w)/2).
\end{array}$$ Although these coordinates have unequal scales, reflection in local mirror zero is exactly $(u,v)\mapsto(2-u,v)$, as in the unscaled orthonormal frame.

See the schematic of the mirror arrangement and two rays in the PDF.

# One unobstructed reflection

For a target $(u,v)$ with $u<1$, $v>0$, the reflected source in local mirror zero is $S=(2,0)$, and its line to the target passes through $h=(1,s)$, where $s=v/(2-u)$. We show that it gives a genuine reflection whenever $1/6<s<7/3$ and the target is off the mirror supports.

On the incoming leg from the origin to $h$ we have $0<u<1,\ v>0$ away from the endpoints. Only mirror 1 from the table could obstruct it. Where the incoming line meets its support $u+3v=2$, the signed coordinate along that mirror in its own frame is $$\frac{s-1}{1+3s}<\frac16,$$ so the meeting point is outside the segment. After $h$ the outgoing segment stays in $u<1,\ v>0$. The only possible blockers are mirrors 1 and 2. Mirror 1’s support passes through $S$, so it cannot meet the outgoing line a second time; the target is off that support. The outgoing line $v=s(2-u)$ meets mirror 2’s support $-u+3v=2$ at a point whose tangent coordinate in mirror 2’s frame is $$\frac{-u-v}{2}=\frac{1-5s}{1+3s}<\frac16.$$ The bound follows from $s>1/6>5/33$. Thus the outgoing leg is also clear. Since $h$ lies strictly inside mirror zero, this is an ordinary specular reflection, not an endpoint convention.

# Covering the sector

Work in the global scaled fundamental sector $0<Y<x$, and exclude the six supporting lines. Every point with $x<1$ is seen directly from the origin: none of the six mirrors meets $0<Y<x<1$, by the table. For $x>1$ put $L=5x-9Y$.

- If $L>4$, use mirror 4. Rotate the target into its frame by $120^\circ$, obtaining $u=-(x+3Y)/2$, $v=(x-Y)/2$. Then $u<1,\ v>0$, and $$s=\frac{x-Y}{4+x+3Y}.$$ The inequality $s>1/6$ is equivalent to $L>4$; also $s<1<7/3$.

- If $L\le4$, use mirror 5. Rotate by $60^\circ$, giving $u=(x-3Y)/2$, $v=(x+Y)/2$. Here $x-3Y\le(4-2x)/3<2$, so $u<1$, and $v>0$. Now $$s=\frac{x+Y}{4-x+3Y}.$$ The lower bound $s>1/6$ is equivalent to $7x+3Y>4$, and the upper bound $s<7/3$ is equivalent to $L<14$. Both hold.

The two recipes give a legal ray to every point under consideration. The six rotations of the sector cover the plane except for its boundary rays. Together with the excluded supports, these are contained in finitely many lines. Thus the dark set has area zero, disproving both formulations. The proof does not assert illumination at every point of the exceptional lines.

# Related Work

Urrutia credits Michel Pocchiola with a sixfold *infinite-ray* counterexample, using rays along adjacent edge directions of a regular hexagon (Urrutia 1997, fig. 9). The finite construction above has the same sixfold symmetry but uses bounded, disjoint mirror segments and checks both legs of each reflected ray. The separate question of Petrovici and O’Rourke (Petrovici and O’Rourke 2001) asks whether *some* ray always escapes; it is not addressed here.

# AI Usage

OpenAI Dot selected the finite mirror arrangement, explored the reflection routes numerically, and derived the complete analytic coverage and clearance proof. No computation is needed to verify the theorem.

# AI Reviewers

An independent OpenAI reviewer checked the finite-mirror question, the distinction from Pocchiola’s infinite construction, the disjoint closed segments, the reflection algebra, the obstruction checks on both legs, and the zero-area exceptional set.





Petrovici, Octavia, and Joseph O’Rourke. 2001. “Trapping Light Rays with Segment Mirrors.” <https://mathoverflow.net/q/156344>.





Urrutia, Jorge. 1996. “Open Problems on Discrete and Computational Geometry.” <https://www.matem.unam.mx/~urrutia/openprob/Mirrors/>.





———. 1997. “Tres Problemas de Iluminación y Visibilidad.” In *Actas de Los VII Encuentros de Geometría Computacional*, 3–16. Madrid. <https://www.matem.unam.mx/~urrutia/online_papers/TresProb.pdf#page=11>.




