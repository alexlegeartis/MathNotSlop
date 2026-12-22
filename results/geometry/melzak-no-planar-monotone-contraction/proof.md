# The question

In Problem 27, Melzak assumes that each distance in the target list is strictly smaller than the corresponding distance in the source list. He asks for smooth convex arcs within the same plane on which all the distances decrease. If this is impossible for the listed correspondence, he asks:

> *“is it possible after a suitable re-enumeration of the $q_i$’s?”*  
> [Melzak (1965), Problem 27, p. 570](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/div-class-title-problems-connected-with-convexity-div.pdf#page=6) (Melzak 1965)



**Theorem 1**. *There is a strict pairwise contraction of four planar points for which no relabeling of the targets admits even a continuous motion with all pairwise distances nonincreasing. The conclusion persists if a rigid motion, including a reflection, is applied to the whole target list.*



# A four-point example

Use the source points $$A=(0,0),\quad B=(4,0),\quad C=(0,3),\quad D=(1,-1/10).$$ Set $D'=(1,1/10)$ and $\lambda=9999/10000$. Form the target list by scaling $(A,B,C,D')$ by $\lambda$ and then translating it by $(10,10)$. The following entries are squared distances multiplied by $100$; the last row is given before scaling. $$\begin{array}{c|rrrrrr}
\text{edge} & AD&AC&BD&CD&AB&BC\\
\hline
\text{source} &101&900&901&1061&1600&2500\\
\text{unscaled target} &101&900&901&941&1600&2500
\end{array}$$ All six corresponding distances strictly decrease. In increasing order, every actual target squared distance except the smallest also exceeds its source predecessor. To check this, use $\lambda^2>4999/5000$ in the five comparisons; the closest is $4999\cdot901>5000\cdot900$.

Consider any pairing of the points that does not increase a distance at the endpoints. A source edge of rank $j$ can then go only to a target edge of rank at most $j$. The rank map is a permutation of the six ranks. Starting with rank one and proceeding in order shows that each rank is fixed. The labeled pairs in the displayed order therefore all stay fixed as pairs. Intersecting two such pairs with a common endpoint shows that every vertex label is fixed.

Let $d_{XY}$ be the distance between the moving points labeled $X,Y$. Within the triangle $ABD$, the side $AB$ stays strictly longest: $d_{AB}\ge4\lambda>3.9$, whereas $d_{AD},d_{BD}\le\sqrt{9.01}<3.1$. Also $$d_{AD}+d_{BD}\ge\lambda(\sqrt{1.01}+\sqrt{9.01})
  >\lambda(251/250+3)>4\ge d_{AB}.$$ Thus $ABD$ cannot be collinear at any time. Its signed area has opposite signs at the two endpoints, which rules out the motion.

This argument already rules out an orientation-preserving rigid motion of the target as well. If the target is reflected, use $ABC$ instead: $BC$ stays strictly longest, since $d_{BC}\ge5\lambda>4$, and $d_{AB}+d_{AC}\ge7\lambda>5\ge d_{BC}$. The reflection changes the sign of the signed area of $ABC$, again impossible.

# Related Work

Bezdek and Connelly (Bezdek and Connelly 2002, sec. 1) gave a four-point obstruction for a specified correspondence. Here separated edge ranks force the pairing, with strict endpoint comparisons. Belk and Connelly (Belk and Connelly 2007, Theorem 2) and Cheng, Tan and Zheng (Cheng, Tan, and Zheng 2011, Theorem 1.4) study ordered configurations in extra ambient dimensions, not relabeling within the plane. We found no exact precedent for the re-enumeration obstruction and do not claim priority.

# AI Usage

OpenAI Dot developed the four-point construction, selected its rational parameters, and proved the rank and signed-area obstructions.

# AI Reviewers

An independent OpenAI reviewer recomputed the six distances, checked that every contractive pairing is forced, and verified both triangle distance boxes and the signed-area argument for a reflected target.





Belk, Maria, and Robert Connelly. 2007. “Making Contractions Continuous: A Problem Related to the Kneser–Poulsen Conjecture.” <https://faculty.bard.edu/mbelk/Contractions.pdf>.





Bezdek, Károly, and Robert Connelly. 2002. “Pushing Disks Apart: The Kneser–Poulsen Conjecture in the Plane.” *Journal Für Die Reine Und Angewandte Mathematik* 553: 221–36. <https://doi.org/10.1515/crll.2002.101>.





Cheng, Holun, Ser Peow Tan, and Yidan Zheng. 2011. “On Continuous Expansions of Configurations of Points in Euclidean Space.” <https://arxiv.org/abs/1107.0140>.





Melzak, Z. A. 1965. “Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 8 (5): 565–73. <https://doi.org/10.4153/CMB-1965-040-x>.




