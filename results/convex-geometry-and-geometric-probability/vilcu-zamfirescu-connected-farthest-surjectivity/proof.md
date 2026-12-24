# The questions

For a compact Alexandrov surface $S$, write $F_x$ for the global maxima of intrinsic distance from $x$, $M_x$ for its local maxima and $Q_x$ for its critical points. A correspondence $G$ is called connected when every value $G_x$ is connected, and surjective when $\bigcup_{x\in S}G_x=S$ (Vîlcu and Zamfirescu 2007, 84). In §9, p. 98 of (Vîlcu and Zamfirescu 2007), the authors ask:

> Question 5. Does connectedness of $F$ imply connectedness of $M$?
>
> Question 6. Does surjectivity of $M$ imply surjectivity of $F$?

These questions are posed for convex surfaces. We work more generally in their class $\mathcal A_0$ of compact boundaryless two-dimensional Alexandrov spaces homeomorphic to $S^2$.

**Lemma 1**. *Let $(X,d)$ be a metric space homeomorphic to $S^2$. If its farthest-point sets $F_x$ are acyclic, meaning nonempty and with vanishing reduced Čech homology over $\mathbb Q$, then $F$ is surjective.*

*Proof.* The farthest-point radius $r(x)=\max_{y\in X}d(x,y)$ is $1$-Lipschitz by the triangle inequality. Hence the graph of $F$, given by $d(x,y)=r(x)$, is closed and compact, and its image in $X$ is compact. Each value is nonempty and $x\notin F_x$, since $r(x)>0$.

If the image were not all of $X$, its open complement would contain a small open topological disk $U$, chosen as a round disk under a homeomorphism $X\cong S^2$. The complement $D=X\setminus U$ is a closed topological disk. The restriction $x\mapsto F_x$ to $D$ is a self-correspondence of $D$, with compact graph and nonempty compact acyclic values; in particular it is upper semicontinuous. Since $D$ is a compact metric absolute retract, the Eilenberg–Montgomery fixed-point theorem (Eilenberg and Montgomery 1946; Precup 2000) gives some $x\in D$ with $x\in F_x$. This is impossible. ◻

**Theorem 1**. *On every $S\in\mathcal A_0$, the following six properties are equivalent: $$\begin{gathered}
 F\text{ surjective},\qquad M\text{ surjective},\qquad S\text{ loopy},\\
 Q\text{ connected},\qquad M\text{ connected},\qquad F\text{ connected}.
\end{gathered}$$ In particular, both Questions 5 and 6 have affirmative answers.*

*Proof.* Theorem 1 of (Vîlcu and Zamfirescu 2007) states that every connected component of $F_x$, for $S\in\mathcal A_0$, is a point or an arc. Thus if $F$ is connected, every $F_x$ is a point or a compact arc, hence contractible and acyclic. The lemma gives surjectivity of $F$.

Theorem 6 of (Vîlcu and Zamfirescu 2007) provides the chain $$\begin{aligned}
 F\text{ surjective}&\Longrightarrow M\text{ surjective}
 \Longrightarrow S\text{ loopy}\\
 &\Longleftrightarrow Q\text{ connected}
 \Longleftrightarrow M\text{ connected}
 \Longrightarrow F\text{ connected},
\end{aligned}$$ where loopy is used in their sense. Our new final-to-first implication closes this chain, proving all six equivalences. ◻

# Scope and relation to prior work

The earlier Lemma 2 of (Vîlcu and Zamfirescu 2006) gives the forward implication from continuity to surjectivity and connectedness of farthest sets. Theorem 7 of (Vîlcu and Zamfirescu 2007) obtains equivalences in the class where all farthest sets are totally disconnected (including polyhedral and typical convex surfaces). The arguments above remove that additional hypothesis for the six specified properties. They do not make single-valuedness or continuity equivalent to them: the Tannery example in (Vîlcu and Zamfirescu 2007) has a surjective but properly multivalued farthest-point map.

The local curvature tests of (Itoh and Vîlcu 2009) concern different aspects of the farthest-point problem. The later theorem of (Bárány et al. 2013) gives surjectivity of $Q$ on Alexandrov surfaces, addressing a separate question. Targeted searches found no explicit earlier answer to Questions 5 and 6. Our proof is a reduction via classical fixed-point theory, not a new fixed-point theorem or a new geometric description of the farthest-point fibers.

# AI Usage

OpenAI Dot identified the exact original questions and their known implication chain, derived the complement-disk fixed-point reduction, checked related literature, and drafted this note.

# AI Reviewers

An independent OpenAI reviewer verified the primary questions and definitions, the geometric component theorem and implication chain, and all compactness, acyclicity and fixed-point hypotheses. No formal verification is claimed.

## References

Bárány, Imre, Jin-ichi Itoh, Costin Vîlcu, and Tudor Zamfirescu. 2013. “Every Point Is Critical.” *Advances in Mathematics* 235: 390–97. <https://doi.org/10.1016/j.aim.2012.12.002>.

Eilenberg, Samuel, and Deane Montgomery. 1946. “Fixed Point Theorems for Multi-Valued Transformations.” *American Journal of Mathematics* 68: 214–22. <https://doi.org/10.2307/2371832>.

Itoh, Jin-ichi, and Costin Vîlcu. 2009. “Criteria for Farthest Points on Convex Surfaces.” *Mathematische Nachrichten*. <https://doi.org/10.1002/mana.200610811>.

Precup, Radu. 2000. “A mönch Type Generalization of the Eilenberg–Montgomery Fixed Point Theorem.” *Seminar Fixed Point Theory Cluj-Napoca* 1: 69–72. <https://www.math.ubbcluj.ro/~nodeacj/download.php?f=000PRECUP.pdf>.

Vîlcu, Costin, and Tudor Zamfirescu. 2006. “Symmetry and the Farthest Point Mapping on Convex Surfaces.” *Advances in Geometry* 6: 345–53.

———. 2007. “Multiple Farthest Points on Alexandrov Surfaces.” *Advances in Geometry* 7: 83–100. <https://doi.org/10.1515/ADVGEOM.2007.006>.

