# The question

Zaimi’s reflection rule assigns a side an index $c\ge0$. The absolute outgoing angle from its normal, for an absolute incidence angle $\alpha$, is $$\alpha'=\begin{cases}
 c\alpha+(1-c)\pi/2,&c\le1,\\
 \alpha/c,&c\ge1.
 \end{cases}$$ The tangential sign carries through reflection as usual. We use the standard polygonal billiard convention that a ray stops at a vertex. A source emits in every direction. In a comment on Zaimi’s 2011 question, O’Rourke asked whether some polygon and choice of indices can make the dark set have positive area (O’Rourke 2011).



**Theorem 1**. *Given $N\ge2$ and $\varepsilon>0$, there is a simple orthogonal polygon with side indices $|c-1|<\varepsilon$ whose interior can be illuminated by $N$ point sources, but for which every placement of fewer sources leaves two open rectangles dark. The polygon may depend on $\varepsilon$.*



# Gates and rooms

Take $0<\delta\le 1/2$ with $\delta<\varepsilon$, and put $S=\cot(\pi\delta/2)$, $H=2+S(1+\delta)/\delta$. Use $N$ rooms $$R_j=[5j,5j+1]\times[-H,H],\qquad j=0,\ldots,N-1,$$ joining consecutive rooms by the corridors $[5j+1,5j+5]\times[-1,1]$. Their union is a simple polygon: the upper and lower staircase chains lie on opposite sides of the horizontal axis and join at the two end walls. Give all horizontal sides index $1-\delta$ and all vertical sides index $1+\delta$. For instance, when $\delta=1/2$, the rooms have height $10$ and the indices are $1/2$ and $3/2$.

The open intervals $J_j=(5j-2,5j+3)$ are pairwise disjoint. We show that a room $R_j$ has dark caps for every source whose horizontal coordinate is outside $J_j$. During any visit to $R_j$ such a ray must enter through a door with $|y|\le1$. If the entering segment last reflected in the adjacent corridor, its absolute outgoing angle from the vertical normal was at least $\pi\delta/2$. Its absolute slope is then at most $S$. Otherwise it has traveled straight in the corridor over at least two horizontal units, either from its source or from the neighboring room. Its vertical change in the corridor is at most two, and its slope is at most $1\le S$. This applies on re-entry as well.

Until the ray departs or has a first horizontal-wall collision in the room, all room reflections are vertical. Every segment has horizontal length at most one. Put $\lambda=(1+\delta)^{-1}$. A vertical reflection multiplies the absolute angle from the horizontal axis by $\lambda$. Convexity of $\tan$ on $[0,\pi/2)$ gives $\tan(\lambda\theta)\le\lambda\tan\theta$, so the slopes from entry onward are bounded by $S,S\lambda,S\lambda^2,\ldots$. The total vertical displacement from the entry height, including at a candidate first horizontal-wall collision, is therefore at most $$\frac{S}{1-\lambda}=\frac{S(1+\delta)}{\delta}=H-2.$$ In particular the ray stays in $|y|\le H-1$, which rules out that first horizontal-wall collision and leaves both caps $(5j,5j+1)\times(H-1,H)$ and $(5j,5j+1)\times(-H,-H+1)$ dark.

Fewer than $N$ sources leave some $J_j$ without any source coordinate, so both its caps remain dark for the union of all trajectories. Conversely, one source at each room center illuminates every room directly. A point in a corridor is directly visible from an adjacent room center: the joining segment stays between $y=-1$ and $y=1$. Thus the minimum is exactly $N$.

# Scope and related work

Contraction of the ray angle on successive reflections between parallel sides is standard in contracting polygonal billiards (Del Magno et al. 2014, sec. 8). Here the other branch of Zaimi’s rule collimates rays at the corridor, letting the contraction give a uniform dark region for every remote source. This answers O’Rourke’s separate question. It does not resolve Zaimi’s main question about whether, for every fixed polygon, one may choose indices arbitrarily close to specular so that a source illuminates the interior (Left to Solve 2026). The proof does not produce a dark cap in the specular law or keep the polygon fixed as $\delta\to0$.

# AI Usage

OpenAI Dot located the separate question, designed the corridor and room construction, derived the angle and displacement estimates and the exact source count, and drafted this note.

# AI Reviewers

An independent OpenAI reviewer checked the reflection law, the two entrance cases, the room-drift bound, the source-zone argument and the matching direct-visibility upper bound.





Del Magno, Gianluigi, João Lopes Dias, Pedro Duarte, José Pedro Gaivão, and Diogo Pinheiro. 2014. “SRB Measures for Polygonal Billiards with Contracting Reflection Laws.” *Communications in Mathematical Physics* 329 (2): 687–723. <https://doi.org/10.1007/s00220-014-1960-x>.





Left to Solve. 2026. “Polygon Illumination with Perturbed Reflections, `mo-74817`.” Formalizes Zaimi’s main MathOverflow question, not O’Rourke’s comment. <https://lefttosolve.com/p/mo-74817>.





O’Rourke, Joseph. 2011. “Comment on Gjergji Zaimi, Polygon illumination with perturbed reflections.” MathOverflow, question 74817, comment dated 8 September 2011, 18:49. <https://mathoverflow.net/questions/74817/polygon-illumination-with-perturbed-reflections>.




