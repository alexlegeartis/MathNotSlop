# Every convex FFS3 realization is Minkowski indecomposable

Question: VADU 2018 open problem session, §3 and Fig.1 [primary](https://arxiv.org/pdf/1806.01163v1#page=3); conjecture suggested by David Yost. The theorem below covers the entire named combinatorial type.

## Graph and exact faces

Direct visual inspection Fig.1 v1 p3. Label outer square vertices A,B,C,D cyclically from upper-left clockwise, inner near-corners a,b,c,d likewise, middle vertex O (the crossing is a drawn vertex, not crossing edges). Edge set:
AB,BC,CD,DA;
Aa,Bb,Cc,Dd;
Ab,Cd;
ad,bc;
aO,bO,cO,dO.
Thus 9 vertices, 16 edges. The planar drawing has four triangular faces ABb, CDd, adO, bcO and five quadrilaterals AaOb, CcOd, ADda, BCcb, ABCD (outer). Number 9=2−9+16. This is the unique spherical face structure of the given polyhedral graph by Whitney uniqueness (graph is 3-connected since it is a 3-polytope graph; equivalently the embedding is as drawn). All quadrilateral faces are strictly convex polygonal quadrilaterals in any geometric realization, where strictly convex here means each polygon vertex is a true extreme point, so no three consecutive collinear vertices. No assumed metric symmetry or proportionality of edge lengths.

## Theorem

Every convex 3-polytope with this graph is Minkowski indecomposable.

Suppose P=Q+R with compact convex Q,R. For a vertex v of P choose q_v∈Q, r_v∈R with v=q_v+r_v. These summand points are unique: a direction exposing just v has exposed faces F_Q(u),F_R(u) whose sum is singleton {v}, so both must be singleton and any decomposition of v must use exactly those maximizers. For an edge uv, choose a direction exposing exactly that edge. Its summand exposed faces add to the edge segment, so each lies in a translate of the edge line, and q_u,q_v are the corresponding endpoints (possibly equal), since u,v extremize the coordinate along the edge in the sum. Consequently
 q_v−q_u = λ_uv(v−u), 0≤λ_uv≤1.
The same scalar applies to either orientation. Around every facial cycle the weighted edge vectors sum to zero by telescoping the q_v. On a triangular face, the original edge vectors e1,e2,e3 sum to zero, e1,e2 independent, so all three λ equal. On a quadrilateral face we use the following strict order lemma.

**Quadrilateral lemma.** For cyclic vertices v1,v2,v3,v4 of a convex quadrilateral with all four vertices extreme, write e_i=v_{i+1}−v_i (v5=v1). If ∑ λ_i e_i=0, then either all λ_i equal, or both λ1,λ3 are strictly greater than both λ2,λ4, or both are strictly smaller. Proof: diagonals intersect in their relative interiors and are linearly independent, so an invertible affine map within face plane takes vertices cyclically to (1,0),(0,1),(−s,0),(0,−t), s,t>0. The two scalar closure equations are
 λ1−λ2=t(λ3−λ4),
 λ1−λ4=s(λ3−λ2).
Putting a=λ1−λ2 gives
 λ3−λ4=a/t,
 λ3−λ2=(t+1)a/[t(s+1)],
 λ1−λ4=s(t+1)a/[t(s+1)].
Thus the four differences between the odd and even classes all have sign a; if a=0 every λ equal. This holds for real λ regardless of nonnegativity.

Use triangle equalities to label edge factors as:
 x: AB,Bb,Ab;
 y: CD,Dd,Cd;
 p: ad,dO,Oa;
 q: bc,cO,Ob.
Remaining Aa=i, Cc=j, DA=n, BC=m. The five quadrilateral cyclic label lists are
 U=(i,p,q,x) [AaOb],
 V=(j,q,p,y) [CcOd],
 L=(n,y,p,i) [ADda],
 R=(m,j,q,x) [BCcb],
 W=(x,m,y,n) [ABCD].
Each list satisfies the lemma.

If U constant, p=q forces V constant because its adjacent factors q,p equal. Then i=p forces L constant, and q=x forces R constant. Hence x,y,p,q,i,j,m,n all equal.

If U nonconstant, if necessary reverse all inequalities by replacing λ by 1−λ (the other summand), to assume i,q > p,x (each odd member > each even member). In V, p<q forces both j,p below both q,y. In L, p<i forces both n,p below both y,i, giving n<y. In R, q>x forces both m,q above both j,x, giving m>x. In outer W, x<m forces x,y below m,n, giving y<n. Contradiction.

Thus all λ are a single c∈[0,1]. The graph is connected, so q_v=cv+a fixed vector a for every v, and r_v=(1−c)v−a. To show Q itself consists of convex hull of q_v, note every linear functional w is maximized on P at some vertex v, whose decomposition v=q_v+r_v realizes maxima in each summand since h_P=h_Q+h_R. Hence h_Q(w)=max_v⟨q_v,w⟩ for every w, and similarly R. Therefore Q=cP+a and R=(1−c)P−a, only trivial decomposition. ∎


**Scope.** The 2018 paper describes FFS3 as the remaining problem for ≤16 edges at that time; we do not assert the completeness of that enumeration or a general decision algorithm. Classical edge-map method of Przesławski and Yost credited. [Keito Takeyama's earlier report](https://doi.org/10.5281/zenodo.25076008), released 10 December 2026 and archived 11 December, resolves the same full conjecture via alternating normal relations and a sign-nonsingular minor of facet-support equations. The proof here is an independently developed alternative, not the first resolution.

**AI Usage.** OpenAI Dot derived the quadrilateral order property and contradiction. **AI Reviewers.** Separate OpenAI Dot checked primary graph, proof and scope. No human or formal checking claimed.
