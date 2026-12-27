# Three small triangles among five points (2008)

We prove Kahle's 2008 conjecture that any five points in a triangle of area one determine at least three triangles of area at most one quarter. Both the count and the threshold are sharp. A minimum-area enclosing triangle and its midpoint-contact property reduce the assertion to elementary barycentric determinant inequalities.

<div class="theorem">

Among the ten triples of any five distinct points in a triangle $T$, at least three have area at most $|T|/4$. Neither the guaranteed number nor the area threshold can be improved.

</div>

# Midpoint contacts

The collinear case is immediate. Otherwise take a minimum-area enclosing triangle of the five points. Such a triangle exists: their convex hull contains a disk of radius $\rho>0$, so any enclosing triangle of area at most $|T|$ has perimeter at most $2|T|/\rho$; its vertices are uniformly bounded, and a convergent subsequence has a nondegenerate enclosing limit. We may normalize its area to one.

The classical midpoint-contact lemma of Klee (see ) states that the contact segment on each side contains the side midpoint. Here is a direct proof. A side without contact can move inward. Fix the two other sides and use affine coordinates where the side joins $(1,0),(0,1)$. If all contacts have first coordinate $s\le s_0<1/2$, pivot through $(s_0,1-s_0)$, replacing the intercepts with $u<1$ close to one and $v=(1-s_0)u/(u-s_0)$. For an original contact, $$s/u+(1-s)/v-1=\frac{(1-u)(s-s_0)}{(1-s_0)u}\le0.$$ Strict noncontacts remain inside. The area factor $uv=(1-s_0)u^2/(u-s_0)$ has positive derivative at $u=1$, so decreases, a contradiction. Swapping coordinates deals with contacts all beyond the midpoint. A side with only one contact therefore has its midpoint among our points.

Use barycentric rows and label corners $A,B,C$. The area of a triple in these coordinates is the absolute determinant of its three rows. Call a triple small if its area is at most $1/4$. Two distinct side midpoints form a pair whose triple with any third point is small: the determinant is a convex combination of the three corner determinants, of absolute value $1/4$. Thus at least two single-contact sides immediately give three small triples.

# Exactly two multiple-contact sides

Take $AB,AC$ as the multiple-contact sides and $D=(0,1/2,1/2)$ the sole contact on $BC$. Pick $R_i=(1-r_i,r_i,0)$, $S_i=(1-s_i,0,s_i)$ for $i=1,2$, with $r_1\le1/2\le r_2,\ s_1\le1/2\le s_2$, distinct within each pair. Write $\Delta(P,Q,R)$ for the normalized area.

If the four chosen contacts differ, then $$\Delta(R_i,S_i,D)=(r_i+s_i-2r_is_i)/2\le1/4
\quad(i=1,2).$$ Also $\Delta(R_1,R_2,S_1)=(r_2-r_1)s_1$ and $\Delta(S_1,S_2,R_1)=(s_2-s_1)r_1$ have product at most $r_1(1-r_1)s_1(1-s_1)\le1/16$. One is small, distinct from the first two.

If the pairs share a point, it is $A$. Our points are $A,R=(1-r,r,0),S=(1-s,0,s),D,P=(a,b,c)$, with $r,s\ge1/2$. The triple $RSD$ is small. We seek two small triples with $P$. The areas of $ARP,ASP,ADP$ are $$rc,\quad sb,\quad |b-c|/2.$$ If at least two are small, done. If $rc,sb>1/4$, then $b,c>1/4$, $a<1/2$, $|b-c|<1/2$, and both $ADP$ and $RDP$ are small, the latter by $\Delta(R,D,P)=|ra+(1-r)(c-b)|/2<1/4$. If $rc,|b-c|/2>1/4$, we have $c>b+1/2$ (the other sign is incompatible with $b+c\le1,c>1/4$); then $b<1/4,\ a<1/2$. Thus $ASP$ and $SDP$ are small, using $\Delta(S,D,P)=|(1-s)(c-b)-sa|/2\le1/4$. The case $sb,|b-c|/2>1/4$ follows by symmetry.

# All sides have multiple contacts

At least six side incidences among five points force a corner to be present.

#### One corner.

Suppose only $A$ is present. The other four points must be $R=(1-r,r,0)$, $S=(1-s,0,s)$, $D_j=(0,1-d_j,d_j)$, $j=1,2$, with $r,s\ge1/2,\ d_1\le1/2\le d_2$. The affine function $$\Delta(R,S,D(d))=(1-r)s(1-d)+r(1-s)d$$ is at most $1/4$ at $d=1/2$; hence one $RSD_j$ is small. The areas $rd_1,\ (1-r)(d_2-d_1)$ of $ARD_1,RD_1D_2$ have product at most $1/16$. Likewise $s(1-d_2), (1-s)(d_2-d_1)$ for $ASD_2,SD_1D_2$. This gives two more distinct small triples.

#### Two corners.

Suppose $A,B$ present, $C$ absent. Pick $R=(1-r,0,r)$, $S=(0,1-s,s)$ with $r,s\ge1/2$, and let $P=(a,b,c)$ be the remaining point. Base areas $r(1-s)$ and $s(1-r)$ of $ARS,BRS$ have product at most $1/16$. The areas of $ABP$, $ARP$, $BSP$, $ASP$, $BRP$, and $RSP$ are $$c,\ rb,\ sa,\ |(1-s)c-sb|,\ |ra-(1-r)c|,\ 
 |(1-r)(1-s)c-T_0|,$$ where $T_0=r(1-s)a+s(1-r)b$. If both base areas are small, one more suffices. Unless $c,rb,sa$ are all big, one of them suffices; otherwise $a,b,c>1/4$ and $<1/2$, yielding $T_0\le(r+s-2rs)/2\le1/4$, and $RSP$ small.

If only one base area is small, assume $r(1-s)>1/4$; then $r>s$, $s<3/4$. Two small $P$-areas suffice. If not at least two of $c,rb,sa$ are small, use the following four exhaustive cases. Throughout $(1-s)(1-1/(4s))\le1/4$ by arithmetic–geometric mean, and $T_0$ is affine in $r\in[s,1]$ with endpoint values $s(1-s)(a+b)\le1/4$ and $(1-s)a$.

- All three big: $a,b,c>1/4$, $RSP$ is small as before. Also $a>1/(4s)$ and $c>1/4$ imply $sb-(1-s)c<s-1/2<1/4$; the opposite difference is at most $1/4$. Thus $ASP$ is small.

- Only $c$ small: unless $ASP$ is small, its area exceeds $1/4$ only if $sb-(1-s)c>1/4$, hence $a<1-1/(4s)$. Both endpoint values of $T_0$ are at most $1/4$, so $RSP$ is small.

- Only $rb$ small: $sb\le1/4$ and $a>1/(4s)$ give $(1-s)c\le1/4$. Thus $ASP$ is small.

- Only $sa$ small: $(1-s)a\le(1-s)/(4s)\le1/4$. The endpoint bound gives $T_0\le1/4$, so $RSP$ is small.

In each use of $RSP$, the nonnegative term $(1-r)(1-s)c$ is at most $1/4$, as needed.

#### Three corners.

The five points are $A,B,C,P,Q$, with barycentric probability rows $p,q$. Six areas involving two corners are the components of $p,q$. Let $k(p),k(q)$ count components at most $1/4$. If their sum is at least three, done.

If the sum is two, extend segment $PQ$ to its endpoints on the boundary. If the line is a side, one corner triple has area zero. Otherwise the endpoints can be written, after permuting coordinates, as $R=(1-r,r,0),S=(1-s,0,s)$. The areas of the triples with two endpoints and the second and third corners are $s(1-r)$ and $r(1-s)$, whose product is at most $1/16$. Shortening the base to $PQ$ cannot increase area; at least one corner triple is small.

If the sum is zero, every component of $p,q$ lies in $(1/4,1/2)$, so all three absolute two-by-two minors are at most $1/4$. If the sum is one, assume $k(p)=1,k(q)=0$, sort indices $i,j,k$ by decreasing $p_\ell/q_\ell$ and set $M_{ij}=p_iq_j-p_jq_i$, similarly $M_{ik},M_{jk}$, all nonnegative. Then $$M_{ij}+M_{ik}=p_i-q_i<1/2,\qquad
 M_{ik}+M_{jk}=q_k-p_k<1/2,$$ $$q_kM_{ij}+q_iM_{jk}=q_jM_{ik}.$$ The two sums rule out two big minors sharing an extreme index. If $M_{ij},M_{jk}>1/4$, the identity gives $M_{ik}>(1-q_j)/(4q_j)>1/4$, also impossible. So two corner triples are small. This exhausts the cases.

# Sharpness and scope

Three corners and two interior points near the centroid give exactly three small triples, those with both interior points and one corner. Two corners and all three side midpoints have exactly one zero-area triple and every nonzero area at least $1/4$; hence any smaller threshold fails. This resolves Conjecture 3.1 . By double counting five-subsets, every $n\ge5$ points determine at least $3\binom n3/10$ small triples. The separate asymptotic Conjecture 3.3 is not claimed. The midpoint-contact lemma is classical ; the contribution is the complete five-point determinant argument.

## AI Usage

OpenAI Dot developed the minimum enclosing triangle reduction and exhaustive barycentric inequalities, including the sharpness examples.

## AI Reviewers

Independent OpenAI Dot review verified the exact conjecture, the midpoint-contact argument, each incidence case and determinant bound, and distinguished the earlier single-small-triangle problem.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
