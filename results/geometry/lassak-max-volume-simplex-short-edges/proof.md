# Sharp shortest-edge bounds for maximum-volume simplices (Lassak 2006/2010)

Status: full three original questions, one geometric determinant proof group, frozen 26 December 2026; root-independent math review passed; priority checks recorded below. Do not mix with the already published different 2010 perimeter question.

## 1. Historical scope

Marek Lassak, *Packing an n-dimensional convex body by n+1 homothetical copies*, Rev. Roumaine Math. Pures Appl. 51(1) (2006), 43–47, zbMATH 1119.52304, [author manuscript p.3, closing paragraph after Proposition](https://www.researchgate.net/publication/265877747_Packing_an_n-dimensional_convex_body_by_n1_homothetical_copies). This exact conjecture says the established lower bound 1 on every relative edge length of any maximum-volume simplex in arbitrary convex bodies cannot be improved in every dimension n≥4 (the writer states sharpness for n=3). The author manuscript's preceding 3D coordinate example OCR appears internally inconsistent; we do not rely on it. Published page locator and visual confirmation pending.

Marek Lassak, *Simplices of maximum volume contained in the unit ball of a normed space*, Publ. Math. Debrecen 77(1–2) (2010), 79–86, DOI 10.5486/PMD.2010.4581, [primary printed p.85, PDF page 7](https://publi.math.unideb.hu/paper/1476/download/10_5486_PMD_2010_4581.pdf#page=7). After Theorem 2's sharp planar symmetric lower bound √2 on every edge of a largest-area triangle, with affine-regular octagon attaining equality, it explicitly asks whether other centrally symmetric convex bodies attain it. Afterward, it reposes improving the lower bound 1 for maximum-volume simplex edge lengths in symmetric bodies for n≥3. We answer both: uniqueness of affine-regular octagons, exact improved √(4/3)=2/√3 in dimension 3, and no improvement in any dimension n≥4. This exactly settles the dimensional scope, not merely a universal counterexample to improvement. These are separate original questions, compatible with the 2006 unrestricted-body conjecture. The different 2010 perimeter conjecture is already an internal published note and not claimed.

## 2. Barycentric coordinates and determinants

By an invertible affine map we identify a fixed maximum-volume n-simplex S with the convex hull of standard basis vectors e_1,...,e_N in the affine hyperplane H={x∈R^N:Σx_i=1}, N=n+1. Relative lengths (ratio of segment length to half the length of a longest parallel chord) are affine invariant. The ratio of volumes of the simplex with columns v_1,...,v_N∈H to S is |det[v_1,...,v_N]|. This follows by an affine-coordinate change or by expanding the determinant with columns of differences and the sum functional. In particular S is maximum-volume in C iff the absolute determinant never exceeds 1 on choices of N columns from C. For a finite polytope, multilinearity gives it suffices to check vertex columns (expand each convex combination separately); repeated columns give zero. Each one-vertex replacement by x∈C in S has determinant magnitude |x_i|, so |x_i|≤1 for every i and every x∈C (Lassak's known Proposition). Hence parallel to e_i−e_j, any chord displacement t(e_i−e_j) has |t|≤2, and the relative edge length of S is ≥1. This credits the known lower bound, not a new result.

Suppose now C is centrally symmetric about c∈H. It contains each e_i and 2c−e_i. The coordinate bound |x_i|≤1 then implies 0≤c_i≤1/2 for all i: the reflected e_i bounds c_i below, reflected e_j for j≠i bounds above. For an edge e_1−e_2 write d=e_1−e_2. The maximal chord in direction d can be centered at c: if x,y∈C and x−y=2h d, then (x+2c−y)/2=c+h d and its reflection c−h d belong to C. Thus relative length of the edge is 1/h where h>0 is maximal with c±h d∈C. By the coordinate bound h≤1−max(c_1,c_2). Necessarily all N-column determinants from the vertex list
V(c,h)={e_i,2c−e_i (1≤i≤N), c±h(e_1−e_2)}                                 (1)
have absolute value≤1. Conversely if all such determinants are≤1, then C=conv V(c,h) is a centrally symmetric convex body containing S as a maximum-volume simplex, and edge relative length is at most 1/h.

For fixed h each determinant from this indexed list is affine in the variables c: every column is a constant vector plus a scalar multiple of the same c, and terms using c twice vanish. Hence the set of feasible centers c, defined by all absolute determinant inequalities, is convex. It is invariant under swapping indices 1 and 2 (interchanges the two last columns) and permuting the other indices. Averaging over these permutations preserves feasibility and yields c=(a,a,b,...,b), b=(1−2a)/(N−2). This averaging only changes a feasible necessary set for upper bounds on h; it is not asserted that the original body's center is equal to the averaged center except where forced by equality.

## 3. Sharp dimension 3, lower bound and example

Here N=4, c=(a,a,b,b) with b=(1−2a)/2, 0≤a≤1/2. The one-coordinate bound gives a+h≤1. The determinant of the columns [e_1,e_3,2c−e_2,c−h d] has absolute value b(2h+1)=(1−2a)(2h+1)/2 (direct two-by-two minor on rows 2,4). Therefore (1−2a)(2h+1)≤2. Combining a≤1−h yields
(2h−1)(2h+1)=4h²−1≤2,
so h≤√3/2. This applies to every edge by relabeling, and hence the relative edge length is ≥2/√3 for every maximum-volume simplex in any symmetric 3-body.

For sharpness take h=√3/2, a=1−h, b=(1−2a)/2, and C=conv V(c,h). We certify all 210 determinants of four distinct entries in the fixed 10-column list (1) by the following exact polynomial types, up to sign. Index columns 0..3=e_1..e_4, 4..7=2c−e_1..2c−e_4, 8=c+h d, 9=c−h d. The full set of possible values up to sign is contained in the following 16 expressions:
0;
1;
2a;
2a−1;
4a−1;
a+h;
a−h;
a(2h+1);
a(2h−1);
h(2a−1);
(2a−1)/2;
(2a−1)(2h+1)/2;
(2a−1)(2h−1)/2;
4ah;
−4ah+a+h;
4ah+a−h.
This is a finite determinant expansion over four chosen indices; a self-contained exact reproducible enumeration is included below, rather than a numerical test. At a=1−h and h=√3/2 all have absolute value at most 1. For example a+h=1, (1−2a)(2h+1)/2=1; 0<a<1/4 and 0<h<1 imply |2a−1|,|4a−1|,a(2h±1), |h(2a−1)|≤1. Also 4ah=4h−3=2√3−3∈(0,1), −4ah+a+h=1−4ah∈(0,1), and 4ah+a−h=2h−2∈(−1,0) after substituting h²=3/4. The remaining factors follow from the larger (2h+1) factor and |2a−1|≤1. Therefore S is maximum-volume, C contains c±h d, and its edge has relative length exactly 2/√3 (matching the bound or the coordinate inequality a+h=1).

Exact independent symbolic enumeration certificate, Python/SymPy, optional verification of the short table. It needs no optimization or floating-point arithmetic:

    import sympy as s
    from itertools import combinations
    a,h=s.symbols("a h", real=True)
    b=s.Rational(1,2)-a
    c=s.Matrix([a,a,b,b])
    E=[s.eye(4)[:,i] for i in range(4)]
    d=E[0]-E[1]
    V=E+[2*c-e for e in E]+[c+h*d,c-h*d]
    T=[0,1,2*a,2*a-1,4*a-1,a+h,a-h,a*(2*h+1),
       a*(2*h-1),h*(2*a-1),(2*a-1)/2,
       (2*a-1)*(2*h+1)/2,(2*a-1)*(2*h-1)/2,
       4*a*h,-4*a*h+a+h,4*a*h+a-h]
    table={s.expand(t) for t in T}|{s.expand(-t) for t in T}
    count=0
    for I in combinations(range(10),4):
        # determinant by Leibniz expansion, or exact symbolic det:
        p=s.expand(s.Matrix.hstack(*[V[i] for i in I]).det())
        assert p in table, (I,p)
        count+=1
    assert count==210

The table can be generated by the elementary determinant rule: pick one entry from each row and each selected column, multiply, and assign the sign of the permutation; expand the affine entries in a,h. No untested polytope containment is required. Runtime symbolic diagnostic already generated these 16 types exactly.

## 4. All symmetric dimensions n≥4: exact lower bound stays 1

Put m=N−2=n−1≥3, u=(1/m,...,1/m)∈R^m, c=(0,0,u) in the barycentric hyperplane, d=e_1−e_2. Use C=conv V(c,1). Its vertices belong to two classes. The six 'top' vectors have first two coordinates ±(1,0), ±(0,1), ±(1,−1). Their bottom m coordinates are scalar multiples of u, and the scalar is 1 minus the sum of their first two coordinates, because columns sum to 1. The remaining 'bottom' vectors have top two coordinates 0 and bottom vectors E_j or 2u−E_j, where E_j is the j-th standard vector of R^m. This entire list is symmetric about c.

Consider any determinant of N distinct selected vectors. Let p count top vectors.

- If p<2, the first two rows have rank <2. If p≥4, the selected top vectors are linearly dependent because they lie in span of the first two coordinate vectors and (0,0,u). In either case determinant zero.
- If p=2, expansion in the first two rows factors the determinant into a top two-by-two minor and the bottom determinant of m bottom vectors. Any two top projections from the displayed six-vector hexagon have determinant of magnitude at most 1 (check the three directions (1,0),(0,1),(1,−1)). For the m bottom columns: if two indices each occur twice (both E_j and 2u−E_j), their two pairs sum to 2u and give dependence. If exactly one index occurs twice and one is missing, replace one column of the double pair by its sum 2u; by subtracting multiples of this new column from all other reflected columns we reduce to 2u and distinct remaining signed standard vectors. The determinant magnitude is 2u_missing=2/m≤1. If all indices occur once, let k be the number of reflected columns; multiply each reflected column by −1, factor the resulting determinant sign, and the matrix becomes I−2u v^T with v the indicator of the k reflected indices. The rank-one determinant formula gives |1−2k/m|≤1.
- If p=3, wedge or block expand the three top columns in the three-dimensional span just described. Their coefficient determinant is the determinant of their first two coordinates augmented by a row of 1's: add the two first rows to the row of bottom scalars. Each two-by-two determinant of top projection pairs has absolute value at most 1, so this three-by-three determinant has magnitude at most 3. The other factor is the m-by-m determinant with the column u and the m−1 selected bottom vectors. Subtract their multiples of u, leaving signed standard vectors. If two indices repeat the determinant is zero, else the remaining single missing index gives magnitude 1/m. Thus the product is at most 3/m≤1.

All determinants are at most 1, while S attains 1. The body is a full-dimensional symmetric convex polytope. The two vertices c±d give a chord twice as long as edge e_1−e_2. The known general lower bound 1 therefore is attained exactly for a maximum-volume simplex in every dimension n≥4, even among centrally symmetric polytopes. This resolves the 2006 unrestricted conjecture with a stronger symmetric example, and the symmetric part of the 2010 problem in every remaining dimension.

For completeness, the known n=3 unrestricted sharpness does not depend on the manuscript's coordinate example. For every n≥3 use the simpler generally nonsymmetric polytope conv{e_i,x,y}, where x=e_1−e_2+(e_3+e_4)/2 and y=−e_1+e_2+(e_3+e_4)/2. Determinants with a single added column equal its chosen coordinate in magnitude, ≤1. Determinants with both added columns are two-by-two minors of x,y, each either 0 or ±1. The all-standard determinant is 1. Hence S is maximum-volume, x−y doubles the edge, and its relative length is 1. This independent example is only companion confirmation of known n=3 unrestricted bound, no separate count.

## 5. Symmetric planar equality question: rigidity of the octagon

Here N=3. The known sharp lower bound √2 is equivalent to h≤1/√2, and only its equality characterization is newly sought in the 2010 source. The averaging step gives c=(a,a,1−2a). As before a+h≤1. The determinant of [e_1,2c−e_2,c−h d] has magnitude (1−2a)(2h+1), giving (1−2a)(2h+1)≤1. It follows
4h²−1=(2h−1)(2h+1)≤1,
so h≤1/√2. If some maximum-area triangle in the original body attains relative edge √2, then h=1/√2 and equality forces the averaged a=1−h. Each actual original c_1,c_2≤1−h by the coordinate constraints. Their average is exactly 1−h, so both are equal to this value. Hence the original center already is c=(a,a,1−2a), with a=1−1/√2.

The original C contains the symmetric polytope C_0=conv V(c,h). Center at c and use affine coordinates with e_3−c=(0,1), e_1−c=(1,−κ), e_2−c=(−1,−κ). Such coordinates exist because the barycentric relation makes the sum of the last two horizontal-symmetric about the vertical line through e_3−c; specifically κ=(1−2a)/(2a)=1/√2. The extra vector h d has coordinates (2h,0)=(√2,0). Thus after scaling the vertical coordinate by √2, the eight points are
(0,±√2), (±√2,0), (±1,±1).
Their hull is the regular octagon, and the original triangle S has vertex arc gaps 2,3,3 in cyclic octagon order. Hence C contains an affine-regular octagon, with S a largest-area triangle among triangles of C.

To show C has no additional points, label octagon vertices v_i (indices mod 8). For any adjacent pair v_i,v_{i+1}, the triangles
{v_i,v_{i+3},v_{i+6}} and {v_{i+1},v_{i+3},v_{i+6}}
have cyclic gaps respectively (3,3,2) and (2,3,3), so in these affine coordinates both are congruent to S in the regular model. Both have area equal to the maximum possible area in C. The signed area functional with fixed other vertices v_{i+3},v_{i+6} is linear in its third vertex, and takes the same nonzero extremal signed value at v_i and v_{i+1} (both on the same side of the line of the fixed vertices). Its level line is exactly the line through this side [v_i,v_{i+1}], and C lies in the side of this line containing the octagon, since moving to the opposite side would increase the signed area and hence the triangle area. Doing this for all eight sides forces C⊆C_0; the reverse containment was already proved. Thus C exactly is an affine-regular octagon. Conversely the source's known example attains √2 for the triangle with gaps (2,3,3), and affine invariance gives all its affine copies. This proves no other equality bodies, fully answering the separate original question.

## 6. Prior credit and scope

Lassak's 2006 barycentric strip argument gives the known unrestricted lower bound 1, known d=3 sharpness, and Doliwka–Lassak 1995 gives planar unrestricted √5−1; we claim neither as new. Lassak 2010 Theorem 2 already gives symmetric planar √2 and the affine-regular octagon example; we supply only the full equality characterization. 2010 Theorem 1 and its separate perimeter question are outside our count (the latter already has an internal note). Current actual main 842b1b4 contains no matching edge classification or octagon equality row, only the distinct perimeter result. Targeted external searches found 2010's own reposing of symmetric improvement and no direct later answer, but independent expanded archives/primary final page checks pending. No unsupported novelty, no Git/publication. No claim about asymptotic packing of arbitrary n+1 points, where the simplex need not have maximal volume; 2006 paper's separate asymptotic question is not addressed here.

### Independent priority gate, 26 December 2026 17:48 UTC
The sibling independent source screen confirms that the 2010 published primary p. 85 contains both exact questions. The 2006 author-uploaded manuscript p. 3 has the exact n≥4 conjecture; it also prints the top points as (±2,0,1), which cannot yield the asserted relative edge length 1 as described, since that edge itself has length 4 and its longest horizontal chord has length 4. We do not rely on the dubious printed example. The published 2006 pp. 43–47 version was inaccessible in this targeted search; use the author manuscript's exact wording with this limitation. Akopyan–Glazyrin 2014 DOI 10.1007/s10998-014-0051-2 generalizes a different Lassak 1999 prism/parallelotope axial diameter result. Full actual official LTS /api/solved 93,129 solved rows had zero exact hits. Actual main 7b13c03d showed only distinct cyclic-octagon work. ProbXiv official Lassak 1, maximum volume simplex 4, none relevant and hence no matching comment thread. EulerSolve, Luminary, Davis, TrueTuring public catalog and full untruncated D5 (34,827), Library (4,755), Problems (3,225) path screens returned zero exact hits. Modern targeted aiXiv/Zenodo/Hexagon and author-title queries located no exact prior. These are negative discovery checks, not a proof of absolute priority. Root-independent review passed 26 December 2026: all three arguments and finite determinant certificate verified.
