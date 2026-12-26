# Pairwise union areas do not order total union areas of translated squares (Capoyleas–Pach, 1991)

## Original question

Capoyleas and Pach, *On the perimeter of a point set in the plane*, CCCG 1991, pp. 54–57, §4, p. 57 ([primary scan](https://cccg.ca/proceedings/1991/paper14.pdf#page=4)), ask whether the ordering of all corresponding pairwise union areas of two families of axis-parallel unit squares implies the same ordering of total union areas.

## Proof

Use squares of side 14 with lower-left corners
\[
 A: (0,0),(1,7),(9,6),\qquad
 B: (0,0),(4,5),(11,2).
\]
For \(A\), the pair intersection areas in order \(01,02,12\) are \(91,40,78\); for \(B\), they are \(90,36,77\). The respective triple intersection areas are \(35,27\), obtained from the maximum coordinate ranges. All corresponding pair unions therefore have strictly larger area for \(B\). But inclusion–exclusion gives total union areas \(588-91-40-78+35=414\) and \(588-90-36-77+27=412\). Divide all lengths by 14 to obtain unit squares. This reverses the requested comparison, with gap \(1/98\). Three squares are minimal because for two squares the pairwise union is the total union.

## Local nonidentification

Take unit squares at \((0,0),(a,c+d),(a+b,c)\), with \(a,b,c,d>0\), \(a+b,c+d<1\). Put \(A_0=1-a,B_0=1-b,C_0=1-c,D_0=1-d\). The pair overlaps are
\[
 r_1=A_0(C_0+D_0-1),\quad r_2=(A_0+B_0-1)C_0,\quad r_3=B_0D_0
\]
and the triple overlap is \(t=(A_0+B_0-1)(C_0+D_0-1)\). Set \(A_0=bk\), \(C_0=dk\), \(k>1\). Then \(r_1=r_2=bd\,k(k-1)\) and \(t=bd(k-1)^2\).

Start at \(a=b=c=d=s\), \(0<s<1/2\), so \(R=r_1=r_2=(1-s)(1-2s)\) and \(r_3=(1-s)^2\). Perturb \(B_0,D_0\) to \((1-s)e^v,(1-s)e^{-v}\) and choose \(k>1\) uniquely from \(bd\,k(k-1)=R\). All original strict inequalities persist for sufficiently small \(v\). The product \(bd=1+r_3-B_0-D_0\) strictly decreases when \(v\ne0\); consequently \(k\) and \(t=R(k-1)/k\) strictly increase. Thus all three pair overlap areas remain unchanged while the total union area strictly changes. By taking \(s,v\) sufficiently small this failure occurs arbitrarily close to coincident squares. A small positive uniform dilation of the lower-total-area configuration's corner positions strictly decreases each pairwise overlap, since every pair differs in at least one coordinate. By continuity its total union remains smaller. This supplies strict reverse comparisons in every neighborhood of a coincident triple.

## Scope and credits

The original question concerns pairwise union areas, not Euclidean center-distance contractions or the Kneser–Poulsen conjecture. The latter is not refuted by this example. The exact CCCG question is verified; the alternate DIMACS version was not inspected. A targeted contemporary and repository search found no exact prior result, without establishing absolute historical firstness.

AI Usage: OpenAI Dot located the source and found the rational witness by finite exact integer enumeration, then derived the local argument. The proof uses only the displayed arithmetic and formulas. AI Reviewers: a separate root OpenAI Dot agent checked the primary question, integer arithmetic, local overlap formulas, and strict perturbation; this is not formal verification or human refereeing.
