# The Even and Odd Seidel Columns from Dumont Permutations (2007–2010)

**Status:** verified proof of two original questions (Conjectures 5.6/5.7 equivalent, and Conjecture 5.8), final 2010 author manuscript. Both original boundary omissions are disclosed.

## Theorem
Let D3_{2n} be all permutations of [2n] whose every descent is between two even values. Let D4_{2n} be permutations π with π(i)<i implying both i and π(i) even. The standard Foata cycle-flattening bijection specified in source Prop1.10 maps D3 to D4: write cycles in increasing order of their maxima, with maximum first, erase parentheses. Thus D4's last row entry π(2n) is exactly the successor of 2n in the final cycle (equivalently successor in D3 word, except terminal singleton mapped to 2n).
Put \(F_n(k)=\#\{\pi\in D4_{2n}:\pi(2n)=2k\}\), 1≤k≤n. Then
\[
 F_n(k)=g_{2n,k}
\]
where the even Seidel columns (as source Eq4.1/table) obey \(g_{2n,k}-g_{2n,k+1}=g_{2n-1,k}=\sum_{j=1}^k g_{2n-2,j}\) for k<n and \(g_{2n,n}=\sum_{j=1}^{n-1}g_{2n-2,j}\), n>1, g2,1=1. Also the count of D4 π with π(2k)=2 is g_{2n,n-k+1} by reflecting permutation graph in antidiagonal after deleting the fixed 1, exactly source Prop1.10. Reverse-complement of D3 tail after fixed1 gives predecessor-of-2 counts for k>1, with first 2 after fixed1 as the natural missing-boundary convention.

## Proof
### Ascending insertion of all values
Use sentinels 0 on the left and +∞ on the right, and scan values x=1,...,2n in increasing order. Represent each maximal uninserted run by a hole; always include one rightmost hole adjacent +∞, which is the only one permitted to be empty at the end. Start \(0\,\square\,\infty\). When choosing a hole for x, there are four possible replacements determined by whether its actual left and right neighbors in the final permutation are >x or <x:
 valley: \(\square x\square\); double ascent: \(x\square\); double descent: \(\square x\); peak: \(x\).
Valleys and double ascents may use any hole; double descents and peaks may only use a non-rightmost hole (right neighbor cannot be +∞). Other holes must eventually be filled. This known FV-type encoding is bijective: for given final permutation restrict to inserted letters and compress maximal runs of larger letters into holes including the terminal placeholder, tracking x; conversely valid sequence of replacements with final only terminal hole gives unique word and all local types because any remaining nonterminal hole must be filled by larger letters. No extra constraints. Since every descent in D3 joins two even labels, **all odd letters are double ascents** (0 and +∞ ensure the first/last positions as well). Every even letter can use any of four types. Conversely these local type restrictions ensure every downstep is even-even.

Let h be number of nonterminal holes. Each such hole has a right endpoint already inserted. It is an even label: only a valley or double descent creates a hole whose right endpoint is x; odd x is a double ascent. Labels are distinct; a valley at any hole creates a new left hole with right endpoint x while retaining selected hole and old endpoint (or terminal); double ascent retains endpoint; double descent replaces selected nonterminal endpoint by x; peak deletes selected nonterminal hole. Odd double ascents can choose any of h+1 holes, do not affect labels. Process consecutive odd/even pairs.

### Transfers
For each h≥0 let \(A_h=(h+1)^2\), \(B_h=(h+1)(2h+1)\), \(C_h=h(h+1)\). The unmarked transfer matrix T (rows initial h, columns resulting h') has up \(T_{h,h+1}=A_h\), stay \(T_{h,h}=B_h\), down \(T_{h,h-1}=C_h\) if h≥1. Indeed the odd insertion has h+1 choices; the even valley or double ascent h+1, the even double descent/peak h. All are independent of detailed labels.

Track specifically a marked endpoint label (old even value). When it must survive a pair, one can still use any hole for valley or double ascent; only the h−1 *unmarked* nonterminal holes may be used for double descent/peak. The transfer S on marked states h≥1 is
\[
 S_{h,h+1}=A_h,\qquad S_{h,h}=2h(h+1),\qquad S_{h,h-1}=(h-1)(h+1)
\]
where h−1≥1. The creation transfer E from unmarked h≥0 to marked h'≥1 introduces the just inserted even label through valley or dd:
\[
 E_{h,h+1}=A_h,\quad E_{h,h}=C_h\quad(h≥1).
\]
The rectangular matrix N maps the unmarked index h to the same marked index h with entry h for h≥1 (all others zero). Two exact identities
\[
 TN-NS=E,\qquad ES-TE=TN
\]
hold. First identity follows by counting final marked endpoint choices: h' total choices after the pair, h prior choice times transitions retaining its old label, difference exactly the choice newly created. Algebraically at h→h+1, difference \(A_h(h+1)-hA_h=A_h\); at h→h, \(h B_h-2h^2(h+1)=C_h\); at h→h−1, \(C_h(h-1)-h(h-1)(h+1)=0\). For second identity direct multiplication gives zero for h→h+2, and the respective coefficients
\[
 (h+1)^3,\quad h(h+1)(2h+1),\quad h(h+1)(h-1)
\]
at h' = h+1,h,h−1, exactly entries of TN. All outside index ranges zero; at h=0 only h'=1 contribution 1, at h=1 the down entry to h'=0 absent. These identities are locally finite matrix products; no infinite summation issue for finite powers.

### Endpoint counts
Write e0 for unit at unmarked zero, e1 for unit at marked one, with transpose convention yielding row/column products. For k<n, insertion of final 2n must be a peak whose chosen hole is the sole nonterminal hole with endpoint 2k, in state h=1 immediately before final odd/even pair. There are two choices of insertion for odd 2n−1 and one for final peak. Mark must have been born at step k and retained until this point. Therefore
\[
 F_n(k)=2e_0^T T^{k-1}E S^{n-k-1} e_1\quad(k<n).
\]
If k=n, 2n is terminal in D3 and last permutation value in D4 equals itself (a final singleton). It must be inserted as a double ascent in state h=0, unique choices at final pair, so
\[
 F_n(n)=e_0^TT^{n-1}e_0 = \sum_{j=1}^{n-1}F_{n-1}(j)\quad(n>1)
\]
by total D3_{2n−2} count (complete words correspond to histories returning to h=0).

For k≤n−2 use ES−TE=TN:
\[
 F_n(k)-F_n(k+1)=2e_0^TT^kNS^{n-k-2}e_1.
\]
Use telescoping of first identity \(T^kN-NS^k=\sum_{j=1}^k T^{j-1}ES^{k-j}\), with \(e_0^TN=0\). Thus difference equals
\[
 \sum_{j=1}^k 2e_0^TT^{j-1}ES^{n-j-2}e_1=\sum_{j=1}^k F_{n-1}(j).
\]
For boundary k=n−1, \(Ee_1=Te_0\) (both have unmarked entries h=0:1, h=1:2, rest zero). Then \(F_n(n-1)-F_n(n)=e_0^TT^{n-2}(2Ee_1-Te_0)=F_n(n)=\sum_{j=1}^{n-1}F_{n-1}(j)\). F_1(1)=1. Exactly the recurrence for even Seidel columns; hence result for all n,k. QED.

### Diagnostics
Independent brute enumeration of every D3 and D4 permutation for n≤6, checked source statistics. D4 final value counts for n=1..6 (k ascending): [1]; [2,1]; [8,6,3]; [56,48,34,17]; [608,552,448,310,155]; [9440,8832,7672,6064,4146,2073]. D3 successor-of-2n counts match entries k<n; final n entry equals number with 2n last. Source's D3 position-of-2 equivalence is already false at n=2, corrected to D4 in 2010 indexed text. These checks are diagnostic, not proof.


## Exact 2010 reposing verified; additional odd-column conjecture fully resolved
Primary author manuscript 2010, page12, https://www.academia.edu/64677199/New_Dumont_Permutations (lines93–95 of indexed full text). Conjecture 5.6 exactly repeats successor of 2n and predecessor of 2 for D3; the final **Conjecture 5.7** exactly repeats last-on-2k in D4 and corrects the position-of-2 equivalence to **D4**. No terminal convention is explicitly printed in 5.6; literal k=n successor/predecessor counts cannot equal positive g_{2n,n} without singleton boundary, whereas 5.7 is exact without convention. Our theorem proves full 5.7 and 5.6 for actual neighboring entries, gives the natural missing terminal count, and identifies the endpoint omission honestly. This is one original 2007/2010 equivalent problem (not two counts). 

The following distinct **Conjecture 5.8** in the final 2010 paper also follows from the endpoint theorem by a new explicit column-shift bijection. It asks for the odd-column refinements among π∈D4_{2n} with π(2n)=2: the count where m∈[n−1] is the least index such that π(2m+1)=2m+2 equals g_{2n−1,m}; the count where no such m exists equals g_{2n−1,n−1}. The latter is correct for n≥2; at n=1 source convention g_{1,0}=0 but the sole D4_2 permutation 12 has π(2)=2 and no m, so correct boundary count1. This is a separate 2010 original question, not an equivalent formulation of even-column endpoints.

Proof: fix k<n. For last-value class \(L_k=\{\pi\in D4_{2n}:\pi(2n)=2k\}\), swap the two even column labels 2k and 2k+2. From L_{k+1} into L_k this is always valid: last row is even, while the other value is increased; all deficiencies remain legal (allowed iff both row and value even). Conversely from L_k into L_{k+1}, lowering other value 2k+2 to 2k can violate the restrictions only when its row is odd and strictly greater than 2k but at most 2k+2; exactly row 2k+1. Therefore this injection has complement
\[
 E_k=\{\pi\in L_k:\pi(2k+1)=2k+2\},\quad
 |E_k|=F_n(k)-F_n(k+1)=g_{2n-1,k}.
\]
Define a cyclic relabeling of even columns \(2k\mapsto2\), \(2j\mapsto2j+2\) for 1≤j<k, leaving all other labels unchanged. Applied to E_k, this sends last value to2, and every other moved value increases. Thus legality persists. The condition π(2k+1)=2k+2 is unchanged. For j<k, a new value 2j+2 can appear at row 2j+1 only if the old value there was 2j, which was forbidden at that odd row. Hence k is the least index with the indicated adjacent odd-row event. Conversely, for any π in L_1 with least index k, invert this column cycle. The last row's value grows; all other changed values 2j+2 decrease to2j, j<k. At odd rows no illegality arises precisely because no earlier event π(2j+1)=2j+2 occurs. This inverse preserves the k event and proves the exact bijection. The no-event subclass of L_1 is likewise in bijection with L_n by inverse of the full cyclic relabeling across even columns (same check for all j<n), so has size F_n(n)=g_{2n-1,n-1} for n≥2. This proves entire complementary distribution. No new count for trivial endpoint caveat.

### Diagnostic for odd-column refinement
Brute force over D4_{2n} n≤6 and classification of least event m matches g_{2n−1,m}; no-event count equals F_n(n) (separate n=1 handled).

Verified actual n=1..6 odd-class counts: n1 no-event1; n2 m:[1], no-event1; n3 [2,3], no-event3; n4 [8,14,17], no-event17; n5 [56,104,138,155], no-event155; n6 [608,1160,1608,1918,2073], no-event2073. Exact enumeration confirms the boundary. Independent priority: complete official LTS 91,683 rows at 2026-12-26 11:50:44 UTC zero exact source/semantic; direct ProbXiv Dumont 3, Burstein4, Stromquist1, all unrelated, no relevant comments. Direct modern searches no exact endpoint or odd-column proof found; 2010 reposing directly verified above. Euler/aiXiv/Zenodo targeted searches no exact, full index to be rechecked by sibling if available. No assumption of literature firstness.


Independent OpenAI research agent checked the complete proof including all matrix identities and column relabeling, on 26 December 2026. C5.5 is a separate question, not included. Part of SLOP; please cite the unified citation in refs.bib.
