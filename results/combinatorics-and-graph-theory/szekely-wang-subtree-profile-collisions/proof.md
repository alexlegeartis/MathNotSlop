# Local subtree-count profiles do not determine trees (2013 Problem 8)

**Independent root mathematical/source review PASS. One original full negative answer, with exponential collision multiplicity and stronger size-resolved local polynomial collision. No prize or absolute priority claim.**

## Exact source and scope
László A. Székely and Hua Wang, *Extremal values of ratios: distance problems vs. subtree problems in trees*, Electronic Journal of Combinatorics 20(1) (2013), #P67, DOI 10.37236/3020, published 24 March 2013. Primary §3 p8 https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i1p67/pdf#page=8 . Exact Problem 8: “Does the multiset \(\{F_T(v):v\in V(T)\}\) determine the tree \(T\)?” Here \(F_T(v)\) counts all nonempty subtrees containing v (single vertex included). The follow-up discusses counts \(F_T(v,x)\) of such subtrees of order x. We answer P8 negatively, and show even the multiset of polynomial-valued local profiles does not suffice. The latter is a strengthening, not a separately counted solution to vague P11 or P9/P10.

## Message lemma
For an oriented edge \(v\to w\), let \(p_{v\to w}(z)\) count subtrees rooted at v in its component after deleting vw, weighted by \(z^{|S|}\). Then
\[
p_{v\to w}(z)=z\prod_{t\sim v,\ t\ne w}(1+p_{t\to v}(z)),\qquad
f_v(z)=z\prod_{t\sim v}(1+p_{t\to v}(z)).
\]
This follows because a connected set containing v selects independently, on each neighboring branch, either nothing or a subtree containing its endpoint. In particular \(F_T(v)=f_v(1)\). These exact recurrences are standard; the new application is *balanced swapping equal messages while preserving the entire multiset of local profiles*, not merely the total number of subtrees.

If two fixed rooted limb types A,B have the same outgoing message at z=1 or identically as polynomials, interchanging them never changes messages outside the limbs. All messages and local profiles inside a fixed limb type depend solely on that rooted type and the incoming message from its exterior parent. This follows by successively propagating the recurrence from the root of the limb toward its descendants, with child-to-root messages fixed by its structure. Thus exchanging limbs between sockets with equal exterior incoming messages preserves their full multiset of local profiles as well.

## A 16-vertex exact counterexample to Problem 8
Use A=P4 rooted at an endpoint, B=P3 rooted at its center. At z=1 each has root-containing subtree count 4. For A, this counts initial path segments; for B, choose any subset of its two leaves.

Start with an edge uv. In T0 attach two copies of A to u, two copies of B to v, using a single edge to each limb root. In T1 attach one A and one B to each of u,v. Each graph has 2+2·4+2·3=16 vertices, and the directed messages across uv in either direction are (1+4)^2=25 in both trees. Thus each center has count 25·26=650. The outgoing message from a center toward any of its attached limb roots is (1+25)(1+4)=130. Each of the two A limbs and two B limbs therefore has the same exterior message in both trees; the lemma proves equality of full local count multisets.

They are nonisomorphic: their four vertices of degree three are u,v and the two B roots. The subgraph induced by these four vertices is K1,3 in T0 (center v and three neighbors u and the two B roots), but P4 in T1 (B root—u—v—B root). All other vertices have degree at most two.

Explicit common multiset (exponent = multiplicity):
\[
\{134^{[2]},263^{[4]},266^{[2]},396^{[2]},524^{[4]},650^{[2]}\}.
\]
Inside A, moving along the attached path gives counts \(4\cdot131=524,3\cdot132=396,2\cdot133=266,1\cdot134=134\); inside B, root \(4\cdot131=524\), each leaf \(1+131\cdot 2=263\). Thus the entire original conjectural reconstruction fails.

## Exponentially many collisions, including full size-resolved profile
We give a reusable construction in either integer messages at z=1 or formal polynomial messages. In the first setting take the preceding A,B; in the second use the seven-vertex rooted types below with identical root-subtree polynomials. Both have maximum degree after attachment at most three, and A,B are rooted nonisomorphic.

For \(m\ge1\) take the host path \(w_1,\ldots,w_m\). At each host w attach three new leaves and two children u,v. To each child attach exactly two rooted limbs via single edges. For a bit zero choose pairs AA at u and BB at v; for a bit one choose AB at each. Every choice uses two A and two B limbs per host. Let R denote the common outgoing message of the two limb types. Each child-to-host message equals \(z(1+R)^2\) (at z=1 omit z). Therefore all messages along the path and toward its pendant leaves and children are independent of every bit, by rooted recurrences from each path endpoint. At the two children of the same host, the exterior-to-child messages are identical, since their host-to-child recursion excludes one equal child message. Both children now send the same message toward any attached limb, namely \(z(1+p_{w\to u})(1+R)\). Hence the counts/polynomials at host vertices, host leaves, children, and multiset inside the four limbs at each host are all bit-independent. This proves equality of the global multiset.

All host vertices have degree at least five; every other vertex has degree at most three. The host path is intrinsically recognized. At each host, the two nonleaf off-path children are intrinsically distinguished from its attached leaves, and the pair of their rooted branch types is \(\{AA,BB\}\) vs \(\{AB,AB\}\). These multisets are distinct because A,B are rooted nonisomorphic. Thus a graph isomorphism induces a path isomorphism preserving bits, so at most the identity/reversal of the bitstring. Consequently at least \(2^{m-1}\) distinct isomorphism classes have the same multiset.

For numeric A=P4, B=P3, total vertices per host are 1+3+2+8+6=20, yielding at least \(2^{m-1}\) count-profile mates on 20m vertices. Add \(0\le r<20\) extra pendant leaves to \(w_1\) to obtain the same bound on every n≥20 with \(m=\lfloor n/20\rfloor\). The equal-exterior-message argument still applies and the host remains recognizable. A possible reversal can only reduce the upper bound of two strings per isomorphism class, so the lower bound is unaffected.

For symbolic messages, explicit rooted types A',B' on seven vertices:
- A': its root has a leaf and a 5-vertex rooted child C. The root of C has one leaf and an endpoint-rooted three-vertex path as children.
- B': its root has an endpoint-rooted two-vertex path and a 4-vertex rooted child D. D has one child, the center of the three-vertex star.

These rooted types are not isomorphic (root-child sizes (1,5) vs (2,4)), and all degrees after attachment are at most three. Their root-subtree generating polynomials coincide identically:
\[
\begin{aligned}
p_{A'}(z)&=z(1+z)\{1+z(1+z)(1+z+z^2+z^3)\},\\
p_{B'}(z)&=z(1+z+z^2)\{1+z[1+z(1+z)^2]\}\\
&=z+2z^2+3z^3+4z^4+4z^5+3z^6+z^7=p_{A'}(z).
\end{aligned}
\]
Apply the same host construction with these types, now with polynomial messages. The 34m-vertex family has at least \(2^{m-1}\) pairwise nonisomorphic members sharing the multiset \(\{f_v(z):v\in V(T)\}\), not just its evaluations at z=1. Extra \(0\le r<34\) leaves on \(w_1\) cover every n≥34. Since the coefficients of \(f_v(z)\) are exactly the local counts by subtree size, this is strictly stronger than Problem 8. It also implies the global subtree-size polynomial agrees, by \(\sum_v f_v(z)=\sum_{S\ne\varnothing}|S|z^{|S|}\). No claim that all bivariate leaf-size polynomials, chromatic symmetric functions, or rooted labeled profiles agree.

## Priority and duplicate screen
- Primary Problem 8 exact p8 verified. Fresh MathNotSlop main blob 189aa25b9d54276021c5ced27e386c0f873a6898 no relevant entry; fresh full Left to Solve 92,554 solved records exact author/problem/profile searches no relevant record. Indexed literature searches “Does the multiset” “subtrees” “determine the tree”, “local subtree polynomial” multiset/nonisomorphic, “subtree sequence” and exact title Problem 8 located source, no exact prior refutation in results inspected. Indexed aiXiv, ProbXiv, EulerSolve, TrueTuring, Hexagon, Zenodo, MNS, itsdavis, conjecture-lab searches no matching exact result. Direct archive/DataCite endpoint probes all timed out (no claim complete archive coverage).
- Stephan Wagner and Hua Wang, *Indistinguishable Trees and Graphs*, Graphs and Combinatorics 30 (2014), 1593–1605, DOI 10.1007/s00373-013-1360-6, provides pseudosimilar-root/coalescence and double-coalescence constructions for several **global** invariants including subtree polynomial, and answers Jamison's distinct average-subtree-order question. Such equal-root-message constructions are classical, and pseudosimilar vertices of a fixed tree also yield identical local ordinary subtree polynomials at those roots. Our 7-vertex rooted polynomial equality should not be claimed novel per se; our use of balanced swaps preserves the multiset at *all* vertices and creates an exponential class. The indexed source portions checked do not assert this exact invariant collision. Full author PDF direct open failed; disclose bounded screen. Related recent *Chromatic symmetric functions and polynomial invariants of trees* (DOI 10.1112/blms.13144) constructs arbitrary large families for a **global** size-and-leaves subtree polynomial, not the multiset of local size polynomials. Bartha–Burcsi–Lipták 2016, *Reconstruction of Trees from Jumbled and Weighted Subtrees*, gives collisions for **global** subtree data, not this stated invariant. No assertion of absolute novelty.
- A small exact finite computation independently built both 16-vertex graphs and computed polynomial messages for each vertex: equal count multiset as displayed, but unequal full polynomial multisets (as expected). Two 34-vertex host gadgets verified full polynomial multisets equal. Diagnostic is not the proof; symbolic seven-vertex equality and switching lemma prove all sizes. No claim minimal order.
- Independent root review passed: source Problem 8, 16-vertex count collision and nonisomorphism, equal-message recurrence, host gadget structure, and seven-vertex polynomial identity checked. No human/Lean verification or prize is claimed. 

- Pre-publication independent root priority refresh at 15:42 UTC: complete Left to Solve 92,613 rows, no relevant matches; MathNotSlop current source head 6f1c46be independently verified. Fresh README actual blob c43fea5653614a845ead658f10ee634435a07b64, no relevant match. This does not cure the stated archive access limitations.
