# A fiber map on the circle with no continuous sub-fiber map

## Original question and definitions

Rhee's [Question 2, printed p. 155 (1982)](http://topology.nipissingu.ca/tp/reprints/v07/tp07112.pdf#page=10) asks whether every fiber map \(\alpha\) admits a continuous fiber map \(\beta\) such that \(\beta(x)\subseteq\alpha(x)\) for every \(x\). Its exact fiber axioms are on [p. 149](http://topology.nipissingu.ca/tp/reprints/v07/tp07112.pdf#page=4). The same question recurs as G13 on [p. 25 of Pearl's collection (2003)](https://arxiv.org/pdf/math/0312456v1#page=31), without a recorded solution.

For a continuum \(X\), \(C(X)\) is the hyperspace of nonempty subcontinua with the Hausdorff metric \(H\). A continuum \(A\) containing \(x\) is admissible at \(x\) if every point sufficiently close to \(x\) belongs to a continuum arbitrarily close to \(A\). Rhee's fiber maps assign to every \(x\) a nonempty compact family of such continua. They contain \(\{x\}\) and \(X\), contain an order arc (an arc linearly ordered by inclusion) between any properly nested two members, and are lower semicontinuous. A continuous fiber map is continuous in the Hausdorff metric on compact families.

## Theorem and proof

There is such a fiber map on \(X=\mathbb R/\mathbb Z\) with no continuous sub-fiber map. Each fiber is one order arc or the union of two order arcs.

Let \(X\) carry its invariant geodesic distance. For \(0\le t\le1\), put

\[
A_\pm(x,t)=\{x\pm s\pmod1:0\le s\le t\},\qquad
B_\pm(x)=\{A_\pm(x,t):0\le t\le1\}.
\]

The Hausdorff distance between \(A_\pm(x,t)\) and \(A_\pm(y,u)\) is at most \(d(x,y)+|t-u|\). The two families \(B_\pm(x)\) are compact strictly increasing order arcs, both from \(\{x\}\) to \(X\). Their proper non-singleton members are pairwise incomparable across the two signs: if \(0<s,t<1\), take a positive advance of size \(h<\min(s,1-t)\) and a negative advance of size \(h'<\min(t,1-s)\) to witness the failures of inclusion in the two directions. Thus the branches meet only at their endpoints.

Choose \(p\ne q\). Set \(U_+=X\setminus\{p\}\) and \(U_-=X\setminus\{q\}\), and define

\[
\alpha(x)=\bigcup_{\sigma\in\{+,-\},\ x\in U_\sigma}B_\sigma(x).
\]

These are nonempty compact families. Every member is admissible, because translating a continuum containing \(x\) by \(y-x\) gives a continuum containing \(y\), at Hausdorff distance at most \(d(x,y)\). Both endpoints occur. Any comparable proper non-singleton pair lies on the same branch, so the order-arc condition follows, with the endpoint cases handled by choosing the branch of the other point. Lower semicontinuity follows because the chosen available branch remains available near \(x\), and \(A_\sigma(y,t)\to A_\sigma(x,t)\). This proves all fiber axioms.

If \(\beta(x)\subseteq\alpha(x)\) is itself a fiber of a fiber map, it contains an order arc from \(\{x\}\) to \(X\). Since its interior is a chain, it lies in one branch by incomparability; the continuous arc parameter \(t\) attains all values in \([0,1]\). Thus this is a full branch. Moreover any other proper non-singleton member of \(\beta(x)\) forces its entire branch by the order-arc condition between that member and both endpoints, the same incomparability and intermediate-value arguments. Hence every such fiber is exactly the union of a nonempty subset of the available branches.

If \(\beta\) is continuous, the normalized compact family

\[
x\longmapsto\{A-x:A\in\beta(x)\}
\]

is continuous by \(H(A-x,D-y)\le H(A,D)+d(x,y)\), and the corresponding family estimate. It takes values in the finite discrete set \(B_+(0),B_-(0),B_+(0)\cup B_-(0)\). Since \(X\) is connected, this map must be constant. That would fix a nonempty set of signs available everywhere. But plus is unavailable at \(p\), and minus at \(q\). Contradiction.

## Related work and scope

The circle does admit continuous fiber maps without containment in the prescribed \(\alpha\). Curtis's [1985 existential theorem, Section 5](https://doi.org/10.4153/CJM-1985-040-7) does not imply a continuous sub-fiber for every prescribed fiber map: it starts from the largest \(c\)-function. Curtis's Example 6.3 provides an admissible continuum with no \(c\)-function, hence separately answers the adjacent Question 1 negatively. Rhee's conditions imply a \(c\)-function by using the order arcs from \(\{x\}\) to each fiber member. No new claim is made for Question 1. Rhee–Nishiura (1983) and Rhee (1985) study related existence and obstruction properties. Targeted checks of citing and subsequent works and resolution catalogues did not locate an exact prior answer to Question 2, but some related papers were available only through indexed material. This is one original historical question, not a second count for the 2003 reprise.

OpenAI Dot developed the proof and performed source and related-literature checks. A separate OpenAI Dot researcher independently reviewed the proof, source definitions and scope, and identified the 2003 restatement. No formal verification or human referee report is claimed.
