# Arbitrarily large minimal obstructions to additive inequalities (1989)

## Original questions
Richard K. Guy (ed.), Western Number Theory Problems, December 17 and 20, 1989, Problem 89:32 (Leo Chouinard via Bart Goddard), p.16, https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1989.pdf#page=16. Given strictly increasing positive integer variables a_1<...<a_n, consider inequalities a_i+a_j<a_k or a_i+a_j>a_k. The source lists two obviously impossible two-inequality systems (identical left side with conflicting ordered right sides, or common right side with conflicting ordered left sides). Q1 asks for an unsolvable system containing no obviously unsolvable subsystem. Q2 asks the same for weakly increasing nonnegative integer variables. Both answers are yes, in a much stronger form.

## Theorem
For each r>=3 there exists a system of 2r strict inequalities, among n=3r ordered variables, each of the form a_i+a_j<a_k or a_i+a_j>a_k, such that the full system has no solution even in unrestricted real variables, but every proper subsystem has a solution in strictly increasing positive integers. Therefore both original questions have positive answers, and no finite bound on the size of infeasible subsystems can characterize solvability in either variant. The construction uses distinct summands and every variable appears in exactly two of the displayed inequalities.

## Proof
Introduce r pairs of variables u_i,v_i (i=1,...,r) followed by r variables b_i. Set j=i+1 cyclically (r+1 means 1). The prescribed inequalities are
    v_i + u_j > b_i,
    b_i > u_i + v_j,
for each cycle edge i→j. These are precisely the allowed forms, with the second written u_i+v_j<b_i. The full system implies
    v_i-u_i > v_j-u_j
for every edge, which is a strict cycle and impossible for any real values.

To fix the order of the 3r variables once and for all, choose A=2^{r+2}. Baseline values are U_i=A+2^i, V_i=U_i+1, B_i=U_i+U_j+1. Both inequalities for edge i→j are equalities at baseline. The u_i,v_i are ordered as u_1,v_1,...,u_r,v_r, with adjacent positive gaps at least 1. The target baseline B_i exceeds every V_i (by choice of A), and all B_i are distinct: the unordered pairs {i,j} are distinct for r>=3, and binary sums 2^i+2^j determine the pair uniquely. Order the b_i by increasing B_i. Label the resulting ordering a_1,...,a_{3r}. This order is fixed independently of which inequalities are kept.

Now take any proper subsystem. Let H be the directed subgraph of the cycle consisting of edges for which both inequalities were retained. At least one edge is missing, so H is acyclic. Choose a ranking k_i in {1,...,r} satisfying k_i>k_j whenever i→j lies in H, by a reverse topological order (distinct ranks). Set u_i=U_i and v_i=U_i+1+epsilon*k_i with epsilon=1/(100r). The gap g_i=v_i-u_i deviates from its baseline 1 by at most 1/100. For each b_i, choose:
* if both inequalities retained, b_i=U_i+U_j+(g_i+g_j)/2 (strictly between requested sums since g_i>g_j);
* if only the first retained, b_i=U_i+U_j+g_i-epsilon/2;
* if only the second retained, b_i=U_i+U_j+g_j+epsilon/2;
* if neither retained, b_i=B_i.
All choices satisfy their retained strict inequalities and differ from B_i by less than 1/50. Similarly base variables move less than 1/50. All baseline gaps between adjacent labels were at least 1, so values remain strictly positive and strictly increasing in the prescribed order. They are rational, and multiplying all by 200r makes them integers and preserves every strict homogeneous inequality. This proves proper-subsystem feasibility.

Since each of the source's obvious two-constraint obstructions is infeasible under even strict ordered variables, no such pair occurs in these systems. In fact no proper subsystem is infeasible. Given any proposed bounded local test size k, choose r with 2r>k to see it cannot suffice.


## AI usage and review
OpenAI Dot developed the construction and proof. Independent AI mathematical review verified the cycle and all ordering details. No human peer review or Lean verification is claimed.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.

