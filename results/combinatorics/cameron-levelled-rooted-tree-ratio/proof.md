# Cameron's Levelled Rooted-Tree Ratio Inequality

Root independent source and mathematical PASS. One remaining whole original inequality from Peter J. Cameron's undated Problem 2, not the already answered weaker divergence; no prize. Exact source: https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/oldprob.pdf#page=1 ; HTML https://cameroncounts.github.io/web/QM/oldprob.html . Quote: “Is it even true that $f(k+1,n)/f(k,n)$ is at least $1+(n-1)/k$?”

Let \(f(k,n)\) count isomorphism classes of finite unordered rooted trees with \(n\) leaves, all at depth \(k\), for positive integers \(k,n\). For any such class \(T\), let \(a_i\) be its number of vertices at depth \(i\). Then \(1=a_0\le \cdots\le a_k=n\).

For each \(0\le i<k\), insert one new level between depths \(i\) and \(i+1\). For each vertex \(v\) at depth \(i\), partition its \(d_v\) children into \(b_v\) nonempty groups, where \(1\le b_v\le d_v\). Add one intermediate vertex per group, connecting it to \(v\) and to the group's children. The width \(t=\sum_v b_v\) of the inserted level attains every integer from \(a_i\) to \(a_{i+1}\) because integer intervals add to an integer interval. Distinct \(t\) give distinct rooted isomorphism classes with the insertion level marked.

Conversely, from a height-\(k+1\) tree and a choice of one of its \(k\) internal levels, suppress every vertex of that level, connecting its children directly to its parent. This yields exactly one height-\(k\) tree and one insertion gap. All marked pairs are counted by the fibers of this suppression map; automorphisms preserve depths. The preceding construction supplies at least \(a_{i+1}-a_i+1\) distinct pairs in each fiber. Thus
\[
 k f(k+1,n)\ge \sum_T \sum_{i=0}^{k-1}(a_{i+1}-a_i+1)
 =(k+n-1)f(k,n).
\]
Since \(f(k,n)>0\), this proves Cameron's inequality.

For \(n=1,2,3\) the counts are \(1,k,\binom{k+1}{2}\), respectively. Indeed the only branching for two leaves is a binary split, with its depth chosen from \(0,\dots,k-1\). For three leaves there is either one ternary split or two binary splits, one ancestral to the other, so there are \(k+\binom{k}{2}\) choices. Unlabelled unary paths and leaf depths determine the rest. These counts give equality. For \(n\ge4\), take the height-\(k\) tree having \(n\) branches at the root and unary paths thereafter. In its root-gap fiber the partitions of child branches of sizes \(3,1,\dots,1\) and \(2,2,1,\dots,1\) both give new width \(n-2\). They yield distinct rooted classes since the multisets of degrees of the intermediate vertices differ. This is one extra marked pair beyond the lower bound, so the inequality is strict.

## Prior and scope
The undated author-maintained list gives Problem 2 and attributes the weaker fixed-height divergence to Peter Johnson. Cameron’s 1997 paper, Theorem 2.7, prints Johnson’s lower bound and does not give the present linear-in-n inequality. The exact question's date was not verified. Related ranked binary shape enumerations and Euler-transform tree counts do not state this ratio. Current MathNotSlop main README checked at 592bc1c9d0c1cc70a84cf06044a68dc5df5c24b1; full LTS 91,565 rows screened by author and rooted-tree topic. Direct EulerSolve and ProbXiv query and indexed cross-archive searches yielded no exact match. Direct aiXiv returned an application shell, DataCite timed out. This is a conservative priority screen, not proof of absolute priority.

1997 motivation: https://doi.org/10.1016/S0012-365X(96)00226-9, Discrete Mathematics 167–168, 175–187, not 173–185. No claimed original year. No Git.
