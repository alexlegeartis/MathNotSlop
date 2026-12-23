# Original question

A partial linear extension is a linear extension of an induced subposet. A local realizer covers each comparable pair in its true order and every incomparable pair in both orders. Its load is the maximum, over the points, of the number of its partial extensions that contain that point. The local dimension $\operatorname{ldim}(P)$ is the least load of a local realizer.

> Can the coefficients $1/(4e)$ and $4\ln 2$ in the known lower and upper bounds on $\max_{|P|=n}\operatorname{ldim}(P)$, measured on the scale $n/\ln n$, be improved? *Kim, Martin, Masařı́k, Shull, Smith, Uzzell and Wang, §7, p. 11 of the 2018 preprint (Kim et al. 2020); journal publication in 2020.*



**Theorem 1**. *As $n\to\infty$, $$\max_{|P|=n}\operatorname{ldim}(P)=
 \left(\frac14+o(1)\right)\frac{n}{\log_2 n}.$$*



# 1. Reversing incomparable pairs

Fix a linear extension $L$ of $P$, and include it in the local realizer. The remaining demands are to reverse all incomparable pairs relative to $L$.

For a source block $B$ and a disjoint receiver set $T$, group receivers by their incomparable neighborhoods in $B$. Suppose $B$ precedes $T$ in $L$, or vice versa. For every nonempty profile $S\subseteq B$, concatenate $S$ and the receivers with profile $S$ in the opposite order, keeping the order of $L$ within each side. All cross pairs are incomparable, so this is a valid partial extension. Each receiver is used at most once per block; a source point is used at most $2^{|B|-1}$ times, or at most the total number of profiles if that gives a better bound. If the sides interlace, use separate profiles for source points before and after each receiver in $L$. The two loads become at most $2$ and $2^{|B|}$, respectively.

For use within any $U\subseteq P$, cut $L|_U$ into consecutive blocks of size at most $b$. Let each block send to all later points of $U$, and handle incomparable pairs inside each block individually. The added load is at most $\lceil |U|/b\rceil+2^b+b$. For a cross-pair problem with interlaced sides $U,V$, taking $U$ as the sole source takes load at most $2^b$ on $U$ and $2\lceil |U|/b\rceil$ on $V$.

# 2. A triangle-free graph of cluster pairs

Fix an integer $h\ge2$ and constants $0<\epsilon<\delta/4<1/16$. Divide $L$ into $h$ consecutive intervals of sizes differing by at most one. Apply Szemerédi regularity to the undirected comparability graph, with these intervals as a prepartition (Böttcher, Hladký, and Piguet 2012, Lemma 3). We obtain an exceptional set of size at most $\epsilon n$ and $M$ clusters of common size $q$, each inside an initial interval, with $h\le M\le M_0(\epsilon,h)$. At most $\epsilon M^2$ unordered cluster pairs are nonregular.

Only pairs in distinct initial intervals are processed at this stage. Call a pair medium if it is regular and its comparability density is in $[\delta,1-\delta]$. The medium graph on the $M$ clusters is triangle-free. In fact, for three clusters in distinct intervals, write $A<B<C$ in interval order. If $AB$ and $BC$ are regular with density at least $\delta$, then all but at most $\epsilon |A|$ elements $a\in A$ have at least $(\delta-\epsilon)|B|$ successors in $B$. For each such $a$, all but at most $\epsilon |C|$ elements of $C$ have a predecessor in that successor set; otherwise the density between two subsets of relative size at least $\epsilon$ would be zero, contradicting regularity of $BC$. By transitivity, the density of $AC$ is at least $1-2\epsilon$, so $AC$ is not medium.

Orient medium edges with indegree at most $\lceil M/4\rceil$. To see this, give each cluster $\lceil M/4\rceil$ slots and assign edges to incident slots using Hall’s theorem. For any set of edges with $s$ incident clusters, Mantel’s theorem bounds its size by $s^2/4\le s\lceil M/4\rceil$. Orient all other between-interval pairs arbitrarily, from source to receiver.

# 3. Exceptional points and short blocks

Place in $E$ the regularity exceptional set and all clusters incident to more than $\sqrt\epsilon M$ irregular pairs. The latter add at most $2\sqrt\epsilon Mq$ points. A regular non-medium pair has a minority relation, comparability if its comparability density is below $\delta$, and incomparability if above $1-\delta$. Mark a receiver atypical for the full source cluster if its minority degree exceeds $(\delta+\epsilon)q$. Regularity bounds the number of such receivers by $\epsilon q$ for each oriented pair. Move to $E$ any point atypical for more than $\sqrt\epsilon M$ sources. Summing these incidences gives $$|E|\le(\epsilon+3\sqrt\epsilon)n.$$ Every retained cluster has at most $\sqrt\epsilon M$ irregular neighbors, and every retained point is atypical for at most $\sqrt\epsilon M$ sources.

Set $b=\lfloor\log_2 n-3\log_2\log_2 n\rfloor$, so $b\sim\log_2 n$ and $2^b=o(n/\log_2 n)$. Use the internal block routine separately within each initial interval of retained points. Its load is at most $(n/h+1)/b+o(n/\log_2 n)$. Use the same routine within $E$, and take $E$ as the source for all pairs meeting $E$ just once. The total load of these latter two tasks is at most $3|E|/b+o(n/\log_2 n)$.

For between-interval pairs, use $b$-blocks to handle medium pairs, irregular pairs, and the atypical receivers of regular extreme-density pairs. Source load is $O(M2^b)$. A retained point has at most $\lceil M/4\rceil+2\sqrt\epsilon M$ source clusters to receive from in these tasks, so its receiver load is at most $$(\lceil M/4\rceil+2\sqrt\epsilon M)\lceil q/b\rceil
 \le (1/4+1/h+2\sqrt\epsilon)n/b+O(M).$$

# 4. Long blocks at extreme densities

Let $0<\alpha<1/2$, let $H=H_2(\alpha)$ be the binary entropy, and choose $\delta$ so small that $2\delta<\alpha$ and $D_2(\alpha\Vert2\delta)>8H$, where $D_2$ is binary relative entropy. These choices precede the choice of $\epsilon$. Set $K=\lfloor\log_2 n/(2H)\rfloor$.

For a regular extreme-density ordered pair, randomly partition the full source cluster into $K$-blocks, with at most one smaller remainder. Every typical receiver has minority degree at most $2\delta q$. For any full block, the chance that its minority count for that receiver exceeds $\alpha K$ is at most $2^{-K D_2(\alpha\Vert2\delta)}$. Indeed, sampling without replacement has exponential moment at most that of sampling with replacement: the mean of the products of $K$ distinct positive population factors is at most the $K$-th power of their mean by Maclaurin’s inequality. Optimizing the exponential bound gives the displayed probability. It is $O(n^{-4})$. A union bound over the fewer than $n^2$ block–receiver pairs gives a partition that works for all typical receivers.

The incomparable profile on each full block is then within Hamming distance $\alpha K$ of the all-zero or all-one profile, the same center for that cluster pair. There are at most $2^{KH}\le\sqrt n$ possible profiles by the binomial entropy bound. Run the profile construction with these profiles. Delete $E$ from source supports in the actual partial extensions; doing so cannot increase the profile count. For the remainder, split it into $b$-blocks and use ordinary profiles. Summed over all pairs, source load is $O(M(\sqrt n+2^b))=o(n/\log_2 n)$; receiver load is at most $$n/K+O(M(K/b+1))=(2H+o(1))n/\log_2 n.$$

# 5. Sharpness

All outstanding pairs are now covered. For every fixed choice of parameters, $M$ is bounded independently of $n$, and the normalized upper limit is at most $$1/4+2/h+2\sqrt\epsilon+3(\epsilon+3\sqrt\epsilon)+2H.$$ Choose $h$ large and $\alpha$ small, then $\delta$ and $\epsilon$ as above, and take $n$ to infinity. This gives the upper coefficient $1/4$ on the base-two scale.

Lewis (Lewis 2020, Theorem 4) already proved the matching lower bound, in fact for the expected local dimension of a uniformly random labelled poset. For the maximum alone one can see the same bound by counting. There are $2^{\lfloor n^2/4\rfloor}$ distinct labelled posets supported on two fixed nearly equal levels. A local realizer of load $D$ uses at most $Dn$ labels in all its partial extensions. Encode their ordered lists by the labels and a separator bit after each label. There are at most $(2n)^{Dn+1}$ such encodings, and each local realizer determines the poset. Thus the maximum $D$ is at least $(1/4-o(1))n/\log_2 n$.

# Related work and scope

Kim et al. (Kim et al. 2020) established the order of growth by covers using difference graphs. The present upper bound uses the standard profile idea directly on incomparable-pair demands, without splitting the poset or requiring a second partial extension for each covered pair. Lewis (Lewis 2020) established the sharp lower coefficient and studied pairs of Boolean layers; the Boolean lattice itself is treated separately by Hodor and Sordyl (Hodor and Sordyl 2025). We do not give an exact finite-$n$ maximum or determine the local dimension of Boolean lattices as their rank grows.

# AI Usage

OpenAI Dot developed the triangle-free comparison reduction, the Hall orientation and the low-entropy profile construction, checked the original question and the related work, and drafted the proof.

# AI Reviewers

A separate OpenAI research agent independently checked the use of prepartition regularity, the triangle-free and orientation arguments, the exceptional and profile load bounds, and the scope and priority of the result.





Böttcher, Julia, Jan Hladký, and Diana Piguet. 2012. “The Tripartite Ramsey Number for Trees.” *Journal of Graph Theory* 69 (3): 264–300. <https://doi.org/10.1002/jgt.20582>.





Hodor, Jędrzej, and Jakub Sordyl. 2025. “Local Dimension of a Boolean Lattice.” <https://arxiv.org/abs/2512.10413>.





Kim, Jinha, Ryan R. Martin, Tomáš Masařík, Warren Shull, Heather C. Smith, Andrew Uzzell, and Zhiyu Wang. 2020. “On Difference Graphs and the Local Dimension of Posets.” *European Journal of Combinatorics* 86: 103074. <https://doi.org/10.1016/j.ejc.2019.103074>.





Lewis, David. 2020. “The Local Dimension of Suborders of the Boolean Lattice.” <https://arxiv.org/pdf/2001.08628v2#page=5>.




