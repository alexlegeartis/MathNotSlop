# Original question

For a family of subsets, its profile records the number of members of each size. A Sperner family is an antichain under inclusion. In (Frankl and Katona 1985, sec. 8, p. 242), Frankl and Katona ask about $k$-wise intersecting Sperner families:

> We conjecture that all dominating vertices have one or two non-zero coordinates.

Their Definition 1.1 uses coordinatewise domination by convex combinations of the dominating vertices. It is enough to find a nonnegative linear functional exceeding its maximum on all two-rank profiles.

# A three-rank witness

Work with complements, so no union of three members covers the ground. We use the convention allowing repetitions; for families of size at least three, this is equivalent to requiring the condition for distinct triples. Smaller families cannot meet the weight threshold below.

Split the eleven points into $A,B$ of sizes two and nine. Take $A$ itself, all sets $\{a\}\cup T$ with $a\in A$ and $T\in\binom B2$, and all of $\binom B4$. These form an antichain. A triple using $A$ covers at most eight points of $B$. A triple not using $A$ must use at least two of the 3-sets to cover both its points, and again covers at most eight points of $B$. Give sizes $2,3,4$ weights $42,42,31$ and all other sizes weight zero. This family has value $$42\left(1+2\binom92\right)+31\binom94=6972.$$

# The two-rank bound

Delete zero-weight ranks. For sizes 2 and 3, the LYM inequality bounds the size by $\binom{11}3=165$, giving value at most $6930$. Equality is possible: all 3-sets avoid a three-member cover.

Write $\mathcal F$ for the 4-sets and $m=|\mathcal F|$. Frankl’s 3-wise Erdős–Ko–Rado theorem (Frankl 1976) gives $m\le\binom{10}{6}=210$ on taking complements, since $11\ge3\cdot7/2$. For sizes 2 and 4, every 2-set must avoid the lower 2-shadow of $\mathcal F$. If $m=\binom x4>0$, then $4\le x\le10$ and the Lovász form of Kruskal–Katona (Lovász 1979) gives $$|\partial_2\mathcal F|\ge\binom x2
   = \frac{12m}{(x-2)(x-3)}\ge\frac{3m}{14}.$$ Thus the value is at most $42(55-3m/14)+31m=2310+22m\le6930$, also when $m=0$.

For sizes 3 and 4, the 3-sets avoid both $R=\partial_3\mathcal F$ and $$P=\{[11]\setminus(U\cup V): U,V\in\mathcal F,\ U\cap V=\varnothing\}.$$ The two forbidden families are disjoint: a 4-set containing a triple in $P$ would cover the ground together with a witnessing pair. The appendix verifies the inequality $$31m\le42(|R|+|P|).$$ Consequently the value is at most $31m+42(165-|R|-|P|)\le6930$. Complementing the ranks gives the stated counterexample.

# Related work and scope

The two-wise profile theorem of Erdős, Frankl and Katona (Erdős, Frankl, and Katona 1984) is unchanged. Gronau (Gronau 1980) studied the largest unweighted size for multiple intersection. Here the separating objective depends on rank; the claim is not a new unweighted maximum or a classification of the full profile polytope.

# AI Usage

OpenAI Dot selected and screened the question, found the three-rank family by exploring block profiles, then derived the two-shadow reduction and wrote and ran the exact integer branch certificate.

# AI Reviewers

A separate OpenAI research agent checked the original question, the witness, the shifting and shadow arguments, and independently replayed the certificate, obtaining $223$ nodes and $112$ bound leaves.

# Exact certificate for the 3- and 4-set case

An $ij$-shift, with $i<j$, replaces $j$ by $i$ in a member containing only $j$ of this pair if the replacement was absent. It preserves the no-three-cover property. If a cover appeared, undo all actual moves in a covering triple. This loses at most $i$. If it does lose $i$, some unchanged member $B$ contained $j$ but not $i$. Its $i$-replacement was present originally, or $B$ would have moved. Use that replacement and the undone members, which supply $j$.

Shifting does not increase $|R|$ or $|P|$. More precisely, the lower shadow of the shifted family is contained in the shifted lower shadow. For a triple containing neither or both of $i,j$, a new occurrence in the shadow was already possible. For one containing $j$ only, both versions occurred before, since its witnessing member either contains both or did not move. For one containing $i$ only, at least one version occurred before. The same statements hold for the family of 8-sets that can be expressed as disjoint-pair unions. In the case containing both $i$ and $j$, if one witnessing member moved, the other could not have moved and contains $j$ but not $i$. Undo the first move and use the previously present replacement of the second; the pair is still disjoint and has the same union. The $j$-only case uses the present replacement of the member containing $j$, and the $i$-only case just undoes a move if necessary. Complementation preserves the number of unions. Thus we may assume that $\mathcal F$ is shifted, i.e., an ideal in componentwise order on increasingly listed 4-sets.

Each node maintains a forced-in ideal, a forced-out upset, and the two forbidden families already produced by the forced-in sets. The Kruskal–Katona binomial representation bounds the 3-shadow from below at every feasible eventual cardinality; the forbidden families cannot shrink. If these bounds do not certify the node, branch on one undecided 4-set. Inclusion adds its downset; exclusion removes its upset. In an inclusion branch any new pair covering seven or eight points excludes every set containing its complement, and hence the upsets of these sets. Uncovered triples also update $P$. The tests below use only exact integers. The text between the rules is executable as a standalone Python 3 script.



    from itertools import combinations
    from math import comb

    N = 11
    FULL = (1 << N) - 1
    def mask(t):
        return sum(1 << x for x in t)
    def indices(m):
        while m:
            u = m & -m
            yield u.bit_length() - 1
            m ^= u

    L = sorted(combinations(range(N), 4), key=lambda t: (sum(t), t))
    U = list(map(mask, L))
    T = list(map(mask, combinations(range(N), 3)))
    tbit = {t: 1 << i for i, t in enumerate(T)}
    ALL = (1 << len(U)) - 1
    leq = lambda x, y: all(a <= b for a, b in zip(x, y))
    down = [mask(j for j, t in enumerate(L) if leq(t, s)) for s in L]
    up = [mask(j for j, t in enumerate(L) if leq(s, t)) for s in L]
    shadow = [sum(tbit[u ^ (1 << x)] for x in s) for s, u in zip(L, U)]

    # A pair covering 7 or 8 points rules out every 4-set containing
    # its complement; its corresponding upward closure is also excluded.
    comps = [[FULL ^ (u | v) if (u | v).bit_count() >= 7 else 0
              for v in U] for u in U]
    exclude = {}
    for q in range(1 << N):
        if q.bit_count() in (3, 4):
            z = 0
            for i, u in enumerate(U):
                if (u & q) == q:
                    z |= up[i]
            exclude[q] = z

    def kk_shadow(m):
        x, j = 0, 4
        while m:
            h = j
            while comb(h + 1, j) <= m:
                h += 1
            x += comb(h, j - 1)
            m -= comb(h, j)
            j -= 1
        return x

    kk = [kk_shadow(m) for m in range(211)]
    nodes = pruned = 0
    def verify(A, E, R, P):
        global nodes, pruned
        nodes += 1
        a, r, p = A.bit_count(), R.bit_count(), P.bit_count()
        assert 31 * a - 42 * (r + p) <= 0
        W = ALL & ~(A | E)
        hi = min(210, a + W.bit_count())   # Frankl's 3-wise EKR theorem
        if all(31 * m <= 42 * (max(r, kk[m]) + p)
               for m in range(a + 1, hi + 1)):
            pruned += 1
            return
        def balance(i):
            d, u = (down[i] & W).bit_count(), (up[i] & W).bit_count()
            return 50 * min(d, u) + d + u
        j = max(indices(W), key=balance)
        B = A | down[j]
        E1, R1, P1 = E, R, P
        for i in indices(B ^ A):
            R1 |= shadow[i]
            for h in indices(A | ((B ^ A) & ((1 << i) - 1))):
                q = comps[i][h]
                if q:
                    E1 |= exclude[q]
                    P1 |= tbit.get(q, 0)
        if not B & E1 and B.bit_count() <= 210:
            verify(B, E1, R1, P1)
        verify(A, E | up[j], R, P)

    verify(0, 0, 0, 0)
    assert nodes == 223 and pruned == 112, (nodes, pruned)
    A = mask((0, 1))
    B = list(range(2, 11))
    witness = [A] + [mask((a, *t)) for a in range(2) for t in combinations(B, 2)] \
              + list(map(mask, combinations(B, 4)))
    for x, y in combinations(witness, 2):
        assert (x & y) not in (x, y)
    for x, y, z in combinations(witness, 3):
        assert x | y | z != FULL
    assert sum({2: 42, 3: 42, 4: 31}[x.bit_count()] for x in witness) == 6972
    print(f"Verified: {nodes} nodes, {pruned} bound leaves; 6972 > 6930.")







Erdős, Péter L., Peter Frankl, and Gyula O. H. Katona. 1984. “Intersecting Sperner Families and Their Convex Hulls.” *Combinatorica* 4: 21–34.





Frankl, Peter. 1976. “On Sperner Families Satisfying an Additional Condition.” *Journal of Combinatorial Theory, Series A* 20 (1): 1–11. <https://doi.org/10.1016/0097-3165(76)90073-X>.





Frankl, Peter, and Gyula O. H. Katona. 1985. “Polytopes Determined by Hypergraph Classes.” *European Journal of Combinatorics* 6 (3): 233–43. <https://doi.org/10.1016/S0195-6698(85)80033-0>.





Gronau, Hans-Dietrich O. F. 1980. “On Sperner Families in Which No $k$ Sets Have an Empty Intersection.” *Journal of Combinatorial Theory, Series A* 28 (1): 54–63. <https://doi.org/10.1016/0097-3165(80)90058-8>.





Lovász, László. 1979. *Combinatorial Problems and Exercises*. Amsterdam: North-Holland.




