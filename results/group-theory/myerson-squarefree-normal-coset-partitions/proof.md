# Normal coset partitions of squarefree common index (2010)

## Original question

Myerson, Western Number Theory Problems 2010, Problem 010:10, p. 5 ([primary source](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2010.pdf#page=5)): for composite squarefree m, do m pairwise disjoint cosets of normal subgroups of common index m force two of the subgroups to coincide?

## General obstruction

A finite partition by cosets of finite-index normal subgroups cannot contain a subgroup H which occurs exactly once and contains no other subgroup from the partition if G/H has nontrivial cyclic socle.

Quotient G by the common intersection; this preserves disjointness and subgroup containments and makes G finite. Write G as the disjoint union of g_j H_j, H=H_1, π:G→R=G/H_1, r_1=π(g_1), and L_j=π(H_j). For every r∈R, counting a fibre gives

|H_1| = Σ_j |H_1∩H_j| 1_{r∈π(g_j)L_j}.

Every nonempty fibre intersection is a translate of H_1∩H_j. Here L_1=1 and every L_j for j>1 is nontrivial normal.

The nontrivial cyclic socle S of R is the direct product of distinct minimal normal subgroups M_i, of distinct prime orders p_i. Minimal normal subgroups of cyclic S have prime order by characteristic-subgroup minimality; cyclic S has a unique subgroup of each order. For s=(s_i)∈S use the rational weight

w(s)=∏_i (1_{s_i=1}−1/p_i).

Then w(1)>0, and the sum over every M_i-coset in S is zero. Put r=r_1s in the fibre equality, multiply by w(s), and sum over S. The left side vanishes. The j=1 term is |H_1|w(1)>0. Each L_j for j>1 contains a minimal normal M_i of R, so {s∈S:r_1s∈π(g_j)L_j} is a union of M_i-cosets, with zero weight sum. Contradiction.

## The squarefree theorem

Every nontrivial finite squarefree-order group R has cyclic socle. Standard squarefree solvability follows by the following transfer argument. For the least prime q dividing |R|, let P=C_q be a Sylow subgroup. N_R(P)/C_R(P) has order dividing both q−1 and |R|, hence trivial. Choose representatives t_a of right cosets P\R, and write t_a x=h_a(x)t_{σ_x(a)}. Since P is abelian, V(x)=∏_a h_a(x) is a homomorphism: the factorization for xy is h_a(x)h_{σ_x(a)}(y), and permutations preserve products. For a generator x of P, cycles of σ_x have length 1 or q. The product along a q-cycle is t_ax^qt_a^−1=1; each fixed cycle corresponds to a coset of P in N_R(P) and contributes x. Therefore V(x)=x^[N_R(P):P] is nontrivial and V is onto P. The kernel has smaller squarefree order and is solvable inductively; R is solvable.

A minimal nontrivial normal subgroup of a finite solvable group is elementary abelian: its commutator subgroup is characteristic and solvability forces it to be abelian, then its prime torsion is characteristic. Squarefreeness gives prime order. Different minimal normal subgroups have distinct prime orders, intersect trivially, and commute since their commutators lie in their intersection. Their product is therefore cyclic and nontrivial.

In the original problem, quotient by the common intersection of all H_i. The m cosets of index m partition the finite quotient by cardinality. If any H_i occurs once, no other H_j can be contained in H_i by equality of indices. The quotient by H_i has squarefree order m and hence cyclic socle; apply the general obstruction. In fact every subgroup repeats at least twice.

## The known reverse direction

The original remark already records nonsquarefree examples. For m=p²r, select an F_p-linear operator A on F_p² with irreducible quadratic characteristic polynomial. The p² lines (Av,0)+span((v,1)), v∈F_p², partition F_p³ because A+uI is invertible at every height u. Their direction subgroups are distinct. In G=(F_p³)^r×C_r, in slice c∈C_r partition the factor labelled c by these lines, leaving the other factors full. The m cells are cosets of distinct normal subgroups of index p²r: different slices constrain different factors, and within a slice the directions are distinct. This is a self-contained variant of the construction of Schwartz recorded in WCN000:15 (2000).

Thus a group admits an all-distinct normal coset partition of common index m>1 exactly when m is nonsquarefree. Only the squarefree obstruction is the new answer to the 2010 question.

## Related work

Ginosar 2018, §3, uses a character method for cyclic-group tilings, and Akman–Sissokho 2025 studies Steiner coset partitions and elementary-abelian examples. The Herzog–Schönheim conjecture about different indices and Sun's disjoint cosets conjecture are distinct; no general claim about either. No exact later proof of the squarefree assertion was found in the records checked, without asserting exhaustive priority. See references.

## AI usage declaration and review

OpenAI Dot developed the argument, searched the literature and prepared the note. Independent AI review within Dot passed the source, fibre cancellation, transfer induction and explicit construction; no human or Lean certification is claimed.
