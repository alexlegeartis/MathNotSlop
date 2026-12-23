# Original question

A nonempty finite word $c$ *covers* a right-infinite word when all its positions lie in occurrences of $c$. A word is quasiperiodic if it has such a cover. A non-erasing morphism $f$ is weakly quasiperiodic on infinite words if a nonquasiperiodic word has a quasiperiodic image. In (Levé and Richomme 2013, sec. 6, immediately before Lemma 6.5), Levé and Richomme conjectured that such a witness can always be chosen ultimately periodic: $uv^\omega$ with both $u,v$ nonempty.



**Theorem 1**. *Let $L$ be a language recognized by an $N$-state nondeterministic Büchi automaton. The following are equivalent:*

1.  *$L$ contains a nonquasiperiodic word.*

2.  *$L$ contains a nonquasiperiodic $uv^\omega$ with $1\le |v|\le N$ and $u\ne\varepsilon$.*

3.  *$L$ contains a word with no cover of length at most $2N-1$.*

*It is decidable whether $L$ consists of quasiperiodic words.*





*Proof.* A failure of a fixed cover $c$ has a finite witness. If position $j$ is uncovered, an occurrence covering it would start between $\max(0,j-|c|+1)$ and $j$, counting positions from zero. The prefix through position $j+|c|-1$ excludes all those starts. In particular a cover must occur at position zero, and finitely many failed covers can be excluded by one prefix.

Next consider an ultimately periodic word $uv^\omega$ with $|v|=p$. Any cover $c$ must occur arbitrarily far into the periodic tail. If $|c|<p$, it is already short. Otherwise write $|c|=kp+r$, $k\ge1$, $0\le r<p$. Because $c$ occurs in the tail, it has period $p$. Its prefix of length $p+r$ covers $c$: the copies start at $0,p,\ldots,(k-1)p$, and the last one ends exactly at the end of $c$. Substituting these shorter copies in all occurrences of $c$ shows that the prefix also covers $uv^\omega$. Its length is at most $2p-1$.

Now suppose (3) and choose an accepting run on a witness. Keep a prefix already excluding every cover of length at most $2N-1$. Extend this run to a later occurrence of an accepting state visited infinitely often. There is a nonempty closed walk through that state in the original automaton. A shortest such walk is a simple cycle and has length at most $N$. Continuing along it forever gives an accepted $uv^\omega$ with the same rejecting prefix for short covers. Any cover of $uv^\omega$ would shorten to length at most $2N-1$, a contradiction. This proves (2); the other implications are immediate.

To decide (3), make a product of the Büchi automaton with cover testers for each nonempty candidate $c$ of length at most $2N-1$. For completeness, the tester for a word of length $m$ first requires prefix $c$. It then uses the standard prefix matcher, tracking the longest proper prefix of $c$ which is a suffix of the text read so far, to detect all new occurrences. It stores the number of characters since the most recent completed occurrence. A new completion resets this count; if $m$ new characters pass without a completion, it enters a rejecting sink. This is equivalent to requiring successive occurrence starts at distance at most $m$. The tester has at most $m+m^2+1$ states. Condition (3) holds precisely when the product can reach a configuration where all testers have entered their rejecting sinks and the original automaton still has an accepting continuation. Both checks are finite graph searches. ◻



The tail-only shortening bound is sharp. For $p\ge2$ take $v=a_1\cdots a_p$ with distinct letters, $c=v a_1\cdots a_{p-1}$, and $w=cv^\omega$. The word $c$ covers $w$. A shorter cover would have length at least $p$, since it must contain all the letters of the tail. It would have no second occurrence before position $2p-1$: the only possible earlier start on $a_1$ is position $p$, where the $p$th letter of the occurrence is $a_1$ instead of $a_p$. Thus the shortest cover has length $2p-1$.



**Corollary 1**. *Let $f$ be a non-erasing morphism and let $q$ be a prescribed word of length $m\ge1$. If a nonquasiperiodic $x$ has image covered by $q$, then there is such an $x=uv^\omega$ with $1\le |v|\le m^2+m+1$ and $u\ne\varepsilon$. For given $f,q$, existence of a witness is decidable.*





*Proof.* On reading a source letter $a$, feed the block $f(a)$ through the $q$-tester. Since $f$ is non-erasing, an infinite input produces infinitely many output symbols. The $q$-tester avoids its rejecting sink exactly when the image is covered by $q$. Declaring each nonsink state accepting gives a Büchi automaton of at most $m^2+m+1$ states for this preimage. Apply Theorem <a href="#thm" data-reference-type="ref" data-reference="thm">1</a>. In particular, take $q$ to be any cover of the image of a weak-quasiperiodicity witness to obtain the original conclusion. ◻



# Related work and scope

Levé and Richomme (Levé and Richomme 2013, Lemma 5.2) bound the shortest cover for a particular periodic-tail construction in their proof for strongly quasiperiodic morphisms, and (Levé and Richomme 2013, Definition 5.3 and Lemma 5.4) already give fixed-cover preimage automata. Their Lemma 6.5 gives an ultimately periodic witness under a restriction on image lengths. Staiger (Staiger 2017, sec. 3) studies finite overlap generators for fixed-cover languages. The new step is the simultaneous exclusion of short covers in an arbitrary Büchi language, before taking an accepting periodic continuation. Corollary <a href="#corr" data-reference-type="ref" data-reference="corr">1</a> does not decide weak quasiperiodicity with an unknown output cover, and does not address the separate fixed-point questions in Section 7 of (Levé and Richomme 2013).

# AI Usage

OpenAI research agents combined finite cover-failure certificates with accepting cycles, established the state-dependent cover bound, and applied it to the fixed-cover preimage of a morphism.

# AI Reviewers

A separate OpenAI research agent checked the original conjecture and the proof, including cover shortening through the end of a word, preservation of a failure prefix and Büchi acceptance, and the prescribed-cover decision.





Levé, Florence, and Gwénaël Richomme. 2013. “On Quasiperiodic Morphisms.” In *Combinatorics on Words, WORDS 2013*, 8079:181–92. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-642-40579-2_20>.





Staiger, Ludwig. 2017. “Quasiperiods of Infinite Words.” CDMTCS-509. Centre for Discrete Mathematics; Theoretical Computer Science. <https://www.cs.auckland.ac.nz/research/groups/CDMTCS/researchreports/view-publication.php?selected-id=776>.




