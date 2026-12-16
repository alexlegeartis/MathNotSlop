# The first-order theory of infinite pseudowords (2001)

Alexey Kravatskiy

Research led by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

The pure first-order theory of the ideal of infinite pseudowords is undecidable in every finite rank at least two and decidable in rank one. Two idempotents represent ordinary word concatenation; a definable condition allows the idempotents to be quantified away.

## Original question

Let \(A\) be a finite alphabet. Its free profinite semigroup \(F\) is the inverse limit of all finite quotients of the ordinary nonempty-word semigroup \(A^+\). The infinite pseudowords are the elements of \(I=F\setminus A^+\). They form an ideal, so \(I\) is a semigroup with the induced concatenation.

> “Is the first-order theory of the semigroup \(A^-=\overline{A^+}\setminus A^+\) decidable?”
>
> [Volkov, Problem 1.1, p. 227](https://www.academia.edu/49660284/Some_open_problems_concerning_relatively_free_and_free_profinite_semigroups), first published online in 2001 and in print in 2002 ([journal record](https://doi.org/10.1007/s002330010101)).

**Theorem.** Let \(A\) be a finite nonempty alphabet, \(F=\widehat{A^+}\) the free profinite semigroup over all finite semigroups, and \(I=F\setminus A^+\) the ideal of infinite pseudowords. Then the ordinary first-order theory of the pure semigroup \(I\), with no distinguished parameters and no topological predicates, is undecidable for \(|A|\ge2\) and decidable for \(|A|=1\). More specifically an effective, parameter-free sentence interpretation reduces the ordinary concatenation theory of \(A^*\) to it. The witness parameter pair is existentially bound after being defined by an exact first-order test.

## Three facts about the full free profinite monoid

Adjoin an isolated identity \(1\) to \(F\), forming \(M=F^1\), the profinite completion of \(A^*\). We use \(M\) only to prove the behavior of pure semigroup formulas, never as their quantifier domain. Denote its finite words by \(A^*\) and its infinite pseudowords by \(I\).

**Finite factor property.** The finite Rees truncation that retains \(A^{\le l}\) and collapses longer words to an absorbing zero is a continuous quotient of \(M\). The fibre over any retained word is clopen and contains that single finite word of the dense \(A^*\); hence it is a singleton. Thus any factor of a finite word is finite, by applying the quotient at its length. In particular \(I\) is a two-sided ideal in \(M\).

**Finite cancellation facts.** For every \(N\ge2\), the length modulo \(N\) homomorphism \(\lambda_N:A^*\to\mathbb Z/N\) extends to \(M\). Hence \(xt=x\) or \(tx=x\) with \(t\in A^*\) forces \(t=1\), for any \(x\in M\): the finite integer \(|t|\) is divisible by every \(N\). Moreover for any fixed \(f\in M\), if \(u f=v f\) for finite \(u,v\), all length moduli force equal lengths \(l\), and the finite monoid with product taking the first \(l\) letters of a concatenation sends these products to \(u,v\), yielding equality. The analogous left assertion uses the last \(l\) letters. The case \(l=0\) is immediate. We do not assume cancellation of arbitrary pseudowords.

**Equidivisibility.** For \(uv=xy\) in \(M\), some \(z\in M\) satisfies
\[
  u z=x,\quad v=z y,\qquad\text{or}\qquad
  x z=u,\quad y=z v .
\]
This follows for the full pseudovariety \(\mathsf S\) from Almeida–Costa, [Publ. Math. Debrecen 90 (2017), 435–453](https://publi.math.unideb.hu/paper/2147/download/10_5486_PMD_2017_7634.pdf), Definition in §1, Theorem 8.3, since \(\mathsf S\) is closed under the finite two-sided Karnofsky–Rhodes expansion; adjoining \(1\) preserves the statement trivially for equations mentioning \(1\). For an elementary proof here, take arbitrarily small clopen neighborhoods of \(u,v,x,y\). Each is the closure of its regular language of finite words, by recognizability of inverse images of finite quotients. The product of the two closures is the closure of the concatenated regular language: the inclusion of the closure follows by compactness of the product of the closures, and the reverse by density and continuity. Since \(uv=xy\), the two product closures intersect. Both are clopen because both concatenations are regular. Their nonempty intersection therefore contains a finite word in both concatenated languages, with finite factorizations in the selected neighborhoods. Ordinary comparison of prefix lengths gives a bridge in one of the two orientations. As the neighborhoods shrink, take a convergent subnet of the bridge and its orientation in the compact space \(M\times\{0,1\}\). The limit equations give the claim. This argument covers equations involving the empty word and uses no cancellation beyond finite words.

## The formulas in the infinite ideal

Use variables \(e,f\) for idempotents in \(I\). Write \(C(e,f)\) for the assertion that they have a common infinite factor:
\[
 C(e,f):\quad
 \exists h,x,y,x',y'\in I,\quad e=xhy,\quad f=x'hy'.
\]
If an infinite \(h\) is a factor of \(e\) in \(M\), say \(e=\alpha h\beta\), then \(e=(e\alpha)h(\beta e)\) with both outside factors in \(I\), since \(e^3=e\) and \(I\lhd M\). The same holds for \(f\). Hence this first-order formula exactly tests common infinite factors in the ambient monoid for idempotents. We will require \(\neg C(e,f)\).

For \(p,q\in I\), define
\[
D_{e,f}(p,q):\quad
   pf=eq\quad\land\quad
   \neg\exists h\in I\;(p=eh\ \land\ q=hf).
\]
Define \(\operatorname{Good}(e,f)\) to mean \(e^2=e,\ f^2=f,\ \neg C(e,f)\), together with
\[
\forall p,q,p',q'\in I,\quad
 \bigl(D_{e,f}(p,q)\land D_{e,f}(p',q')\land p q'=ef\bigr)
 \Longrightarrow
 (p=e\land q=f\land p'=e\land q'=f).
\tag{G}
\]
All of this is literal first-order syntax for the operation on \(I\); no letters, \(\omega\)-powers, empty variables, or finite-word predicates occur in it.

## Exact semantics of the domain and the guards

In this section first assume just that the parameters are idempotents with \(\neg C(e,f)\). Apply equidivisibility to \(p f=e q\). Either \((p,q)=(e w,w f)\) for \(w\in M\) (forward), or \(e=p w,\ f=w q\) for \(w\in M\) (reverse). In the reverse orientation \(w\) is finite, as otherwise \(w\) would be an infinite factor of both parameters. In the forward orientation the second clause of \(D_{e,f}\) rules out infinite \(w\).

Conversely **every finite forward pair is in** \(D_{e,f}\). Suppose both \(e w=e h\) and \(w f=h f\) with \(w\) finite and \(h\) infinite. Equidivisibility at the common initial \(e\) in the first equation yields \(e t=e,\ h=t w\): the alternative \(w=t h\) would make \(h\) a factor of a finite word. In the second equation it yields \(f=t' f,\ h=w t'\), since \(w=h t'\) is impossible. Both \(t,t'\) are infinite; otherwise \(h\) would be finite. From \(t w=w t'\), equidivisibility yields \(t=w k,\ t'=k w\); the other possibility \(t k=w\) is impossible. The bridge \(k\) is infinite, a factor of \(t\) and \(t'\), hence of \(e\) and \(f\), a contradiction.

Every reverse pair is also in \(D_{e,f}\). If \(e=p w,\ f=w q\) and an infinite \(h\) had \(p=e h,\ q=h f\), then \(e=e h w\) and \(f=w h f\), making that same infinite \(h\) a common factor. These arguments show that \(D_{e,f}\) consists exactly of all the finite forward pairs and any finite reverse pairs.

If (G) also holds, no reverse bridge \(w\ne1\) is possible. Such a reverse pair \((p,q)\) and the forward code \((e w,w f)\) both belong to \(D_{e,f}\), and their crossed product \(p(w f)\) equals \(e f\). They cannot both be \((e,f)\): \(e w=e\) is impossible for finite \(w\ne1\) by length modulo \(N\). Thus every \(D_{e,f}\) pair for Good parameters is the forward code of a finite word, including \((e,f)\) for \(1\).

Good parameters exist for \(n=|A|\ge2\). Pick distinct letters \(a,b\) and set \(e=a^\omega,\ f=b^\omega\), the limits of \(a^{k!},b^{k!}\). Finite truncation shows both are infinite, and their images in the content semilattice have disjoint one-letter contents. The content homomorphism is induced by union of letters; every element of \(F\) has nonempty content by density and finiteness. Thus \(e,f\) have no common nonempty factor at all. The only reverse bridge is therefore \(1\). If two forward pairs have crossed product \(e u v f=ef\), applying every \(\lambda_N\) gives \(|u|+|v|=0\), so both are empty. This verifies (G). The specific choices \(a^\omega,b^\omega\) merely prove existence of Good parameters, rather than being predicates in their definition.

## Definable multiplication and elimination of parameters

If \(\neg C(e,f)\), the bracket \(u\mapsto e u f\) is injective on **finite** words. Suppose \(e u f=e v f\). Equidivide at the common initial \(e\) and swap \(u,v\) if necessary to get \(e t=e,\ u f=t v f\). If \(t\) is infinite, equidividing the second equality at \(u\) and \(t\) gives \(t=u k,\ f=k v f\) (the alternative \(t k=u\) is excluded by finiteness). Now \(k\) is infinite and a common factor of \(e\) and \(f\), impossible. Thus \(t\) is finite, and \(e t=e\) forces \(t=1\) by length moduli. Then \(u f=v f\) gives \(u=v\) by the finite cancellation fact above.

For any Good pair define a structure with universe \(D_{e,f}\subseteq I^2\), usual componentwise equality, identity \((e,f)\), and graph of multiplication
\[
 \operatorname{Mult}_{e,f}\bigl((p,q),(p',q'),(p'',q'')\bigr)
   \quad\Longleftrightarrow\quad p q'=p'' f ,
 \qquad (p,q),(p',q'),(p'',q'')\in D_{e,f}.
\]
Under \(u\mapsto (e u,u f)\), both sides of the defining equation become \(e u v f=e w f\). Bracket injectivity gives precisely \(u v=w\). In particular componentwise equality distinguishes all finite words, multiplication is a total function on the interpreted universe, and for **every** allowable parameter pair this structure is isomorphic to \(A^*\). Given any sentence \(\varphi\) in the pure monoid language, form \(\varphi^{e,f}\) effectively by relativizing quantified variables to \(D_{e,f}\), using pairs and the displayed multiplication graph, and interpreting the unit by \((e,f)\). Then
\[
 A^*\models\varphi
 \quad\Longleftrightarrow\quad
 I\models\exists e,f\;[\operatorname{Good}(e,f)\land\varphi^{e,f}].
\]
The right-hand language is the pure semigroup language. There is no inference from the undecidability of an arbitrary expansion by constants.

[Choffrut and Grigorieff, Proposition 5.8](https://www.irif.fr/~seg/_2015FI/Choffrut_Grigorieff_2015_FI_MonoidSubsetsSigmaStar.pdf#page=17) gives the classical computable equivalence between the pure concatenation theory of ordinary words on at least two letters and true arithmetic. Thus true arithmetic many-one reduces to the theory of \(I\). No upper bound on the degree of that theory is asserted.

## Rank one

A finite monogenic semigroup quotient has a finite initial segment and a cycle of period \(p\). An infinite pseudoword lies in the cycle of every such quotient: any earlier value has a singleton finite-word fibre. Conversely the representatives given by compatible exponent residues in every cycle define an infinite pseudoword. Thus the ideal in rank one is \((\widehat{\mathbb Z},+)\). By [Jarden–Lubotzky, Corollary 3.2](https://www.tau.ac.il/~jarden/Articles/paper93.pdf#page=13), this group is elementarily equivalent to \((\mathbb Z,+)\). Its theory and hence its pure-semigroup reduct are decidable by Presburger arithmetic.

## Related Work

[Volkov's Problem 1.2](https://doi.org/10.1007/s002330010101) separately asks about the positive theory of the ambient semigroup. The [companion note](https://mathnotslop.github.io/notes/volkov-positive-profinite-theory/) treats that problem, not the infinite ideal. [Almeida et al., §6.5](https://link.springer.com/article/10.1007/s00233-026-10692-w) distinguish these questions in their 2026 survey. [Marchenkov (1982)](https://www.mathnet.ru/eng/smj6556) and [Zetkina and Durnev (2025)](https://www.mathnet.ru/eng/smj7983) study logical theories of ordinary word semigroups. Here the quantifiers range only over infinite pseudowords, and the elimination of the anchor parameters is essential.

The equidivisibility input is classical; [Almeida, Costa and Goulet-Ouellet (2026)](https://doi.org/10.1007/s00233-026-10663-1) study extensions to finitely generated semigroupoids rather than this first-order theory. The rank-one identification was already explicit in [Almeida and Klíma (2018), pp. 82–83](https://ems.press/content/serial-article-files/44799?nt=1#page=6); the argument is included for completeness. [Block and Miller (2026), Theorem 7.8](https://doi.org/10.1017/jsl.2026.10287) prove the stronger tree-decidability statement for the additive group of profinite integers. Neither unary fact is claimed to be new.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the interpretation and drafted the argument. This proof is not formalized in Lean.

## AI Reviewers

A separate OpenAI Dot review (GPT-6.3 Astra, Max reasoning) checked the two factorization orientations, the guard, bracket injectivity, the parameter-free sentence translation, and the rank-one case.
