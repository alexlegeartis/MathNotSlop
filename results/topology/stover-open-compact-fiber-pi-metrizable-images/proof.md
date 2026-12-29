# Open compact-fiber images of π-metrizable spaces (2009)

Alexey Kravatskiy

## Result

A Tychonoff space Y is the image of a π-metrizable Tychonoff space under an open continuous surjection with compact fibers if and only if Y has a σ-point-finite π-base. Moreover, when Y is nonempty, such a surjection can be chosen to admit a continuous section and have every fiber homeomorphic to the Cantor space.

Sufficiency for the σ-point-finite condition is the contribution; necessity is exactly Stover's Proposition 2.8. The result is a full intrinsic iff for the class in Problem 2.10, including targets outside his earlier sufficient subclass. The Cantor-fiber and section features are unasked strengthenings of the same proof, not distinct historical questions.

## Proof

A family of subsets is discrete if each point of the ambient space has an open neighborhood meeting at most one member. It is point-finite if each point belongs to only finitely many members. A σ-discrete or σ-point-finite family is the union of countably many families of the indicated kind.

The empty target has the empty domain and is immediate, so assume Y nonempty.

**Necessity (Stover, Proposition 2.8).** Suppose f:X→Y is continuous, open and onto, each f⁻¹(y) is compact, and P=⋃ₙPₙ is a σ-discrete π-base of X. Let Qₙ={f(V):V∈Pₙ}. These are nonempty open sets. By compactness, f⁻¹(y) meets only finitely many members of Pₙ: finitely many of the open neighborhoods witnessing discreteness cover this fiber. Consequently Qₙ is point-finite. Any nonempty open W in Y has a nonempty open preimage and some V∈P contained therein, so f(V)⊂W. Thus ⋃ₙQₙ is a σ-point-finite π-base of Y.

**Sufficiency.** Write a σ-point-finite π-base of Y as ⋃ₙBₙ, where each Bₙ is point-finite. By replacing this sequence with a sequence in which every Bₙ appears infinitely often, assume that every member of the π-base occurs in arbitrarily late Bₙ's. For each n∈ℕ, let Aₙ be the discrete set Bₙ⊔{0ₙ,1ₙ}, two new distinguished labels disjoint from all ordinary labels. For a∈Aₙ, put

Eₙ(a)=Y if a is 0ₙ or 1ₙ, and Eₙ(a)=a if a∈Bₙ.

Every Eₙ(a) is an open subset of Y. Let A=∏ₙ Aₙ with the product topology (a countable product of discrete spaces is metrizable and Tychonoff), and let

X={(y,a)∈Y×A : y∈Eₙ(aₙ) for every n}.

Give X the subspace topology. It is Tychonoff because Y×A is Tychonoff. Define f:X→Y by f(y,a)=y. It is continuous and onto, with continuous section s(y)=(y,(0ₙ)ₙ). (There is no assertion that X is a closed subspace of the full product or that f is a closed map.)

For every y∈Y, the fiber is homeomorphic to

∏ₙ ({0ₙ,1ₙ} ∪ {B∈Bₙ : y∈B}).

All factors are finite discrete nonempty sets by point-finiteness of Bₙ. Their countable product is compact, metrizable and zero-dimensional. Every factor has at least two elements, so no finite-coordinate cylinder is a singleton. The fiber has no isolated points and is homeomorphic to the Cantor space by its standard characterization. This is stronger than the compact-fiber condition.

To see openness, let O⊂Y be open and choose a finite coordinate set F⊂ℕ and labels bₙ∈Aₙ (n∈F). For a basic relatively open set

W=X∩(O×{a∈A : aₙ=bₙ for n∈F}),

we have the exact equality

f(W)= O∩⋂_{n∈F} Eₙ(bₙ).

One inclusion is built into X. For the other, any y in the intersection extends to a member of W by taking all the unspecified labels equal to 0ₙ. The right side is open, including when a specified coordinate is a distinguished label. Basic relatively open sets generate X, so f is open.

It remains to show π-metrizability of X. For each m≥1 and each finite word b=(b₁,…,bₘ)∈∏_{n=1}^m Aₙ, let

C_b={(y,a)∈X : aₙ=bₙ for 1≤n≤m}.

Let Dₘ be the family of all nonempty C_b of length m. They are open and closed in X because the specified coordinates are discrete. Every point belongs to exactly one such cylinder, so Dₘ is a partition into clopen sets, and in particular is discrete in the strong sense (its own cylinder is the required open neighborhood). It is not merely pairwise disjoint.

We prove that ⋃ₘDₘ is a π-base. Let W be any nonempty relatively open set in X. Choose a nonempty basic open subset of W by restricting the Y-coordinate to some open O and specifying finitely many label coordinates F as above. Write O'=O∩⋂_{n∈F}Eₙ(bₙ); this is nonempty by the equality just proved. Choose B from the original π-base with ∅≠B⊂O'. Since repetitions of π-base levels are arbitrarily late, some m>max(F∪{0}) satisfies B∈Bₘ. Define a finite word c of length m by the specified bₙ on F, by cₘ=B, and by cₙ=0ₙ at all other positions. This cylinder is nonempty: for any y∈B extend the word beyond m by the distinguished zero labels. Every (y,a)∈C_c has y∈B⊂O'⊂O and the specified labels on F, so C_c⊂W. Thus every nonempty open subset of X contains a member of a countable union of discrete families. The domain X is π-metrizable.

This proves the characterization. □

## Why the converse is not merely the earlier sufficient theorem

The target need not even have a σ-disjoint π-base. Stover's own dissertation, §1.4 p. 52, expressly gives the Pixley–Roy finite-subset space of ℝ as an example with a point-finite π-base but no σ-disjoint π-base; he uses its uniform base and countable cellularity with nonseparability. A dense open π-metrizable subspace would supply a σ-disjoint π-base in the full space (its open π-base sets stay open, and every nonempty open set meets the subspace), which is impossible in that example. Thus the class characterized above really exceeds the class offered in Theorem 2.9. This example is earlier known, and does not constitute a further new result here.

The original citation of Pixley–Roy in the dissertation is C. Pixley and P. Roy, *Uncompletable Moore spaces*, Proceedings of the Auburn Topology Conference (1969), 75–85. The thesis provides the specific properties used; direct 1969 work not inspected, so cite the accessible thesis for the example.


## Original question and related work

Stover, [*On π-metrizable spaces, their continuous images and products*](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0901/stover.pdf#page=5), Comment. Math. Univ. Carolin. 50(1) (2009), 153–162, Problem 2.10, p.157; [dissertation, Problem 1.2.7](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ohiou1239387555&disposition=inline#page=37). The necessity is his Proposition 2.8, and his earlier sufficient hypothesis is narrower. Ge, [*Mappings in Ponomarev-systems*](https://topology.nipissingu.ca/tp/reprints/v29/tp29111.pdf#page=2), Topology Proceedings 29(1) (2005), 141–153, Theorem 1.1(1), already records compactness for point-finite networks in Ponomarev systems. Our construction retains a separate target coordinate and uses a π-base rather than a local network. Lin and Lin, [*π-Metrizable spaces and strongly π-metrizable spaces*](https://arxiv.org/abs/1302.4192v1), Houston J. Math. 39(1) (2013), Theorem 2.5 and Corollary 2.6, require closedness for image preservation. The present mapping is not asserted closed.

## AI Usage
OpenAI Dot developed the compatible-label construction and prepared the exposition.

## AI Reviewers
A different OpenAI Dot research agent independently checked the original question, full proof, and scoped priority. No formal verification or human review is claimed.
