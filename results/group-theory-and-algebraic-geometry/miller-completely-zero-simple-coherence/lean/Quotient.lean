import Acts

namespace Miller
universe u v w
variable {M : Type u} [Monoid M] {A : Type v} {B : Type w}
variable [RAct M A] [RAct M B]

theorem gen_mono {R S : Set (A×A)} (hRS : R⊆S) {a b : A}
    (h : Gen (M:=M) R a b) : Gen (M:=M) S a b :=
  gen_map h id (by intro a m; rfl) (fun _ _ hp=>gen_rel (hRS hp))

/-- Quotient of a finitely presented act by a finitely generated
congruence, using an explicit arbitrary choice of free lifts.
No equivariance of the section is assumed. -/
theorem fp_quotient (hA : FP M A) {R : Set (A×A)} {g : A→B}
    (hg : PresentedBy (M:=M) R g) : FP M B := by
  classical
  obtain ⟨k,X,f,hf⟩ := hA
  choose s hs using hf.2.2.1
  let T : Set ((Fin k×M)×(Fin k×M)) := X ∪ (fun p : A×A=>(s p.1,s p.2)) '' R
  have hT : T.Finite := hf.1.union (hg.1.image _)
  let p := g∘f
  have hp := hom_comp hf.2.1 hg.2.1
  have hpSurj := hg.2.2.1.comp hf.2.2.1
  have old {x y : Fin k×M} (he : f x=f y) : Gen (M:=M) T x y :=
    gen_mono (Set.subset_union_left) ((hf.2.2.2 x y).mp he)
  have link (a : A) (t : M) : Gen (M:=M) T (s (a⋆t)) (s a⋆t) :=
    old (by rw [hs,hf.2.1,hs])
  have liftGen {a b : A} (h : Gen (M:=M) R a b) : Gen (M:=M) T (s a) (s b) := by
    induction h with
    | rel a b h =>
        obtain ⟨x,y,t,hr,rfl,rfl⟩ := h
        have hgen : Gen (M:=M) T (s x) (s y) :=
          gen_rel (Or.inr ⟨(x,y),hr,rfl⟩)
        exact gen_trans (link x t) (gen_trans (gen_act hgen t) (gen_symm (link y t)))
    | refl a => exact gen_refl _ _
    | symm a b _ ih => exact gen_symm ih
    | trans a b c _ _ ih ih' => exact gen_trans ih ih'
  refine ⟨k,T,p,hT,hp,hpSurj,?_⟩
  intro x y
  constructor
  · intro he
    have H := liftGen ((hg.2.2.2 (f x) (f y)).mp he)
    exact gen_trans (old (hs (f x)).symm) (gen_trans H (old (hs (f y))))
  · intro he
    apply gen_sound he p hp
    intro x y hxy
    rcases hxy with hh|hh
    · exact congrArg g ((hf.2.2.2 x y).mpr (gen_rel hh))
    · obtain ⟨⟨a,b⟩,hab,heq⟩ := hh
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp heq
      change g (f (s a))=g (f (s b))
      rw [hs,hs]
      exact (hg.2.2.2 a b).mpr (gen_rel hab)

end Miller
