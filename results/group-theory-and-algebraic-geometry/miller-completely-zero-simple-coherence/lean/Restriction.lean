import Preimage
import FinitePresent
import Quotient

namespace Miller
universe u v
variable {M : Type u} [Monoid M] {B : Type v} [RAct M B]
variable {n : ℕ} {F : Comp M n} {π : F→B} {U : Set B}
variable {hπ : Hom (M:=M) π} {hU : Closed (M:=M) U}
local notation "P" => Pull F π U hπ hU
local notation "J" => incl F π U hπ hU
local notation "L" => toPull F π U hπ hU

noncomputable def target (x : P) : U :=
  ⟨π (J x),incl_mem F π U hπ hU x⟩

theorem target_hom :
    @Hom M _ P U (compAct _) (subAct U hU) (@target M _ B _ n F π U hπ hU) := by
  intro x m
  apply Subtype.ext
  change π (J (x⋆m))=π (J x)⋆m
  rw [incl_hom,hπ]

theorem target_surj (h : Function.Surjective π) :
    Function.Surjective (@target M _ B _ n F π U hπ hU) := by
  intro a
  obtain ⟨x,hx⟩ := h a.val
  have hxU : π x∈U := hx.symm ▸ a.property
  exact ⟨L x hxU,Subtype.ext hx⟩

def restricted (S : Shape M) (R : Set (F×F)) : Set (P×P) :=
  (fun p : P×P=>(J p.1,J p.2)) ⁻¹' R ∪
  {p | value p.1=S.zero ∧ value p.2=S.zero ∧ π (J p.1)=π (J p.2)}

theorem restricted_finite (S : Shape M) (R : Set (F×F)) (hR : R.Finite) :
    (@restricted M _ B _ n F π U hπ hU S R).Finite := by
  classical
  apply Set.Finite.union
  · have hinj : Function.Injective (fun p : P×P=>(J p.1,J p.2)) := by
      intro a b he
      exact Prod.ext (incl_injective F π U hπ hU (congrArg Prod.fst he))
        (incl_injective F π U hπ hU (congrArg Prod.snd he))
    exact hR.preimage hinj.injOn
  · let Z : Set P := {p | value p=S.zero}
    have hZ : Z.Finite := (finite_special S (preimageComp F π U hπ hU)).subset
      (fun p hp=>Or.inr hp)
    let := hZ.fintype
    let D : Set (P×P) := Set.range (fun p : Z×Z => (p.1.val,p.2.val))
    have hD : D.Finite := Set.finite_range _
    exact hD.subset (fun p hp=>⟨(⟨p.1,hp.1⟩,⟨p.2,hp.2.1⟩),rfl⟩)

theorem lift_act (a : F) (ha : π a∈U) (t : M) (hat : π (a⋆t)∈U) :
    (L a ha)⋆t=L (a⋆t) hat := rfl

theorem chain_restrict (S : Shape M) {R : Set (F×F)}
    (h : PresentedBy (M:=M) R π) (hn : Normalized S R)
    {x y : F} (hxy : Gen (M:=M) R x y) :
    ∀ hx : π x∈U,∀ hy : π y∈U,
      Gen (M:=M) (@restricted M _ B _ n F π U hπ hU S R) (L x hx) (L y hy) := by
  induction hxy with
  | rel x y hr =>
      intro hx hy
      obtain ⟨a,b,t,hab,rfl,rfl⟩ := hr
      have he := (h.2.2.2 a b).mpr (gen_rel hab)
      by_cases htriv : a=b
      · subst b
        exact gen_refl _ _
      · by_cases ha : π a∈U
        · have hb : π b∈U := he ▸ ha
          have hr : Gen (M:=M) (@restricted M _ B _ n F π U hπ hU S R)
              (L a ha) (L b hb) := gen_rel (Or.inl (by simpa using hab))
          have H := gen_act hr t
          rw [lift_act a ha t hx,lift_act b hb t hy] at H
          exact H
        · have hb : π b∉U := fun H=>ha (he.symm ▸ H)
          obtain ⟨hna,hnb⟩ := hn a b hab htriv
          have zzero (v : F) (hv : ¬top S v) (hvU : π v∉U)
              (ht : π (v⋆t)∈U) : value (v⋆t)=S.zero := by
            by_contra hh
            obtain ⟨c,hc⟩ := S.reverse (value v) t hv (by simpa using hh)
            have H : (v⋆t)⋆c=v :=
              comp_ext (by simp) (by simp only [value_act]; exact hc)
            exact hvU (by rw [←H,hπ]; exact hU _ ht c)
          have za := zzero a hna ha hx
          have zb := zzero b hnb hb hy
          have H : π (a⋆t)=π (b⋆t) := by rw [hπ,hπ,he]
          exact gen_rel (Or.inr ⟨za,zb,by simpa using H⟩)
  | refl x => intro hx hy; exact gen_refl _ _
  | symm x y _ ih => intro hx hy; exact gen_symm (ih hy hx)
  | trans x y z hxy hyz ih₁ ih₂ =>
      intro hx hz
      have hEq := (h.2.2.2 x y).mpr hxy
      have hy : π y∈U := hEq ▸ hx
      exact gen_trans (ih₁ hx hy) (ih₂ hy hz)

theorem presented_restriction (S : Shape M) {R : Set (F×F)}
    (h : PresentedBy (M:=M) R π) (hn : Normalized S R) :
    @PresentedBy M _ P U (compAct _) (subAct U hU)
      (@restricted M _ B _ n F π U hπ hU S R) (@target M _ B _ n F π U hπ hU) := by
  let : RAct M U := subAct U hU
  refine ⟨restricted_finite S R h.1,target_hom,target_surj h.2.2.1,?_⟩
  intro x y
  constructor
  · intro he
    have hπeq : π (J x)=π (J y) := congrArg (fun z : U => z.val) he
    have H := chain_restrict (hπ:=hπ) (hU:=hU) S h hn ((h.2.2.2 _ _).mp hπeq)
      (incl_mem F π U hπ hU x) (incl_mem F π U hπ hU y)
    simpa using H
  · intro hg
    apply gen_sound hg target target_hom
    intro a b hab
    apply Subtype.ext
    rcases hab with hab|hab
    · exact (h.2.2.2 _ _).mpr (gen_rel hab)
    · exact hab.2.2

theorem right_coherent_shape (S : Shape M) : RightCoherent.{u,v} M := by
  intro A _ hA V hV hVg
  obtain ⟨k,F0,R0,φ,h,hn⟩ := normalize S hA
  let P0 := preimageComp F0 φ V h.2.1 hV
  have hg : FGenerated M P0 := preimage_fg S h hn hVg
  have hP : FP M P0 := fp_comp_of_fg S P0 hg
  let : RAct M V := subAct V hV
  exact fp_quotient hP (presented_restriction S h hn)

end Miller
