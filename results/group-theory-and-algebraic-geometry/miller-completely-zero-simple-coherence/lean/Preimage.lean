import Normalize
import Mathlib.Data.Fintype.Prod

namespace Miller
universe u v w
variable {M : Type u} [Monoid M] {B : Type v} [RAct M B]
variable {n : ℕ} (F : Comp M n) (π : F→B) (U : Set B)
variable (hπ : Hom (M:=M) π) (hU : Closed (M:=M) U)

def preimageComp : Comp M n where
  carrier := {x | ∃ y : F,y.val=x ∧ π y∈U}
  closed := by
    rintro a ⟨y,rfl,hy⟩ m
    exact ⟨y⋆m,rfl,by rw [hπ]; exact hU _ hy m⟩

abbrev Pull := preimageComp F π U hπ hU

noncomputable def incl (x : Pull F π U hπ hU) : F :=
  ⟨x.val,by obtain ⟨y,hy,_⟩ := x.property; rw [←hy]; exact y.property⟩

theorem incl_hom : Hom (M:=M) (incl F π U hπ hU) := by
  intro x m; rfl

theorem incl_injective : Function.Injective (incl F π U hπ hU) := by
  intro x y he
  exact Subtype.ext (congrArg (fun z : F=>z.val) he)

theorem incl_mem (x : Pull F π U hπ hU) : π (incl F π U hπ hU x)∈U := by
  obtain ⟨y,hy,hyU⟩ := x.property
  have he : incl F π U hπ hU x=y := Subtype.ext hy.symm
  rwa [he]

def toPull (x : F) (hx : π x∈U) : Pull F π U hπ hU :=
  ⟨x.val,⟨x,rfl,hx⟩⟩

@[simp] theorem incl_toPull (x : F) (hx : π x∈U) :
    incl F π U hπ hU (toPull F π U hπ hU x hx)=x := rfl

@[simp] theorem toPull_incl (x : Pull F π U hπ hU) :
    toPull F π U hπ hU (incl F π U hπ hU x) (incl_mem F π U hπ hU x)=x := rfl

variable {F π U hπ hU}

theorem finite_generators_fg {A : Type w} [RAct M A] (T : Set A)
    (hT : T.Finite) (h : ∀ a : A, ∃ t∈T,∃ m : M,t⋆m=a) :
    FGenerated M A := by
  classical
  let := hT.fintype
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T,fun i=>(e.symm i).val,?_⟩
  intro a
  obtain ⟨t,ht,m,hm⟩ := h a
  exact ⟨e ⟨t,ht⟩,m,by simpa using hm⟩

theorem finite_special (S : Shape M) (F : Comp M n) :
    {x : F | value x=1 ∨ value x=S.zero}.Finite := by
  let D : Set (Fin n×M) := Set.range (fun p : Fin n×Bool=>
    (p.1,if p.2 then (1:M) else S.zero))
  have hd : D.Finite := Set.finite_range _
  apply (hd.preimage (f:=fun x : F=>x.val) Subtype.val_injective.injOn).subset
  intro x hx
  rcases hx with h|h
  · exact ⟨(idx x,true),Prod.ext rfl (by simpa [value] using h.symm)⟩
  · exact ⟨(idx x,false),Prod.ext rfl (by simpa [value] using h.symm)⟩

theorem gen_singleton {R : Set (F×F)} (u v : F) (h : Gen (M:=M) R u v)
    (hn : ¬∃ z : F,z≠u ∧ (Edge (M:=M) R u z ∨ Edge (M:=M) R z u)) :
    u=v := by
  have H := gen_preserves h (fun x=>x=u) (by
    intro a b he
    constructor
    · intro ha
      subst a
      by_contra hb
      exact hn ⟨b,hb,Or.inl he⟩
    · intro hb
      subst b
      by_contra ha
      exact hn ⟨a,ha,Or.inr he⟩)
  exact (H.mp rfl).symm

/-- Finite generators for the saturated preimage: finite chosen generator
lifts, endpoints inside the preimage, and the finitely many special
(top/zero) points. No assumption of finitely many rows in M. -/
theorem preimage_fg (S : Shape M) {R : Set (F×F)} (h : PresentedBy (M:=M) R π)
    (hn : Normalized S R)
    (hUgen : @FGenerated M _ U (subAct U hU)) :
    FGenerated M (Pull F π U hπ hU) := by
  classical
  obtain ⟨k,g,hg⟩ := hUgen
  choose f hf using fun i : Fin k => h.2.2.1 (g i).val
  let T : Set F := Set.range f ∪ (Prod.fst '' R ∪ Prod.snd '' R) ∪
    {x : F | value x=1 ∨ value x=S.zero}
  have hT : T.Finite :=
    ((Set.finite_range f).union ((h.1.image Prod.fst).union (h.1.image Prod.snd))).union
      (finite_special S F)
  let inc := incl F π U hπ hU
  let T' : Set (Pull F π U hπ hU) := inc ⁻¹' T
  have hT' : T'.Finite := hT.preimage (incl_injective F π U hπ hU).injOn
  apply finite_generators_fg T' hT'
  intro u
  let x := inc u
  have hxU : π x∈U := incl_mem F π U hπ hU u
  have hcover : ∃ a : F,a∈T ∧ π a∈U ∧ ∃ t : M,a⋆t=x := by
    by_cases hsp : value x=1 ∨ value x=S.zero
    · exact ⟨x,Or.inr hsp,hxU,1,act_one _⟩
    · have hnotzero : value x≠S.zero := fun hh=>hsp (Or.inr hh)
      by_cases hinc : ∃ z : F,z≠x ∧ (Edge (M:=M) R x z ∨ Edge (M:=M) R z x)
      · obtain ⟨z,hz,he|he⟩ := hinc
        · obtain ⟨a,b,t,hr,ha,hb⟩ := he
          have hab : a≠b := by intro H; exact hz (hb.trans (by rw [H] at ha; exact ha.symm))
          have hna := (hn a b hr hab).1
          have hnz : value a*t≠S.zero := by
            rwa [ha,value_act] at hnotzero
          obtain ⟨c,hc⟩ := S.reverse (value a) t hna hnz
          have hret : x⋆c=a := comp_ext (by rw [ha]; simp) (by rw [ha,value_act,value_act]; exact hc)
          have haU : π a∈U := by rw [← hret,hπ]; exact hU _ hxU c
          exact ⟨a,Or.inl (Or.inr (Or.inl ⟨(a,b),hr,rfl⟩)),haU,t,ha.symm⟩
        · obtain ⟨a,b,t,hr,ha,hb⟩ := he
          have hab : a≠b := by intro H; apply hz; rw [ha,hb,H]
          have hnb := (hn a b hr hab).2
          have hnz : value b*t≠S.zero := by
            rwa [hb,value_act] at hnotzero
          obtain ⟨c,hc⟩ := S.reverse (value b) t hnb hnz
          have hret : x⋆c=b := comp_ext (by rw [hb]; simp) (by rw [hb,value_act,value_act]; exact hc)
          have hbU : π b∈U := by rw [← hret,hπ]; exact hU _ hxU c
          exact ⟨b,Or.inl (Or.inr (Or.inr ⟨(a,b),hr,rfl⟩)),hbU,t,hb.symm⟩
      · obtain ⟨i,t,ht⟩ := hg ⟨π x,hxU⟩
        have he : π (f i⋆t)=π x := by
          rw [hπ,hf]
          exact congrArg Subtype.val ht
        have H := gen_singleton x (f i⋆t) ((h.2.2.2 _ _).mp he.symm) hinc
        exact ⟨f i,Or.inl (Or.inl ⟨i,rfl⟩),by rw [hf]; exact (g i).property,t,H.symm⟩
  obtain ⟨a,ha,haU,t,ht⟩ := hcover
  let v := toPull F π U hπ hU a haU
  refine ⟨v,?_,t,?_⟩
  · change inc v∈T
    simpa [inc,v] using ha
  · apply incl_injective F π U hπ hU
    rw [incl_hom,incl_toPull]
    exact ht

end Miller
