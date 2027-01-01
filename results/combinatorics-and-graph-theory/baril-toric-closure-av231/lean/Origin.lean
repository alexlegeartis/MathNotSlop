import Encode
open Set
namespace Toric
noncomputable section

theorem avoid_pull {α β : Type*} {P : Two α} {Q : Two β} {f : α → β}
    (h : Emb P Q f) (hQ : Avoid231 Q) : Avoid231 P := by
  intro a b c hab hbc hca hval
  exact hQ (f a) (f b) (f c) ((h.2.1 ..).mp hab) ((h.2.1 ..).mp hbc)
    ((h.2.2 ..).mp hca) ((h.2.2 ..).mp hval)

theorem torus_finite_iff {α : Type*} [Fintype α] (P : Two α) :
    canon P∈Torus Av231 ↔ ∃ bx byy : α → Bool,
      Initial P.x bx ∧ Initial P.y byy ∧ Avoid231 (P.cut bx byy) := by
  rw [torus_iff_inverted]
  let e := Fintype.equivFin α
  constructor
  · rintro ⟨bx,byy,hx,hy,hC⟩
    refine ⟨bx∘e,byy∘e,?_,?_,?_⟩
    · exact fun a b hab hb => hx _ _ ((canon_emb_rev P).2.1 .. |>.mp hab) hb
    · exact fun a b hab hb => hy _ _ ((canon_emb_rev P).2.2 .. |>.mp hab) hb
    · exact avoid_pull (cut_emb (canon_emb_rev P) (fun _ => rfl) (fun _ => rfl)) hC
  · rintro ⟨bx,byy,hx,hy,hP⟩
    refine ⟨bx∘e.symm,byy∘e.symm,?_,?_,?_⟩
    · exact fun a b hab hb => hx _ _ ((canon_emb P).2.1 .. |>.mp hab) hb
    · exact fun a b hab hb => hy _ _ ((canon_emb P).2.2 .. |>.mp hab) hb
    · exact avoid_pull (cut_emb (canon_emb P) (fun _ => rfl) (fun _ => rfl)) hP

def SO.rev {α : Type*} (o : SO α) : SO α :=
  ⟨fun a b => o.rel b a,o.irrefl,fun h1 h2 => o.trans h2 h1,fun h => (o.total h).symm⟩

def originBits {α : Type*} (o : SO α) (a : Option α) : α → Bool :=
  match a with
  | none => fun _ => false
  | some a => fun x => @decide (o.rel x a) (Classical.propDecidable _)

theorem origin_initial {α : Type*} (o : SO α) (a : Option α) : Initial o (originBits o a) := by
  classical
  cases a with
  | none => exact initial_false _
  | some a =>
    intro i j hi hj
    change decide (o.rel j a)=true at hj
    have hh : o.rel j a := of_decide_eq_true hj
    change decide (o.rel i a)=true
    exact decide_eq_true (o.trans hi hh)

theorem cut_true {α : Type*} (o : SO α) : SO.cut o (fun _ => true)=o := by
  apply SO.ext_rel
  intro a b
  simp [SO.cut,CutRel]

theorem origin_rep {α : Type*} [Fintype α] (o : SO α) (b : α → Bool)
    (hb : Initial o b) : ∃ a : Option α, o.cut (originBits o a)=o.cut b := by
  classical
  by_cases h : ∃ a, b a=false
  · let S := Finset.univ.filter (fun a => b a=false)
    have hS : S.Nonempty := by
      obtain ⟨a,ha⟩ := h
      exact ⟨a,by simp [S,ha]⟩
    obtain ⟨a,ha,hmin⟩ := o.rev.max_finset S hS
    have ha' : b a=false := (Finset.mem_filter.mp ha).2
    have he (v : α) : b v=true ↔ o.rel v a := by
      constructor
      · intro hv
        have hn : v≠a := fun he => by subst v; simp_all
        rcases o.total hn with hh|hh
        · exact hh
        · have hh' := hb a v hh hv
          simp_all
      · intro hv
        by_contra hn
        have hv' : b v=false := by cases h : b v <;> simp_all
        have hne := o.ne hv
        have hh : o.rel a v := hmin v (by simp [S,hv']) hne
        exact o.asymm hv hh
    refine ⟨some a,?_⟩
    have hh : originBits o (some a)=b := by
      funext v
      change decide (o.rel v a)=b v
      cases h' : b v
      · exact decide_eq_false (fun h => by have h'' := (he v).2 h; simp_all)
      · exact decide_eq_true ((he v).1 h')
    rw [hh]
  · have hh : b=(fun _ => true) := by
      funext a
      cases ha : b a <;> simp_all
    refine ⟨none,?_⟩
    rw [hh,cut_true]
    exact cut_false o

/-- Membership test by choosing zero or one origin in each coordinate. -/
theorem torus_origins {α : Type*} [Fintype α] (P : Two α) :
    canon P∈Torus Av231 ↔ ∃ ox oy : Option α,
      Avoid231 (P.cut (originBits P.x ox) (originBits P.y oy)) := by
  rw [torus_finite_iff]
  constructor
  · rintro ⟨bx,byy,hx,hy,hA⟩
    obtain ⟨ox,hox⟩ := origin_rep P.x bx hx
    obtain ⟨oy,hoy⟩ := origin_rep P.y byy hy
    refine ⟨ox,oy,?_⟩
    simpa [Two.cut,hox,hoy] using hA
  · rintro ⟨ox,oy,h⟩
    exact ⟨_,_,origin_initial P.x ox,origin_initial P.y oy,h⟩

end
end Toric
