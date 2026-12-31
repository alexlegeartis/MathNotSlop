import Encoding
import Mathlib.Logic.Equiv.Fin.Basic

namespace DY
open Finset Function
noncomputable section

/-- Labels are zero-based, so the first spine root is 0. -/
def alphaEdges (s t:ℕ) : Constraints (s*t) := fun a b=>
  if b.val<s then 0<b.val ∧ a.val+1=b.val else a.val+s=b.val

def betaEdges (s t:ℕ) : Constraints (s*t) := fun a b=>
  if b.val%t=0 then 0<b.val ∧ a.val+t=b.val else a.val+1=b.val

theorem alpha_natural (s t:ℕ) (hs:0<s) : Natural (alphaEdges s t) := by
  intro a b h
  unfold alphaEdges at h
  split_ifs at h <;> change a.val<b.val <;> omega
theorem beta_natural (s t:ℕ) (ht:0<t) : Natural (betaEdges s t) := by
  intro a b h
  unfold betaEdges at h
  split_ifs at h <;> change a.val<b.val <;> omega

/-- Tooth i, level j: the comb has consecutive tooth edges and
consecutive spine roots, no other generating constraints. -/
abbrev Coord (s t:ℕ) := Fin s × Fin t

def coordEdge {s t} (a b:Coord s t) : Prop :=
  (a.1=b.1 ∧ a.2.val+1=b.2.val) ∨
    (a.2.val=0 ∧ b.2.val=0 ∧ a.1.val+1=b.1.val)

def alphaLabel (s t:ℕ) : Coord s t ≃ Label (s*t) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm t s)))

def betaLabel (s t:ℕ) : Coord s t ≃ Label (s*t) := finProdFinEquiv

theorem alpha_value {s t} (x:Coord s t) :
    (alphaLabel s t x).val=x.1.val+s*x.2.val := rfl
theorem beta_value {s t} (x:Coord s t) :
    (betaLabel s t x).val=x.2.val+t*x.1.val := rfl

theorem alpha_small_iff {s t} (x:Coord s t) :
    (alphaLabel s t x).val<s ↔ x.2.val=0 := by
  rw [alpha_value]
  constructor
  · intro h
    by_contra hn
    have hh:=Nat.mul_le_mul_left s (Nat.pos_of_ne_zero hn)
    rw [show Nat.succ 0=1 from rfl,mul_one] at hh
    omega
  · intro h
    rw [h,mul_zero,add_zero]
    exact x.1.isLt

theorem beta_remainder {s t} (x:Coord s t) :
    (betaLabel s t x).val%t=x.2.val := by
  rw [beta_value,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt x.2.isLt

theorem alpha_coord_iff {s t} (a b:Coord s t) :
    alphaEdges s t (alphaLabel s t a) (alphaLabel s t b)↔coordEdge a b := by
  unfold alphaEdges coordEdge
  split_ifs with h
  · have hb: b.2.val=0:=(alpha_small_iff b).1 h
    constructor
    · intro he
      have ha:(alphaLabel s t a).val<s:=by omega
      have ha':a.2.val=0:=(alpha_small_iff a).1 ha
      right
      refine ⟨ha',hb,?_⟩
      rw [alpha_value,alpha_value,ha',hb,mul_zero,add_zero,add_zero] at he
      exact he.2
    · rintro (⟨h1,h2⟩ | ⟨h1,h2,h3⟩)
      · omega
      · rw [alpha_value,alpha_value,h1,h2,mul_zero,add_zero,add_zero]
        omega
  · have hb:b.2.val≠0:=fun he=>h ((alpha_small_iff b).2 he)
    have hbp:0<b.2.val:=Nat.pos_of_ne_zero hb
    let pred:Coord s t:= (b.1,⟨b.2.val-1,by have hh:=b.2.isLt; omega⟩)
    have hp:(alphaLabel s t pred).val+s=(alphaLabel s t b).val:=by
      rw [alpha_value,alpha_value]
      change b.1.val+s*(b.2.val-1)+s=b.1.val+s*b.2.val
      have hh:s*(b.2.val-1)+s=s*b.2.val:=by
        rw [←Nat.mul_succ]
        congr 1 <;> omega
      omega
    constructor
    · intro he
      have heq:alphaLabel s t a=alphaLabel s t pred:=Fin.ext (by omega)
      have ha:a=pred:=(alphaLabel s t).injective heq
      rw [ha]
      exact Or.inl ⟨rfl,by change b.2.val-1+1=b.2.val; omega⟩
    · rintro (⟨h1,h2⟩ | ⟨h1,h2,h3⟩)
      · have ha:a=pred:=Prod.ext h1 (Fin.ext (by change a.2.val=b.2.val-1; omega))
        rw [ha]
        exact hp
      · contradiction

theorem beta_coord_iff {s t} (a b:Coord s t) :
    betaEdges s t (betaLabel s t a) (betaLabel s t b)↔coordEdge a b := by
  unfold betaEdges coordEdge
  rw [beta_remainder b]
  split_ifs with hb
  · constructor
    · intro he
      have htooth:0<b.1.val:=by
        have hne:=he.1
        rw [beta_value,hb,zero_add] at hne
        by_contra! h
        have h0:b.1.val=0:=by omega
        simp [h0] at hne
      let pred:Coord s t:=(⟨b.1.val-1,by have hh:=b.1.isLt; omega⟩,b.2)
      have hp:(betaLabel s t pred).val+t=(betaLabel s t b).val:=by
        rw [beta_value,beta_value]
        change b.2.val+t*(b.1.val-1)+t=b.2.val+t*b.1.val
        have hh:t*(b.1.val-1)+t=t*b.1.val:=by
          rw [←Nat.mul_succ]
          congr 1 <;> omega
        omega
      have heq:betaLabel s t a=betaLabel s t pred:=Fin.ext (by omega)
      have ha:a=pred:=(betaLabel s t).injective heq
      rw [ha]
      right
      exact ⟨hb,hb,by change b.1.val-1+1=b.1.val; omega⟩
    · rintro (⟨h1,h2⟩ | ⟨ha,hb',hc⟩)
      · omega
      · rw [beta_value,beta_value,ha,hb',zero_add,zero_add,←Nat.mul_succ]
        have hc':a.1.val.succ=b.1.val:=by omega
        rw [hc']
        have ht:0<t:=by have hh:=b.2.isLt; omega
        have hp:0<b.1.val:=by omega
        exact ⟨Nat.mul_pos ht hp,rfl⟩
  · constructor
    · intro he
      have hbp:0<b.2.val:=Nat.pos_of_ne_zero hb
      let pred:Coord s t:=(b.1,⟨b.2.val-1,by have hh:=b.2.isLt; omega⟩)
      have hp:(betaLabel s t pred).val+1=(betaLabel s t b).val:=by
        rw [beta_value,beta_value]
        change b.2.val-1+t*b.1.val+1=b.2.val+t*b.1.val
        omega
      have heq:betaLabel s t a=betaLabel s t pred:=Fin.ext (by omega)
      have ha:a=pred:=(betaLabel s t).injective heq
      rw [ha]
      exact Or.inl ⟨rfl,by change b.2.val-1+1=b.2.val; omega⟩
    · rintro (⟨h1,h2⟩ | ⟨ha,hb',hc⟩)
      · rw [beta_value,beta_value,h1]
        omega
      · contradiction

/-- All smaller spine labels precede any spine label in an alpha
comb extension. -/
theorem alpha_spine_before {s t} (p:Perm (s*t)) (h:Respects (alphaEdges s t) p)
    (a b:Label (s*t)) (hab:a<b) (hb:b.val<s) : p a<p b := by
  let c:Label (s*t):=⟨b.val-1,by have hh:=b.isLt; omega⟩
  have hc:c.val+1=b.val:=by change b.val-1+1=b.val; change a.val<b.val at hab; omega
  have hcb:c<b:=by change c.val<b.val; omega
  have hedge:alphaEdges s t c b:=by
    simp [alphaEdges,hb,hc]
    change a.val<b.val at hab
    omega
  by_cases ha:a=c
  · rw [ha]; exact h c b hedge
  · have hac:a<c:=by
      change a.val<c.val
      have hn:a.val≠c.val:=fun he=>ha (Fin.ext he)
      change a.val<b.val at hab
      omega
    exact (alpha_spine_before p h a c hac (by omega)).trans (h c b hedge)
termination_by b.val
decreasing_by exact hcb

theorem alpha_tail {s t} (p:GoodPerm (alphaEdges s t)) :
    ∀w∈excedanceValues p.val,s≤w.val := by
  intro w hw
  by_contra! hlt
  obtain ⟨a,ha,hpos⟩:=(mem_excedance p.val w).1 hw
  exact (not_lt_of_gt hpos) (alpha_spine_before p.val p.prop.2 a w ha hlt)

end
end DY
