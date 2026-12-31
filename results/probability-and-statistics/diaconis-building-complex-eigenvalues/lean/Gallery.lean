import Flags

namespace DB
open Finset Function Set
noncomputable section

/-- Two chamber flags differ in exactly one coordinate. -/
def Adj (i j:State) : Prop :=
  let f:=flag i; let g:=flag j
  (f.l≠g.l ∧ f.p=g.p ∧ f.h=g.h) ∨
  (f.l=g.l ∧ f.p≠g.p ∧ f.h=g.h) ∨
  (f.l=g.l ∧ f.p=g.p ∧ f.h≠g.h)

instance (i j:State) : Decidable (Adj i j) := by
  unfold Adj
  infer_instance

def residue (c:Choice) (i:State) : Prop :=
  (flag i).l=selected c ∨ (flag i).p=selected c ∨ (flag i).h=selected c

instance (c:Choice) (i:State) : Decidable (residue c i) :=
  inferInstanceAs (Decidable ((flag i).l=selected c ∨ (flag i).p=selected c ∨ (flag i).h=selected c))

def AdjActual (f g:ActualFlag) : Prop :=
  (f.L≠g.L ∧ f.P=g.P ∧ f.H=g.H) ∨
  (f.L=g.L ∧ f.P≠g.P ∧ f.H=g.H) ∨
  (f.L=g.L ∧ f.P=g.P ∧ f.H≠g.H)

theorem moduleMask_inj : Injective moduleMask := by
  intro U W he
  ext x
  obtain ⟨a,rfl⟩:=decode_surj x
  rw [←moduleMask_mem,he,moduleMask_mem]

theorem adj_actual (i j:State) : Adj i j ↔ AdjActual (actualFlag i) (actualFlag j) := by
  have hL:(flag i).l=(flag j).l ↔ (actualFlag i).L=(actualFlag j).L:=by
    rw [←actual_L_mask,←actual_L_mask]
    exact moduleMask_inj.eq_iff
  have hP:(flag i).p=(flag j).p ↔ (actualFlag i).P=(actualFlag j).P:=by
    rw [←actual_P_mask,←actual_P_mask]
    exact moduleMask_inj.eq_iff
  have hH:(flag i).h=(flag j).h ↔ (actualFlag i).H=(actualFlag j).H:=by
    rw [←actual_H_mask,←actual_H_mask]
    exact moduleMask_inj.eq_iff
  dsimp [Adj,AdjActual]
  rw [hL,hP,hH]

/-- Gallery paths of exactly k neighboring chamber steps. -/
inductive Gallery {α:Type} (adj:α→α→Prop) : α→α→Nat→Prop
  | nil (x:α) : Gallery adj x x 0
  | cons {x y z:α} {k:Nat} : adj x y→Gallery adj y z k→Gallery adj x z (k+1)

def IsNearest {α:Type} (adj:α→α→Prop) (R:α→Prop) (p:α→α) : Prop :=
  ∀ x, R (p x) ∧ ∃ k:Nat, Gallery adj x (p x) k ∧
    (∀ y t, R y→Gallery adj x y t→k≤t) ∧
    (∀ y, R y→Gallery adj x y k→y=p x)

theorem nearest_unique {α:Type} {adj:α→α→Prop} {R:α→Prop} {p q:α→α}
    (hp:IsNearest adj R p) (hq:IsNearest adj R q) : p=q := by
  funext x
  obtain ⟨hpR,k,hpk,hpmin,hpu⟩:=hp x
  obtain ⟨hqR,t,hqt,hqmin,hqu⟩:=hq x
  have he:k=t:=le_antisymm (hpmin _ _ hqR hqt) (hqmin _ _ hpR hpk)
  exact (hpu _ hqR (he.symm▸hqt)).symm

/-- Any gallery gives a lower bound from a one-Lipschitz distance
certificate. -/
theorem gallery_lower {α:Type} {adj:α→α→Prop} {d:α→Nat}
    (h:∀ x y,adj x y→d x≤d y+1) {x y:α} {k:Nat}
    (g:Gallery adj x y k) : d x≤d y+k := by
  induction g with
  | nil => simp
  | cons hxy _ ih => have hh:=h _ _ hxy; omega

/-- When the lower bound is attained, all edges must descend by one;
hence a projection label that propagates along descending edges
does not change anywhere on the shortest gallery. -/
theorem gallery_label {α:Type} {adj:α→α→Prop} {d:α→Nat} {p:α→α}
    (h:∀ x y,adj x y→d x≤d y+1)
    (hprop:∀ x y,adj x y→d x=d y+1→p x=p y)
    {x y:α} {k:Nat} (g:Gallery adj x y k) (he:d x=d y+k) : p x=p y := by
  induction g with
  | nil => rfl
  | @cons x z y k hxz g ih =>
    have hh:=h _ _ hxz
    have hg:=gallery_lower h g
    exact (hprop _ _ hxz (by omega)).trans (ih (by omega))

/-- The descending-neighbor certificate supplies a gallery of length
d(x) to the indicated projection. -/
theorem gallery_construct {α:Type} {adj:α→α→Prop} {d:α→Nat} {p n:α→α}
    (hz:∀x,d x=0→p x=x)
    (hn:∀x,0<d x→adj x (n x)∧d (n x)+1=d x∧p x=p (n x))
    (x:α) : Gallery adj x (p x) (d x) := by
  by_cases h:d x=0
  · rw [hz x h,h]; exact Gallery.nil _
  · have hh:=hn x (Nat.pos_of_ne_zero h)
    have ih:=gallery_construct hz hn (n x)
    have hg:=Gallery.cons hh.1 ih
    rw [hh.2.1,←hh.2.2] at hg
    exact hg
termination_by d x
decreasing_by omega

/-- A general, finite verifiable nearest-residue certificate. No
building projection theorem is needed for the four selected faces. -/
theorem nearest_of_certificate {α:Type} {adj:α→α→Prop} {R:α→Prop}
    {d:α→Nat} {p n:α→α}
    (hp:∀x,R (p x)) (hzero:∀x,d x=0↔R x)
    (hz:∀x,d x=0→p x=x)
    (h:∀x y,adj x y→d x≤d y+1)
    (hprop:∀x y,adj x y→d x=d y+1→p x=p y)
    (hn:∀x,0<d x→adj x (n x)∧d (n x)+1=d x) :
    IsNearest adj R p := by
  intro x
  have hh:∀x,0<d x→adj x (n x)∧d (n x)+1=d x∧p x=p (n x):=by
    intro x hx
    obtain ⟨ha,hd⟩:=hn x hx
    exact ⟨ha,hd,hprop _ _ ha hd.symm⟩
  refine ⟨hp x,d x,gallery_construct hz hh x,?_,?_⟩
  · intro y t hy hg
    have hl:=gallery_lower h hg
    rw [(hzero y).2 hy,zero_add] at hl
    exact hl
  · intro y hy hg
    have hdy: d y=0:=(hzero y).2 hy
    have he:p x=p y:=gallery_label h hprop hg (by omega)
    rw [hz y hdy] at he
    exact he.symm

end
end DB
