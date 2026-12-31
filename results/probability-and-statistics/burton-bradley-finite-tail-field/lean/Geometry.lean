import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace Burton
open Set
abbrev Site := ℤ × ℤ
abbrev Color := Site → Bool

/-- Triangular lattice in integral coordinates with a 120-degree basis. -/
def Adj (x y:Site) : Prop :=
  (y.1=x.1+1 ∧ y.2=x.2) ∨ (y.1=x.1-1 ∧ y.2=x.2) ∨
  (y.1=x.1 ∧ y.2=x.2+1) ∨ (y.1=x.1 ∧ y.2=x.2-1) ∨
  (y.1=x.1+1 ∧ y.2=x.2+1) ∨ (y.1=x.1-1 ∧ y.2=x.2-1)

instance adjDec (x y:Site) : Decidable (Adj x y) := by unfold Adj; infer_instance

theorem adj_symm {x y:Site} (h:Adj x y) : Adj y x := by
  rcases h with h|h|h|h|h|h
  all_goals unfold Adj; omega

theorem adj_coord {x y:Site} (h:Adj x y) :
    x.1-1≤y.1 ∧ y.1≤x.1+1 ∧ x.2-1≤y.2 ∧ y.2≤x.2+1 := by
  rcases h with h|h|h|h|h|h <;> omega

/-- Finite graph paths with vertices in a specified set. -/
inductive Reach (S:Set Site) : Site → Site → Prop
  | refl {x:Site} : x∈S → Reach S x x
  | step {x y z:Site} : Reach S x y → Adj y z → z∈S → Reach S x z

namespace Reach

theorem first {S:Set Site} {x y:Site} (h:Reach S x y) : x∈S := by
  induction h with
  | refl hx=>exact hx
  | step _ _ _ ih=>exact ih

theorem last {S:Set Site} {x y:Site} (h:Reach S x y) : y∈S := by
  cases h with
  | refl hx=>exact hx
  | step _ _ hz=>exact hz

theorem one {S:Set Site} {x y:Site} (hx:x∈S) (hy:y∈S) (h:Adj x y) : Reach S x y :=
  .step (.refl hx) h hy

theorem trans {S:Set Site} {x y z:Site} (h:Reach S x y) (k:Reach S y z) : Reach S x z := by
  induction k with
  | refl _=>exact h
  | step _ ha hz ih=>exact .step ih ha hz

theorem symm {S:Set Site} {x y:Site} (h:Reach S x y) : Reach S y x := by
  induction h with
  | refl hx=>exact .refl hx
  | step h ha hz ih=>exact (one hz h.last (adj_symm ha)).trans ih

theorem mono {S T:Set Site} {x y:Site} (h:Reach S x y) (hST:S⊆T) : Reach T x y := by
  induction h with
  | refl hx=>exact .refl (hST hx)
  | step _ ha hz ih=>exact .step ih ha (hST hz)

theorem stay {S T:Set Site} {x y:Site} (h:Reach S x y) (hx:x∈T)
    (hstep:∀ {a b},a∈T→b∈S→Adj a b→b∈T) : y∈T := by
  induction h with
  | refl _=>exact hx
  | step _ ha hz ih=>exact hstep ih hz ha

theorem lift {S T:Set Site} {x y:Site} (h:Reach S x y) (hx:x∈T)
    (hstep:∀ {a b},a∈T→b∈S→Adj a b→b∈T) : Reach T x y := by
  induction h with
  | refl _=>exact .refl hx
  | step _ ha hz ih=>exact .step ih ha (hstep ih.last hz ha)

end Reach

def ray (axis positive:Bool) (x:Site) (n:ℕ) : Site :=
  if axis then
    (x.1, x.2+(if positive then (n:ℤ) else -(n:ℤ)))
  else
    (x.1+(if positive then (n:ℤ) else -(n:ℤ)),x.2)

theorem ray_zero (a p:Bool) (x:Site) : ray a p x 0=x := by
  cases a <;> cases p <;> simp [ray]

theorem ray_adj (a p:Bool) (x:Site) (n:ℕ) :
    Adj (ray a p x n) (ray a p x (n+1)) := by
  cases a <;> cases p <;> simp [ray,Adj] <;> omega

theorem ray_inj (a p:Bool) (x:Site) : Function.Injective (ray a p x) := by
  intro n m h
  cases a <;> cases p <;> simp [ray] at h <;> omega

theorem ray_reach (S:Set Site) (a p:Bool) (x:Site)
    (h:∀n,ray a p x n∈S) (n:ℕ) : Reach S x (ray a p x n) := by
  induction n with
  | zero=>simpa [ray_zero] using Reach.refl (h 0)
  | succ n ih=>exact .step ih (ray_adj a p x n) (h (n+1))

theorem axisReach (S:Set Site) (a p:Bool) (x:Site) (n:ℕ)
    (h:∀k≤n,ray a p x k∈S) : Reach S x (ray a p x n) := by
  induction n with
  | zero=>simpa [ray_zero] using Reach.refl (h 0 (Nat.zero_le _))
  | succ n ih=>exact .step (ih (fun k hk=>h k (Nat.le_succ_of_le hk))) (ray_adj a p x n) (h (n+1) le_rfl)

theorem same_second (x y:Site) (h:x.2=y.2) : Reach univ x y := by
  by_cases hp:x.1≤y.1
  · have he:ray false true x (y.1-x.1).toNat=y:=by
      simp [ray,Prod.ext_iff]
      omega
    rw [←he]
    exact ray_reach univ false true x (fun _=>mem_univ _) _
  · have he:ray false false x (x.1-y.1).toNat=y:=by
      simp [ray,Prod.ext_iff]
      omega
    rw [←he]
    exact ray_reach univ false false x (fun _=>mem_univ _) _

theorem same_first (x y:Site) (h:x.1=y.1) : Reach univ x y := by
  by_cases hp:x.2≤y.2
  · have he:ray true true x (y.2-x.2).toNat=y:=by
      simp [ray,Prod.ext_iff]
      omega
    rw [←he]
    exact ray_reach univ true true x (fun _=>mem_univ _) _
  · have he:ray true false x (x.2-y.2).toNat=y:=by
      simp [ray,Prod.ext_iff]
      omega
    rw [←he]
    exact ray_reach univ true false x (fun _=>mem_univ _) _

theorem lattice_connected (x y:Site) : Reach univ x y :=
  (same_second x (y.1,x.2) rfl).trans (same_first (y.1,x.2) y rfl)

def Component (S:Set Site) (x:Site) : Set Site := {y|Reach S x y}

theorem component_mem {S:Set Site} {x y:Site} (h:y∈Component S x) :
    Component S x=Component S y := by
  ext z
  exact ⟨fun hz=>h.symm.trans hz,fun hz=>h.trans hz⟩

theorem infinite_of_ray {S:Set Site} (a p:Bool) (x:Site)
    (h:∀n,ray a p x n∈S) : ¬(Component S x).Finite := by
  intro hf
  have hsub:range (ray a p x)⊆Component S x := by
    rintro y ⟨n,rfl⟩
    exact ray_reach S a p x h n
  exact (Set.infinite_range_of_injective (ray_inj a p x)) (hf.subset hsub)

def Hole (C:Set Site) (x:Site) : Prop := x∉C ∧ (Component Cᶜ x).Finite
def Hull (C:Set Site) : Set Site := C ∪ {x|Hole C x}
def Interior (C:Set Site) : Set Site := {x|Hole C x ∧ ∀y∈C,¬Adj x y}
def Near (C:Set Site) : Set Site := C ∪ {x|∃y∈C,Adj x y}

def bound (C:Finset Site) : ℕ :=
  C.sup fun x=>max x.1.natAbs x.2.natAbs

theorem bound_coords {C:Finset Site} {x:Site} (hx:x∈C) :
    -(bound C:ℤ)≤x.1 ∧ x.1≤bound C ∧ -(bound C:ℤ)≤x.2 ∧ x.2≤bound C := by
  have ha : max x.1.natAbs x.2.natAbs ≤ bound C := Finset.le_sup (f:=fun x:Site=>max x.1.natAbs x.2.natAbs) hx
  have ha1:= (le_max_left _ _).trans ha
  have ha2:= (le_max_right _ _).trans ha
  omega

def box (n:ℕ) : Set Site := Set.Icc (-(n:ℤ)) n ×ˢ Set.Icc (-(n:ℤ)) n

theorem box_finite (n:ℕ) : (box n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

theorem hole_box (C:Finset Site) {x:Site} (hx:Hole (C:Set Site) x) :
    x∈box (bound C) := by
  by_contra hn
  change ¬(_∧_) at hn
  simp only [Set.mem_Icc] at hn
  push Not at hn
  have hbad : x.1< -(bound C:ℤ) ∨ (bound C:ℤ)<x.1 ∨ x.2< -(bound C:ℤ) ∨ (bound C:ℤ)<x.2 := by omega
  rcases hbad with h|h|h|h
  · apply infinite_of_ray false false x _ hx.2
    intro n hc
    have hh:=bound_coords hc
    simp [ray] at hh
    omega
  · apply infinite_of_ray false true x _ hx.2
    intro n hc
    have hh:=bound_coords hc
    simp [ray] at hh
    omega
  · apply infinite_of_ray true false x _ hx.2
    intro n hc
    have hh:=bound_coords hc
    simp [ray] at hh
    omega
  · apply infinite_of_ray true true x _ hx.2
    intro n hc
    have hh:=bound_coords hc
    simp [ray] at hh
    omega

theorem hull_finite (C:Finset Site) : (Hull (C:Set Site)).Finite := by
  apply (box_finite (bound C)).subset
  intro x hx
  rcases hx with hx|hx
  · have hh:=bound_coords hx
    exact ⟨⟨hh.1,hh.2.1⟩,⟨hh.2.2.1,hh.2.2.2⟩⟩
  · exact hole_box C hx

def Connected (C:Set Site) : Prop :=
  ∀ x∈C,∀y∈C,Reach C x y

/-- A finite open cluster: all vertices open, every neighbor outside
is closed, and the set is nonempty and connected. -/
def Cluster (η:Color) (C:Finset Site) : Prop :=
  C.Nonempty ∧ Connected (C:Set Site) ∧ (∀x∈C,η x=true) ∧
    ∀ x∈C,∀ y,Adj x y→y∉C→η y=false

theorem cluster_path {η:Color} {C:Finset Site} (h:Cluster η C) {x y:Site}
    (hx:x∈C) (hr:Reach {z|η z=true} x y) : y∈C :=
  hr.stay hx (by
    intro a b ha hb hab
    by_contra hn
    have he:=h.2.2.2 a ha b hab hn
    exact Bool.noConfusion (he.symm.trans hb))

theorem cluster_eq_of_meet {η:Color} {C D:Finset Site} (hC:Cluster η C) (hD:Cluster η D)
    {x:Site} (hx:x∈C) (hx':x∈D) : C=D := by
  ext y
  constructor
  · intro hy
    apply cluster_path hD hx'
    exact (hC.2.1 x hx y hy).mono (by intro z hz; exact hC.2.2.1 z hz)
  · intro hy
    apply cluster_path hC hx
    exact (hD.2.1 x hx' y hy).mono (by intro z hz; exact hD.2.2.1 z hz)

theorem cluster_nonadj {η:Color} {C D:Finset Site} (hC:Cluster η C) (hD:Cluster η D)
    (hne:C≠D) {x y:Site} (hx:x∈C) (hy:y∈D) : ¬Adj x y := by
  intro ha
  have hyC:y∉C:=fun h=>hne (cluster_eq_of_meet hC hD h hy)
  exact Bool.noConfusion ((hC.2.2.2 x hx y ha hyC).symm.trans (hD.2.2.1 y hy))

end Burton
