import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

abbrev T := AddCircle (1 : ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- An exhaustion of a rank-one denominator group by finite cyclic steps.
Repeated denominators are permitted (a cofinal subsequence removes them). -/
structure Denoms where
  d : ℕ → ℕ
  d0 : d 0 = 1
  pos : ∀ n, 0 < d n
  dvd : ∀ {i j}, i ≤ j → d i ∣ d j

def Unbounded (D : Denoms) : Prop := ∀ n : ℕ, ∃ k, n < D.d k

lemma quotient_mul (D : Denoms) {i j : ℕ} (h : i ≤ j) :
    (D.d j / D.d i) * D.d i = D.d j := Nat.div_mul_cancel (D.dvd h)

lemma quotient_pos (D : Denoms) {i j : ℕ} (h : i ≤ j) :
    0 < D.d j / D.d i := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he := quotient_mul D h
  rw [hz, zero_mul] at he
  exact (ne_of_gt (D.pos j)) he.symm

lemma quotient_trans (D : Denoms) {i j k:ℕ} (hij:i≤j) (hjk:j≤k) :
    D.d k / D.d i = (D.d k / D.d j) * (D.d j / D.d i) := by
  apply Nat.eq_of_mul_eq_mul_right (D.pos i)
  rw [quotient_mul D (hij.trans hjk),Nat.mul_assoc,quotient_mul D hij,quotient_mul D hjk]

def subgroup (D : Denoms) : AddSubgroup (ℕ → T) where
  carrier := {x | ∀ i j, i ≤ j → (D.d j / D.d i) • x j = x i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j hij
    change (D.d j / D.d i) • (x j + y j) = x i + y i
    rw [nsmul_add,hx i j hij,hy i j hij]
  neg_mem' := by
    intro x hx i j hij
    change (D.d j / D.d i) • (-x j) = -x i
    rw [smul_neg,hx i j hij]

/-- The actual inverse limit of additive circles with the product topology. -/
abbrev Sol (D : Denoms) := subgroup D

def coord {D : Denoms} (n : ℕ) (x : Sol D) : T := x.val n

lemma coherent {D : Denoms} (x : Sol D) {i j : ℕ} (h : i ≤ j) :
    (D.d j / D.d i) • coord j x = coord i x := x.property i j h

lemma continuous_coord (D : Denoms) (n : ℕ) :
    Continuous (coord (D:=D) n) := (continuous_apply n).comp continuous_subtype_val

lemma continuous_nsmul_T (n:ℕ) : Continuous (fun x:T => n • x) := by
  induction n with
  | zero => simpa only [zero_nsmul] using (continuous_const : Continuous (fun _ : T => (0:T)))
  | succ n ih =>
    have he : (fun x:T => (n+1) • x) = fun x => n • x+x := funext (fun x => succ_nsmul x n)
    rw [he]
    exact ih.add (show Continuous (fun x:T=>x) from continuous_id)

theorem subgroup_closed (D : Denoms) : IsClosed (subgroup D : Set (ℕ → T)) := by
  have he : (subgroup D : Set (ℕ → T)) =
      ⋂ (i : ℕ) (j : ℕ) (_h : i ≤ j), {x : ℕ → T | (D.d j / D.d i) • x j = x i} := by
    ext x; simp [subgroup]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
  exact isClosed_eq ((continuous_nsmul_T _).comp (continuous_apply j)) (continuous_apply i)

instance compactSol (D : Denoms) : CompactSpace (Sol D) :=
  isCompact_iff_compactSpace.mp (subgroup_closed D).isCompact

lemma coe_smul (n:ℕ) (x:ℝ) : (n • (x:T)) = ((n:ℝ)*x:ℝ) := by
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul]

/-- The real one-parameter subgroup. -/
def flow (D : Denoms) (t : ℝ) : Sol D :=
  ⟨fun n => ((t / D.d n : ℝ) : T), by
    intro i j hij
    change (D.d j / D.d i) • ((t / D.d j : ℝ):T) = ((t / D.d i : ℝ):T)
    rw [coe_smul]
    congr 1
    have hcast : ((D.d j / D.d i : ℕ) : ℝ) * (D.d i:ℝ) = (D.d j:ℝ) := by
      exact_mod_cast quotient_mul D hij
    have hi : (D.d i:ℝ) ≠ 0 := by exact_mod_cast (D.pos i).ne'
    have hj : (D.d j:ℝ) ≠ 0 := by exact_mod_cast (D.pos j).ne'
    field_simp [hi,hj]
    nlinarith [congrArg (fun a : ℝ => t*a) hcast]⟩

lemma flow_coord (D:Denoms)(t:ℝ)(n:ℕ) :
    coord n (flow D t) = ((t / D.d n : ℝ) : T) := rfl

lemma continuous_flow (D:Denoms) : Continuous (flow D) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact QuotientAddGroup.continuous_mk.comp (continuous_id.div_const (D.d n:ℝ))

lemma flow_add (D:Denoms)(t u:ℝ) : flow D (t+u) = flow D t + flow D u := by
  apply Subtype.ext
  funext n
  change (((t+u)/D.d n:ℝ):T) = ((t/D.d n:ℝ):T)+((u/D.d n:ℝ):T)
  rw [add_div,AddCircle.coe_add]

lemma coord_surj (D:Denoms)(n:ℕ) : Surjective (coord (D:=D) n) := by
  intro x
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (p:= (1:ℝ)) x
  refine ⟨flow D (t * D.d n), ?_⟩
  rw [flow_coord,mul_div_cancel_right₀ _ (by exact_mod_cast (D.pos n).ne')]
  exact he

#print axioms subgroup_closed
#print axioms flow_add
#print axioms coord_surj
end Solenoid
