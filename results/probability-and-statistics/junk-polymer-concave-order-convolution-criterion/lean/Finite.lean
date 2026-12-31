import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open scoped BigOperators Topology
open Set Filter Function Finset
namespace Junk
noncomputable section

/-- Genuine nonnegative summable probability mass function. -/
structure Law (α : Type*) where
  mass : α → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  summable : Summable mass
  total : ∑' i, mass i = 1

instance {α : Type*} : CoeFun (Law α) (fun _ => α → ℝ) := ⟨Law.mass⟩

theorem Law.le_one {α : Type*} (p : Law α) (i : α) : p i ≤ 1 := by
  rw [← p.total]
  exact p.summable.le_tsum i (fun j _ => p.nonneg j)

theorem Law.finite_total {α : Type*} [Fintype α] (p : Law α) : ∑ i, p i=1 := by
  simpa only [tsum_fintype] using p.total

def conv {α : Type*} [Sub α] (q r : Law α) (k : α) : ℝ :=
  ∑' j, q j * r (k-j)

def dot {G : Type*} [Fintype G] (p f : G → ℝ) : ℝ :=
  ∑ j, p j * f j

def tr {G : Type*} [Sub G] (p : G→ℝ) (u : G) : G→ℝ := fun j => p (j-u)
def part {G : Type*} [Fintype G] [Add G] (p : G→ℝ) (f : G→ℝ) (u : G) : ℝ :=
  ∑ j, p j * f (j+u)

def sl (B z : ℝ) : ℝ := max (z-B) 0

def FinTest {G : Type*} [Fintype G] [Add G] (p q : Law G) : Prop :=
  ∀ (f : G→ℝ), (∀ j, 0<f j) → ∀ B : ℝ,
    (∑ u, sl B (part p f u)) ≤ ∑ u, sl B (part q f u)

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem part_eq_dot_tr (p f : G→ℝ) (u : G) : part p f u = dot (tr p u) f := by
  classical
  unfold part dot tr
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro j
  simp

theorem tr_total (p : Law G) (u : G) : ∑ j, tr p u j=1 := by
  classical
  rw [← p.finite_total]
  unfold tr
  apply Fintype.sum_equiv (Equiv.subRight u)
  intro j
  rfl

theorem dot_add_const (p f : G→ℝ) (C : ℝ) (hp : ∑ i,p i=1) :
    dot p (fun j => f j+C)=dot p f+C := by
  unfold dot
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]

theorem linear_dot (F : (G→ℝ) →L[ℝ] ℝ) (x : G→ℝ) :
    F x = dot x (fun i => F (Pi.single i (1:ℝ))) := by
  classical
  have hx : (∑ i, x i • Pi.single i (1:ℝ))=x := by
    funext j
    simp [Pi.single_apply,Finset.sum_ite_eq']
  conv_lhs => rw [← hx]
  simp [dot, map_sum, map_smul]

/-- Every positive periodic stop-loss test is enough to force finite group-orbit membership. -/
theorem finite_separation (p q : Law G) (h : FinTest p q) :
    (p : G→ℝ) ∈ convexHull ℝ (range (tr (q : G→ℝ))) := by
  classical
  by_contra hp
  obtain ⟨F,B,hF,hB⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range (tr (q : G→ℝ))))
    (Set.Finite.isClosed_convexHull ℝ (Set.finite_range (tr (q : G→ℝ)))) hp
  let f0 : G→ℝ := fun j => F (Pi.single j (1:ℝ))
  let C : ℝ := 1+∑ j, |f0 j|
  let f : G→ℝ := fun j => f0 j+C
  have hf (j : G) : 0<f j := by
    have H : |f0 j| ≤ ∑ i, |f0 i| :=
      Finset.single_le_sum (f:=fun i => |f0 i|) (fun _ _ => abs_nonneg _) (mem_univ j)
    dsimp [f,C]
    linarith [neg_abs_le (f0 j)]
  have hpB : B+C<part p f 0 := by
    rw [part_eq_dot_tr, show tr (p : G→ℝ) 0=p from by funext j; simp [tr]]
    rw [show f=(fun j => f0 j+C) from rfl, dot_add_const _ _ _ p.finite_total]
    rw [linear_dot] at hB
    linarith
  have hqB (u : G) : part q f u < B+C := by
    have H := hF (tr q u) (subset_convexHull ℝ _ ⟨u,rfl⟩)
    rw [linear_dot] at H
    rw [part_eq_dot_tr,show f=(fun j => f0 j+C) from rfl,dot_add_const _ _ _ (tr_total q u)]
    linarith
  have hq0 : ∑ u, sl (B+C) (part q f u)=0 :=
    sum_eq_zero (fun u _ => max_eq_right (sub_nonpos.mpr (hqB u).le))
  have hp0 : 0<sl (B+C) (part p f 0) := lt_of_lt_of_le (sub_pos.mpr hpB) (le_max_left _ _)
  have Hp : sl (B+C) (part p f 0) ≤ ∑ u, sl (B+C) (part p f u) :=
    single_le_sum (f:=fun u => sl (B+C) (part p f u)) (fun _ _ => le_max_right _ _) (mem_univ 0)
  linarith [h f hf (B+C)]

/-- Finite convex hull weights are exactly a probability convolution. -/
theorem hull_to_conv (p q : Law G)
    (h : (p : G→ℝ) ∈ convexHull ℝ (range (tr (q : G→ℝ)))) :
    ∃ r : Law G, ∀ k, p k=conv q r k := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,hws,he⟩ := h
  let a : G→ℝ := fun i => if i∈s then w i else 0
  have ha (i : G) : 0≤a i := by
    by_cases hi : i∈s <;> simp [a,hi,hw]
  have hsum : ∑ i,a i=1 := by
    simp only [a,Finset.sum_ite_mem]
    simpa using hws
  let r : Law G := ⟨a,ha,Summable.of_finite,by simpa only [tsum_fintype] using hsum⟩
  refine ⟨r,?_⟩
  intro k
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hws] at he
  have hh := congrFun he k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [← hh,conv,tsum_fintype]
  have H : ∑ u, r u * q (k-u)=∑ u∈s,w u*tr q u k := by
    simp only [r,a,Law.mass,tr]
    simp_rw [ite_mul,zero_mul,Finset.sum_ite_mem]
    simp
  rw [← H]
  apply Fintype.sum_equiv (Equiv.subLeft k)
  intro u
  simp [sub_sub_cancel,mul_comm]

theorem finite_criterion (p q : Law G) (h : FinTest p q) :
    ∃ r : Law G, ∀ k, p k=conv q r k :=
  hull_to_conv p q (finite_separation p q h)

end
end Junk

