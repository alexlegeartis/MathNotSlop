import Seed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
namespace Radius269
open Set Complex
open scoped ComplexConjugate Topology
def hull (A : Set V) : Set V := closure (convexHull ℝ A)
lemma hull_sub {A : Set V} : A ⊆ hull A := (subset_convexHull ℝ A).trans subset_closure
lemma hull_min {A B : Set V} (h : A ⊆ B) (hc : Convex ℝ B) (hb : IsClosed B) :
    hull A ⊆ B := closure_minimal (convexHull_min h hc) hb
lemma hull_closed A : IsClosed (hull A) := isClosed_closure
lemma hull_convex A : Convex ℝ (hull A) := (convex_convexHull ℝ A).closure
lemma hull_map {A : Set V} {f : V→V} (h : MapsTo f A A)
    (hc : Continuous f) (hl : IsLinearMap ℝ f) : MapsTo f (hull A) (hull A) := by
  have E : MapsTo f (convexHull ℝ A) (convexHull ℝ A) := by
    intro x hx
    have H := mem_image_of_mem f hx
    rw [hl.image_convexHull] at H
    exact convexHull_mono (by rintro _ ⟨y,hy,rfl⟩; exact h hy) H
  exact E.closure hc
lemma J_lin : IsLinearMap ℝ J := by
  constructor
  · intro x y; ext <;> simp [J,add_comm]
  · intro c x; change J ((c:ℂ) • x) = (c:ℂ) • J x; exact J_smul _ _
lemma C_lin : IsLinearMap ℝ C := by
  constructor
  · intro x y; ext <;> simp [C]
  · intro c x; change C ((c:ℂ) • x) = (c:ℂ) • C x; rw [C_smul]; simp
lemma scale_lin (c : ℂ) : IsLinearMap ℝ (fun x : V => c • x) := by
  constructor
  · intro x y; exact smul_add _ _ _
  · intro r x; exact smul_comm _ _ _
lemma hull_stable {A : Set V} (ha : Stable A) : Stable (hull A) :=
  ⟨fun c hc x hx => hull_map (fun _ hx => ha.1 c hc _ hx) (continuous_const_smul c) (scale_lin c) hx,
    hull_map ha.2.1 J_cont J_lin,hull_map ha.2.2 C_cont C_lin⟩
noncomputable def formL (y : V) : V →ₗ[ℝ] ℂ where
  toFun := fun x => form x y
  map_add' := fun x x' => form_add1 x x' y
  map_smul' := by intro r x; change form ((r:ℂ) • x) y = (r:ℂ)*form x y; rw [form_smul1]; simp
noncomputable def formR (x : V) : V →ₗ[ℝ] ℂ where
  toFun := form x
  map_add' := fun y y' => form_add2 x y y'
  map_smul' := by intro r y; change form x ((r:ℂ) • y) = (r:ℂ)*form x y; rw [form_smul2]
def sliceL (y : V) : Set V := {x | ‖form x y‖ ≤ 1}
def sliceR (x : V) : Set V := {y | ‖form x y‖ ≤ 1}
lemma sliceL_closed y : IsClosed (sliceL y) := isClosed_le (form_cont1 y).norm continuous_const
lemma sliceR_closed x : IsClosed (sliceR x) := isClosed_le (form_cont2 x).norm continuous_const
lemma sliceL_convex y : Convex ℝ (sliceL y) := by
  have E : sliceL y = formL y ⁻¹' Metric.closedBall (0:ℂ) 1 := by ext x; simp [sliceL,formL,Metric.mem_closedBall,dist_zero_right]
  rw [E]; exact (convex_closedBall _ _).linear_preimage _
lemma sliceR_convex x : Convex ℝ (sliceR x) := by
  have E : sliceR x = formR x ⁻¹' Metric.closedBall (0:ℂ) 1 := by ext y; simp [sliceR,formR,Metric.mem_closedBall,dist_zero_right]
  rw [E]; exact (convex_closedBall _ _).linear_preimage _
lemma hull_pair {A : Set V} (h : PairBound A) : PairBound (hull A) := by
  have R (x : V) (hx : x∈A) : hull A ⊆ sliceR x :=
    hull_min (fun y hy => h x hx y hy) (sliceR_convex x) (sliceR_closed x)
  intro x hx y hy
  exact hull_min (B:=sliceL y) (fun u hu => R u hu hy) (sliceL_convex y) (sliceL_closed y) hx
lemma pair_sUnion {A : Set (Set V)} (hd : DirectedOn (· ⊆ ·) A)
    (ha : ∀ B∈A, PairBound B) : PairBound (⋃₀ A) := by
  intro x hx y hy
  obtain ⟨B,hB,hx⟩ := mem_sUnion.mp hx
  obtain ⟨C,hC,hy⟩ := mem_sUnion.mp hy
  obtain ⟨D,hD,h1,h2⟩ := hd B hB C hC
  exact ha D hD x (h1 hx) y (h2 hy)
end Radius269
