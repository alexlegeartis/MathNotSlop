import Orbit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset Set Function
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev VSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Auto (v : I→V) (σ : Equiv.Perm I) : Prop :=
  ∀ i j,dist (v (σ i)) (v (σ j))=dist (v i) (v j)
def Transitive (v : I→V) : Prop := ∀ i j, ∃ σ : Equiv.Perm I, σ i=j ∧ Auto v σ
def Equifacetal (v : I→V) : Prop :=
  ∀ i j : I, ∃ σ : {a : I // a≠i} ≃ {a : I // a≠j},
    ∀ a b, dist (v (σ a)) (v (σ b))=dist (v a) (v b)
/-- Includes all ordinary Euclidean isometries, and also all positive-ratio affine similarities. -/
def Similar (f : V →ᵃ[ℝ] V) : Prop := ∃ c : ℝ, 0<c ∧ ∀ x y,dist (f x) (f y)=c*dist x y
def Domain (I V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Set (I→V) :=
  {v | AffineIndependent ℝ v}
def Center (C : (I→V)→V) : Prop :=
  ContinuousOn C (Domain I V) ∧
  (∀ v, AffineIndependent ℝ v → C v ∈ affineSpan ℝ (range v)) ∧
  (∀ v, AffineIndependent ℝ v → ∀ e : Equiv.Perm I, C (v∘e)=C v) ∧
  (∀ v, AffineIndependent ℝ v → ∀ f : V→ᵃ[ℝ] V, Similar f → C (f∘v)=f (C v))
def Fixed (v : I→V) (p : V) : Prop :=
  ∀ f : V ≃ᵃⁱ[ℝ] V, (∃ e : Equiv.Perm I, ∀ i, f (v i)=v (e i)) → f p=p
def comb (w : I→ℝ) (v : I→V) := ∑ i,w i • v i
def gw (I : Type*) [Fintype I] : I→ℝ := fun _=>(Fintype.card I:ℝ)⁻¹
def bary (v : I→V) := comb (gw I) v
lemma card_pos_real : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
lemma gw_sum : ∑ i,gw I i=1 := by
  simp [gw,(ne_of_gt (card_pos_real (I:=I)))]
lemma comb_in_span {v : I→V} {w : I→ℝ} (hw : ∑ i,w i=1) :
    comb w v ∈ affineSpan ℝ (range v) := by
  have H := affineCombination_mem_affineSpan (s:=univ) hw v
  rwa [affineCombination_eq_linear_combination _ _ _ hw] at H
lemma comb_affine {v : I→V} {w : I→ℝ} (hw : ∑ i,w i=1) (f : V→ᵃ[ℝ] V) :
    comb w (f∘v)=f (comb w v) := by
  have H := univ.map_affineCombination v w hw f
  simpa only [comb,affineCombination_eq_linear_combination _ _ _ hw] using H.symm
lemma comb_relabel (v : I→V) (w : I→ℝ) (e : Equiv.Perm I) :
    comb (w∘e) (v∘e)=comb w v := by
  unfold comb
  exact Fintype.sum_equiv e _ _ fun i=>rfl
lemma comb_inj {v : I→V} (hv : AffineIndependent ℝ v) {w z : I→ℝ}
    (hw : ∑ i,w i=1) (hz : ∑ i,z i=1) (h : comb w v=comb z v) : w=z := by
  funext i
  exact hv.eq_of_sum_eq_sum (s:=univ) (hw.trans hz.symm) h i (mem_univ i)
lemma span_comb {v : I→V} {p : V} (hp : p∈affineSpan ℝ (range v)) :
    ∃ w : I→ℝ, (∑ i,w i=1) ∧ comb w v=p := by
  obtain ⟨s,w,hw,hp⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ V).mp hp
  let z : I→ℝ := fun i=>if i∈s then w i else 0
  have hz : ∑ i,z i=1 := by
    unfold z
    rw [←sum_filter]
    simpa using hw
  refine ⟨z,hz,?_⟩
  rw [affineCombination_eq_linear_combination _ _ _ hw] at hp
  unfold comb z
  simp only [ite_smul,zero_smul,←sum_filter]
  simpa using hp.symm
def total (v : I→V) : ℝ := ∑ i,∑ j,dist (v i) (v j)^2
def W (v : I→V) : WMat I := fun i j=>dist (v i) (v j)^2/total v
lemma total_nonneg (v : I→V) : 0≤total v := by unfold total; positivity
lemma W_nonneg (v : I→V) (i j : I) : 0≤W v i j := div_nonneg (sq_nonneg _) (total_nonneg v)
lemma total_pos [Nontrivial I] {v : I→V} (hv : AffineIndependent ℝ v) : 0<total v := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  have h : 0<dist (v a) (v b)^2 := sq_pos_of_pos (dist_pos.mpr (hv.injective.ne hab))
  have H : dist (v a) (v b)^2≤total v := by
    unfold total
    exact (single_le_sum (f:=fun j=>dist (v a) (v j)^2) (fun _ _=>sq_nonneg _) (mem_univ b)).trans
      (single_le_sum (f:=fun i=>∑ j,dist (v i) (v j)^2) (fun _ _=>sum_nonneg fun _ _=>sq_nonneg _) (mem_univ a))
  exact h.trans_le H
lemma total_relabel (v : I→V) (e : Equiv.Perm I) : total (v∘e)=total v := by
  unfold total
  calc
    _ = ∑ i,∑ j,dist (v (e i)) (v j)^2 := by
      apply sum_congr rfl
      intro i _
      exact Fintype.sum_equiv e _ _ fun j=>rfl
    _ = _ := Fintype.sum_equiv e _ _ fun i=>rfl
lemma W_relabel (v : I→V) (e : Equiv.Perm I) : W (v∘e)=fun i j=>W v (e i) (e j) := by
  funext i j
  simp only [W,total_relabel,comp_apply]
lemma total_sim (v : I→V) (f : V→ᵃ[ℝ] V) {c : ℝ}
    (hc : ∀ x y,dist (f x) (f y)=c*dist x y) : total (f∘v)=c^2*total v := by
  unfold total
  simp only [comp_apply,hc,mul_pow,←mul_sum]
lemma W_sim (v : I→V) (f : V→ᵃ[ℝ] V) (hf : Similar f) : W (f∘v)=W v := by
  obtain ⟨c,hc,h⟩ := hf
  funext i j
  unfold W
  simp only [comp_apply,h,total_sim v f h,mul_pow]
  exact mul_div_mul_left _ _ (pow_pos hc 2).ne'
lemma W_auto [Nontrivial I] {v : I→V} (hv : AffineIndependent ℝ v) (e : Equiv.Perm I) :
    AutoW (W v) e ↔ Auto v e := by
  constructor
  · intro h i j
    have H := h i j
    unfold W at H
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((div_left_inj' (total_pos hv).ne').mp H)
  · intro h i j
    simp [W,h i j]
lemma total_cont : Continuous (total (I:=I) (V:=V)) := by
  unfold total
  fun_prop
lemma W_cont [Nontrivial I] (i j : I) : ContinuousOn (fun v:I→V=>W v i j) (Domain I V) := by
  unfold W
  apply ContinuousOn.div (by fun_prop) total_cont.continuousOn
  intro v hv
  exact (total_pos hv).ne'
end
end Edmonds
