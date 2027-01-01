import Ideal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace RH
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

abbrev FlatIdx (m:ℕ) := (Fin m ⊕ Fin m) ⊕ Unit
abbrev Euc (m:ℕ) := EuclideanSpace ℝ (FlatIdx m)

def coordinate {m:ℕ} (p:H m) : FlatIdx m→ℝ
  | Sum.inl (Sum.inl i)=>p.1.1 i
  | Sum.inl (Sum.inr i)=>p.1.2 i
  | Sum.inr _=>p.2

noncomputable def flat {m:ℕ} (p:H m) : Euc m := WithLp.toLp 2 (coordinate p)
def unflat {m:ℕ} (p:Euc m) : H m :=
  ((fun i=>p (Sum.inl (Sum.inl i)),fun i=>p (Sum.inl (Sum.inr i))),p (Sum.inr ()))

theorem flat_card (m:ℕ) : Fintype.card (FlatIdx m)=2*m+1:=by simp [FlatIdx];omega
lemma unflat_flat {m:ℕ} (p:H m) : unflat (flat p)=p:=by rfl
lemma flat_unflat {m:ℕ} (p:Euc m) : flat (unflat p)=p:=by
  ext i
  rcases i with (i|i)|i <;> simp [flat,unflat,coordinate]
lemma flat_norm_sq {m:ℕ} (p:H m) : ‖flat p‖^2=sphereSq p:=by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [flat,coordinate,Fintype.sum_sum_type,sphereSq,sqX,sq]
lemma flat_sub {m:ℕ} (p q:H m) : flat (p-q)=flat p-flat q:=by
  ext i
  rcases i with (i|i)|i <;> rfl
lemma flat_dist_sq {m:ℕ} (p q:H m) : (dist (flat p) (flat q))^2=sphereDistSq p q:=by
  rw [dist_eq_norm,←flat_sub,flat_norm_sq]
  rfl

noncomputable def flatLip (m:ℕ) : ℝ≥0 := ⟨2*(m:ℝ)+1,by positivity⟩
theorem flat_lipschitz (m:ℕ) : LipschitzWith (flatLip m) (flat (m:=m)):=by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let C:ℝ:=2*(m:ℝ)+1
  have HC:1≤C:=by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have HC2:C≤C^2:=by rw [pow_two]; exact le_mul_of_one_le_right (by positivity) HC
  have H:=sphere_dist_upper p q
  rw [←flat_dist_sq] at H
  have H':(dist (flat p) (flat q))^2≤(C*dist p q)^2:=by
    rw [mul_pow]
    exact H.trans (mul_le_mul_of_nonneg_right HC2 (_root_.sq_nonneg _))
  have HH:=coord_bound (mul_nonneg (by positivity : 0≤C) dist_nonneg) H'
  change dist (flat p) (flat q) ≤ C*dist p q
  simpa [abs_of_nonneg dist_nonneg] using HH

theorem unflat_lipschitz (m:ℕ) : LipschitzWith 1 (unflat (m:=m)):=by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have H:=sphere_dist_lower (unflat p) (unflat q)
  rw [←flat_dist_sq,flat_unflat,flat_unflat] at H
  have HH:=coord_bound dist_nonneg H
  simpa [abs_of_nonneg dist_nonneg] using HH

noncomputable def euclidIdeal {m:ℕ} (D:Family m) : Set (Euc m) := flat '' idealSet D

theorem euclidIdeal_compact {m:ℕ} (D:Family m) : IsCompact (euclidIdeal D):=
  (idealSet_compact D).image (flat_lipschitz m).continuous
theorem euclidIdeal_sphere {m:ℕ} (D:Family m) : euclidIdeal D⊆Metric.sphere (0:Euc m) 1:=by
  rintro p ⟨x,hx,rfl⟩
  have H:sphereSq x=1:=idealSet_sphere D hx
  rw [←flat_norm_sq] at H
  rw [Metric.mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (flat x)]
theorem euclidIdeal_dim {m:ℕ} (D:Family m) (hm:0<m) :
    HasDim (euclidIdeal D) (m:ℝ):=by
  exact dim_image_bilip (idealSet_dimension D hm) (by positivity)
    (flat_lipschitz m).lipschitzOnWith (unflat_lipschitz m).lipschitzOnWith
    (fun p _=>unflat_flat p)

end RH
