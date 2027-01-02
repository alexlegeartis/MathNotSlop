import Projection
namespace Langi.Data
variable (D : Data)
lemma sign_u {u v : V} (hu : D.F u = 1) (hv : D.F v = 1)
    (huv : dot (D.g u) v = 0) (hvu : dot (D.g v) u = 0)
    {a b : ℝ} (ha : 0 < a) : 0 < dot (D.g (a • u + b • v)) u := by
  have h := D.dot_mono (b • v) (a • u + b • v)
  rw [add_sub_cancel_right,dot_smul,D.orth_smul hvu,mul_zero,dot_smul] at h
  have hn := nonneg_of_mul_nonneg_right h ha
  refine lt_of_le_of_ne hn ?_
  intro e
  obtain ⟨r,hr⟩ := D.orth_ray (D.unit_ne hv) (D.unit_ne hu) hvu e.symm
  have ht := congrArg (dot (D.g u)) hr
  rw [dot_add,dot_smul,D.self,hu,dot_smul,huv,dot_smul,huv] at ht
  linarith
lemma sign_neg_u {u v : V} (hu : D.F u = 1) (hv : D.F v = 1)
    (huv : dot (D.g u) v = 0) (hvu : dot (D.g v) u = 0)
    {a b : ℝ} (ha : a < 0) : dot (D.g (a • u + b • v)) u < 0 := by
  have h := D.sign_u hu hv huv hvu (b := -b) (neg_pos.mpr ha)
  rw [show (-a) • u + (-b) • v = -(a • u + b • v) by simp [neg_add_rev,add_comm],D.g_neg,neg_dot] at h
  exact neg_pos.mp h
end Langi.Data
