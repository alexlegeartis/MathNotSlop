import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Module

/-!
# Strong resolvent approximation from a right derivative

On a short time interval compare the orbit of s R_s x, after exponential damping,
with the constant x after the same damping. Only strong continuity at zero and the
norm of one time map are needed in the endpoint estimate.
-/

noncomputable section
open Set Filter Topology

namespace Abel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strongly continuous semigroup. Values at negative times are immaterial. -/
structure C0 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  T : ℝ → X →L[ℝ] X
  zero : ∀ x, T 0 x = x
  add : ∀ t u, 0 ≤ t → 0 ≤ u → ∀ x, T (t + u) x = T t (T u x)
  cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)

namespace C0

variable (S : C0 X)

/-- The actual graph of the generator, with the norm inherited from X × X. -/
def graph : Submodule ℝ (X × X) where
  carrier := {p | HasDerivWithinAt (fun t => S.T t p.1) p.2 (Ici 0) 0}
  zero_mem' := by simpa using hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : X)
  add_mem' := by
    intro p q hp hq
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    exact hp.add hq
  smul_mem' := by
    intro r p hp
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at *
    exact hp.const_smul r

/-- The inclusion of the graph domain into the state space. -/
def j : S.graph →L[ℝ] X := (ContinuousLinearMap.fst ℝ X X).comp S.graph.subtypeL

def A : S.graph →L[ℝ] X := (ContinuousLinearMap.snd ℝ X X).comp S.graph.subtypeL

lemma orbit (z : S.graph) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => S.T u (S.j z)) (S.T t (S.A z)) (Ici t) t := by
  have h : HasDerivWithinAt (fun u => S.T u (S.j z)) (S.A z) (Ici 0) 0 := z.property
  have h₁ := h.scomp_of_eq t ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
    (s := Ici t) (fun u hu => mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hu))) (by simp)
  rw [one_smul] at h₁
  apply ((S.T t).hasFDerivAt.comp_hasDerivWithinAt t h₁).congr_of_mem _ self_mem_Ici
  intro u hu
  change S.T u (S.j z) = S.T t (S.T (u - t) (S.j z))
  rw [← S.add _ _ ht (sub_nonneg.mpr hu), add_sub_cancel]

/-- On the prescribed ray, R is the two-sided bounded inverse of s j - A.
No growth, continuity or asymptotic estimates on R are included. -/
structure Ray (a : ℝ) where
  R : ℝ → X →L[ℝ] S.graph
  right : ∀ s, a ≤ s → ∀ x, s • S.j (R s x) - S.A (R s x) = x
  left : ∀ s, a ≤ s → ∀ z, R s (s • S.j z - S.A z) = z

end C0

namespace C0.Ray

variable {S : C0 X} {a : ℝ} (P : S.Ray a)

/-- Error of ordinary Yosida approximation in the state space. -/
def err (x : X) (s : ℝ) := s • S.j (P.R s x) - x

lemma damped {s d η : ℝ} (hs : a ≤ s) (hs₀ : 0 < s) (hd : 0 ≤ d) (x : X)
    (h : ∀ t ∈ Icc 0 d, ‖x - S.T t x‖ ≤ η) :
    ‖Real.exp (-(s*d)) • (s • S.T d (S.j (P.R s x)) - x) - P.err x s‖ ≤
      η * (1 - Real.exp (-(s*d))) := by
  let w (t : ℝ) := Real.exp (-(s*t))
  have dw (t : ℝ) : HasDerivAt w (w t * -s) t := by
    simpa [w] using (((hasDerivAt_id' t).const_mul s).neg.exp)
  let z := P.R s x
  let g (t : ℝ) := w t • (s • S.T t (S.j z) - x) - P.err x s
  have cg : ContinuousOn g (Icc 0 d) :=
    ((show Continuous w from continuous_iff_continuousAt.mpr
      fun t => (dw t).continuousAt).continuousOn.smul
        (((S.cont (S.j z)).mono Icc_subset_Ici_self).const_smul s |>.sub continuousOn_const)).sub
          continuousOn_const
  have dg (t : ℝ) (ht : t ∈ Ico 0 d) :
      HasDerivWithinAt g ((w t * s) • (x - S.T t x)) (Ici t) t := by
    have hz : S.A z = s • S.j z - x := by
      rw [← P.right s hs x, sub_sub_cancel]
    have H := ((dw t).hasDerivWithinAt.smul (((S.orbit z ht.1).const_smul s).sub_const x)).sub_const
      (P.err x s)
    apply H.congr_deriv
    simp only [hz, map_sub, map_smul, Pi.smul_apply]
    module
  have db (t : ℝ) : HasDerivAt (fun u => η * (1 - w u)) (w t * s * η) t := by
    apply (((dw t).const_sub 1).const_mul η).congr_deriv
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary cg dg ?_ db ?_ (right_mem_Icc.mpr hd)
  · simp [g, w, z, S.zero, err]
  · intro t ht
    have hp : 0 ≤ w t * s := mul_nonneg (Real.exp_pos _).le hs₀.le
    rw [norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (h t ⟨ht.1, ht.2.le⟩) hp

/-- Strong Yosida convergence, with no a priori growth assumption. -/
theorem strong (x : X) : Tendsto (P.err x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ := Metric.continuousWithinAt_iff.mp (S.cont x 0 self_mem_Ici)
    (ε/3) (by positivity)
  obtain ⟨r, hr, hr'⟩ := h₀
  let d := r/2
  have hd : 0 < d := by unfold d; positivity
  have hx (t : ℝ) (ht : t ∈ Icc 0 d) : ‖x - S.T t x‖ ≤ ε/3 := by
    have h := hr' (mem_Ici.mpr ht.1) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hr))
    rw [S.zero, dist_comm, dist_eq_norm] at h
    exact h.le
  have hlim : Tendsto (fun s => Real.exp (-(s*d)) * ‖S.T d‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd)).mul_const ‖S.T d‖
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with s hs hp hb
  let w := Real.exp (-(s*d))
  let u := s • S.T d (S.j (P.R s x)) - x
  have hu : ‖u‖ ≤ ‖S.T d‖ * ‖P.err x s‖ + ε/3 := by
    have eq : u = S.T d (P.err x s) + (S.T d x - x) := by
      simp only [u, err, map_sub, map_smul]
      abel
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_sub_rev (S.T d x)]
    exact add_le_add ((S.T d).le_opNorm _) (hx d (right_mem_Icc.mpr hd.le))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have h := (norm_le_norm_add_norm_sub (w • u) (P.err x s)).trans
    (add_le_add le_rfl (P.damped hs hp hd.le x hx))
  rw [norm_smul, Real.norm_of_nonneg hw] at h
  change w * ‖S.T d‖ < 1/2 at hb
  change ‖P.err x s‖ ≤ w * ‖u‖ + ε/3 * (1-w) at h
  rw [dist_zero_right]
  linarith only [h, hε, mul_le_mul_of_nonneg_left hu hw,
    mul_le_mul_of_nonneg_right hb.le (norm_nonneg (P.err x s))]

/-- The resolvent tends to zero even in the graph norm. -/
theorem graph_zero (x : X) : Tendsto (fun s => P.R s x) atTop (𝓝 0) := by
  have h : Tendsto (fun s => S.j (P.R s x)) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul ((P.strong x).add_const x)
    rw [zero_smul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp [err, inv_smul_smul₀ hs.ne']
  have k : Tendsto (fun s => S.A (P.R s x)) atTop (𝓝 0) := by
    apply (P.strong x).congr'
    filter_upwards [eventually_ge_atTop a] with s hs
    unfold err
    exact (congrArg (s • S.j (P.R s x) - ·) (P.right s hs x)).symm.trans (sub_sub_cancel _ _)
  exact tendsto_subtype_rng.mpr (h.prodMk_nhds k)

lemma graph_strong (z : S.graph) :
    Tendsto (fun s => s • P.R s (S.j z)) atTop (𝓝 z) := by
  have h := (P.graph_zero (S.A z)).add_const z
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with s hs
  have he := P.left s hs z
  rw [map_sub, map_smul] at he
  exact (eq_sub_iff_add_eq'.mp he.symm)

/-- The resolvent identity with values in the graph. -/
lemma identity {s t : ℝ} (hs : a ≤ s) (ht : a ≤ t) (x : X) :
    (s - t) • P.R t (S.j (P.R s x)) = P.R t x - P.R s x := by
  have h := P.left t ht (P.R s x)
  rw [map_sub, map_smul] at h
  have g := congrArg (P.R t) (P.right s hs x)
  rw [map_sub, map_smul] at g
  refine Eq.trans ?_ (congrArg₂ (· - ·) g h)
  module

/-- A local bound from the resolvent identity absorbs the term in R_s. -/
lemma local_bound {t : ℝ} (ht : a ≤ t) (x : X) :
    ∀ᶠ s in 𝓝[Ici a] t, ‖P.R s x‖ ≤ 2 * ‖P.R t x‖ := by
  have small : ∀ᶠ s in 𝓝 t, |s - t| * ‖P.R t‖ * ‖S.j‖ < 1/2 := by
    exact (show Continuous (fun s : ℝ => |s - t| * ‖P.R t‖ * ‖S.j‖) by fun_prop).continuousAt
      (gt_mem_nhds (by simp : |t - t| * ‖P.R t‖ * ‖S.j‖ < 1/2))
  filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds] with s hs h
  have h₁ := norm_le_norm_add_norm_sub (P.R t x) (P.R s x)
  rw [← P.identity hs ht, norm_smul, Real.norm_eq_abs] at h₁
  have h₂ : |s - t| * ‖P.R t (S.j (P.R s x))‖ ≤ 1/2 * ‖P.R s x‖ := by
    calc
      _ ≤ |s - t| * (‖P.R t‖ * (‖S.j‖ * ‖P.R s x‖)) :=
        mul_le_mul_of_nonneg_left ((P.R t).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left (S.j.le_opNorm _) (norm_nonneg _))) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  linarith only [h₁, h₂]

/-- Uniform boundedness into the graph on the *whole* ray, including its endpoint. -/
theorem uniform [CompleteSpace X] : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, a ≤ s → ‖P.R s‖ ≤ K := by
  suffices ∀ x, ∃ K, ∀ s : Ici a, ‖P.R s.val x‖ ≤ K by
    obtain ⟨K, hK⟩ := banach_steinhaus (g := fun s : Ici a => P.R s.val) this
    exact ⟨K, (norm_nonneg _).trans (hK ⟨a, self_mem_Ici⟩), fun s hs => hK ⟨s, hs⟩⟩
  intro x
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((P.graph_zero x).norm.eventually
    (gt_mem_nhds (show ‖(0 : S.graph)‖ < 1 by simp)))
  let Q (U : Set ℝ) := ∃ K : ℝ, ∀ s ∈ U, ‖P.R s x‖ ≤ K
  have hc : Q (Icc a b) := by
    apply isCompact_Icc.induction_on (p := Q)
    · exact ⟨0, by simp⟩
    · rintro U V h ⟨K, hK⟩
      exact ⟨K, fun s hs => hK s (h hs)⟩
    · rintro U V ⟨K, hK⟩ ⟨L, hL⟩
      exact ⟨max K L, fun s hs => hs.elim (fun h => (hK s h).trans (le_max_left _ _))
        (fun h => (hL s h).trans (le_max_right _ _))⟩
    · intro t ht
      exact ⟨{s | ‖P.R s x‖ ≤ 2 * ‖P.R t x‖},
        nhdsWithin_mono t Icc_subset_Ici_self (P.local_bound ht.1 x),
        _, fun _ h => h⟩
  obtain ⟨K, hK⟩ := hc
  refine ⟨max K 1, fun s => ?_⟩
  rcases le_total s.val b with h|h
  · exact (hK _ ⟨s.property, h⟩).trans (le_max_left _ _)
  · exact (hb _ h).le.trans (le_max_right _ _)

end C0.Ray
end Abel
