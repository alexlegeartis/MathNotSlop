import Coefficients
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Set
open scoped ENNReal
namespace KoldobskySplit

def spansLattice {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  Submodule.span ℝ (liftZ '' {x : Fin d → ℤ | liftZ x ∈ K}) = ⊤

def CoversAt {d : ℕ} (K : Set (Fin d → ℝ)) (r : ℝ) : Prop :=
  ∀ x : Fin d → ℝ, ∃ z : Fin d → ℤ, ∃ y ∈ K, x = liftZ z + r • y

/-- Named literature inputs. No field states the Koldobsky conclusion.
The symmetric flatness form is the standard John-position consequence of
Banaszczyk's Euclidean transference, using the lattice width definition. -/
structure PublishedInputs where
  regev : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d →
    ∀ K : Set (Fin d → ℝ), IsSymmetricBody K →
      ∃ (T : ℝ) (u : Fin d → ℤ), 0 < T ∧ u ≠ 0 ∧ T^(d-1) = (volume K).toReal ∧
        min 1 (c/((d:ℝ)*T)) * (latticeCount K : ℝ) ≤ (sectionCount (dotLin u) K : ℝ)
  minkowskiII : ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Fin d → ℝ), IsSymmetricBody K →
    spansLattice K → (2:ℝ)^d ≤ (d.factorial : ℝ)*(volume K).toReal
  freyerHenk : ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Fin d → ℝ), IsSymmetricBody K →
    ∀ u : Fin d → ℤ, u ≠ 0 →
      (∀ a : Fin d → ℤ, a ≠ 0 → supportOf K (liftZ u) ≤ supportOf K (liftZ a)) →
      (2*supportOf K (liftZ u))^d ≤ (d.factorial : ℝ)*(8/Real.pi)^d*(volume K).toReal
  johnBanaszczyk : ∀ (d : ℕ), 0 < d → ∀ K : Set (Fin d → ℝ), IsSymmetricBody K →
    ∀ t : ℝ, 0 ≤ t → (∀ a : Fin d → ℤ, a ≠ 0 → t ≤ 2*supportOf K (liftZ a)) →
      ∃ r : ℝ, 0 ≤ r ∧ CoversAt K r ∧ r*t ≤ (d:ℝ)*Real.sqrt d
  freyerLucas : ∀ (d : ℕ), 0 < d → ∀ K : Set (Fin d → ℝ), IsSymmetricBody K →
    ∀ r : ℝ, 0 ≤ r → CoversAt K r →
      ((latticeCount K : ℝ) ≤ (1+r)^d*(volume K).toReal) ∧
      (r ≤ 1 → (1-r)^d*(volume K).toReal ≤ (latticeCount K : ℝ))
  brunn : ∀ (n : ℕ), 0 < n → ∀ S : Set (ℝ × (Fin n → ℝ)), IsSymmetricBody S →
    ∀ t, volume (fiber S t) ≤ volume (fiber S 0)

theorem koldobsky_linear_upper (I : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d →
     ∀ K : Set (Fin d → ℝ), IsSymmetricBody K → spansLattice K →
      ∀ M : ℝ, 0 ≤ M → M^d = (volume K).toReal →
       ∃ u : Fin d → ℤ, u ≠ 0 ∧
         (latticeCount K : ℝ) ≤ C*d*M*(sectionCount (dotLin u) K : ℝ) := by
  obtain ⟨c,hc,hR⟩ := I.regev
  refine ⟨max 9 (16/c), lt_of_lt_of_le (by norm_num : (0:ℝ)<9) (le_max_left _ _), ?_⟩
  intro d hd K hK hspan M hM hMpow
  have hdpos : 0 < d := by omega
  by_cases hcap : M ≤ 4^d
  · obtain ⟨T,u,hT,hu,hTpow,hG⟩ := hR d hd K hK
    have hmass := unit_scaled_mass hdpos hM (hMpow ▸ I.minkowskiII d hd K hK hspan)
    exact ⟨u,hu,moderate_count_bound hd hc hM hT (by positivity) (by positivity)
      (by linarith) hcap (hTpow.trans hMpow.symm) hG⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
    have hnpos : 0 < n := by omega
    let d := n+1
    have hdreal : (0:ℝ) < d := by exact_mod_cast hdpos
    have hdsqrt : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 hdreal
    obtain ⟨u,z,hu,hz,hmin,hslab⟩ :=
      shortest_for_body n K hK.compact hK.convex hK.sym hK.interior_nonempty
    let w := 2*supportOf K (liftZ u)
    have hzeroK : (0 : Fin d → ℝ) ∈ K := by
      obtain ⟨r,hr,hball⟩ := origin_ball K hK.convex hK.sym hK.interior_nonempty
      exact hball (Metric.mem_ball_self hr)
    have hsup0 : 0 ≤ supportOf K (liftZ u) := by
      have h := (supportOf_lub K hK.compact ⟨0,hzeroK⟩ (liftZ u)).1
        (mem_image_of_mem (dotLin _) hzeroK)
      simpa using h
    have hw : 0 ≤ w := by change 0 ≤ 2*supportOf K (liftZ u); positivity
    have hsdiv : w/2 = supportOf K (liftZ u) := by dsimp [w]; ring
    have hS : ∀ x ∈ K, dotLin (liftZ u) x ∈ Icc (-w/2) (w/2) := by
      intro x hx
      rw [neg_div,hsdiv]
      exact hslab x hx
    refine ⟨u,hu,?_⟩
    by_cases hw2 : w^2 ≤ 64*(d:ℝ)^5
    · letI := finite_section_of_compact K hK.compact (dotLin u)
      have hD (x : Fin d → ℤ) (hx : liftZ x ∈ K) :
          (dotLin u x : ℝ) ∈ Icc (-w/2) (w/2) := by
        have hcast : ((dotLin u x : ℤ) : ℝ) = dotLin (liftZ u) (liftZ x) := by
          simp [liftZ]
        rw [hcast]
        exact hS _ hx
      exact (small_width_count hd K hK.convex hK.sym _ w M hw (le_of_not_ge hcap) hw2 hD).trans
        (by gcongr; exact le_max_left _ _)
    · let e := squareChart n (dotLin u) z hz
      let S := productChart e '' K
      let B := fiber S 0
      have hSb : IsSymmetricBody S := chart_image_body e K hK
      have hBb : IsSymmetricBody B := chart_section_body e K hK
      obtain ⟨μ,hμ0,hμC,hμt⟩ := I.johnBanaszczyk d hdpos K hK w hw (fun a ha => by
        dsimp [w]
        exact mul_le_mul_of_nonneg_left (hmin a ha) (by norm_num))
      obtain ⟨ν,hν0,hνC,hνt⟩ := I.johnBanaszczyk n hnpos B hBb (w/2) (by positivity)
        (fun a ha => by
          have h := actual_chart_half K hK.compact hK.convex hK.sym hK.interior_nonempty u z hz hmin a ha
          change supportOf K (liftZ u)/2 ≤ supportOf B (liftZ a) at h
          rw [hsdiv]
          linarith)
      have hwlarge := width_threshold hdpos hw (le_of_not_ge hw2)
      have hμd : (d:ℝ)*μ ≤ 1/8 := by
        by_contra! h
        have H := mul_lt_mul_of_pos_right h (show 0 < (8:ℝ)*d*Real.sqrt d by positivity)
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hwlarge hμ0).trans hμt)) (by nlinarith only [H])
      have hNd : (n:ℝ) ≤ d := by exact_mod_cast Nat.le_succ n
      have hNR : (n:ℝ)*Real.sqrt n ≤ d*Real.sqrt d :=
        mul_le_mul hNd (Real.sqrt_le_sqrt hNd) (Real.sqrt_nonneg _) hdreal.le
      have hνd : (d:ℝ)*ν ≤ 1/4 := by
        by_contra! h
        have H := mul_lt_mul_of_pos_right h (show 0 < (4:ℝ)*d*Real.sqrt d by positivity)
        have H' := mul_le_mul_of_nonneg_left hwlarge hν0
        have H'' := hνt.trans hNR
        nlinarith only [H,H',H'']
      have hν1 : ν ≤ 1 := by
        have hD : (1:ℝ) ≤ d := by exact_mod_cast hdpos
        have H := mul_le_mul_of_nonneg_right hD hν0
        linarith
      have hνn : (n:ℝ)*ν ≤ 1/4 :=
        (mul_le_mul_of_nonneg_right hNd hν0).trans hνd
      have hU := (I.freyerLucas d hdpos K hK μ hμ0 hμC).1.trans
        (mul_le_mul_of_nonneg_right (coeff_upper hμ0 hμd) ENNReal.toReal_nonneg)
      have hL := (mul_le_mul_of_nonneg_right (coeff_lower hν1 hνn) ENNReal.toReal_nonneg).trans
        ((I.freyerLucas n hnpos B hBb ν hν0 hνC).2 hν1)
      have hwide := large_width_count u z hz K hK.compact.isClosed.measurableSet w hw hS
        hK.compact.measure_ne_top hBb.compact.measure_ne_top (I.brunn n hnpos S hSb) hU hL
      have hk0 : 0 ≤ (8:ℝ)/Real.pi := by positivity
      have hk3 : (8:ℝ)/Real.pi ≤ 3 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
      have hFW := I.freyerHenk d hd K hK u hu hmin
      rw [← hMpow] at hFW
      have hwD := width_bound_from_power hd hM hk0 hk3 hFW
      calc
        (latticeCount K : ℝ) ≤ (32/21 : ℝ) * w * (sectionCount (dotLin u) K : ℝ) := hwide
        _ ≤ (32/21 : ℝ) * (3*d*M) * (sectionCount (dotLin u) K : ℝ) := by gcongr
        _ ≤ _ := by
          have h9 : (32/7 : ℝ) ≤ max 9 (16/c) := (by norm_num : (32/7 : ℝ) ≤ 9).trans (le_max_left _ _)
          calc
            _ = (32/7 : ℝ)*d*M*(sectionCount (dotLin u) K : ℝ) := by ring
            _ ≤ _ := by gcongr

#print axioms koldobsky_linear_upper
end KoldobskySplit
