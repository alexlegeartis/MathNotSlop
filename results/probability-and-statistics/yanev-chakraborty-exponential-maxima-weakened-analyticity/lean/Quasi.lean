import Assembly
open MeasureTheory Set Filter
noncomputable section
namespace Maxima

theorem no_lead_any {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {p A : ℝ}
    (hp : 0 < p) (hf0 : f 0=p) (hg0 : g 0=p) (hA : 0 < A)
    (eqf : IdAt m (r+1) f A) (eqg : IdAt m (r+1) g A)
    {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : b≠0)
    (small : SmallAt (fun t=>f t-g t-b*t^k) k) : False := by
  have he : 0 < |b|/2 := div_pos (abs_pos.mpr hb) (by norm_num)
  obtain ⟨δ,hδ,hh⟩ := small _ he
  let L := min A (δ/2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLA : L ≤ A := min_le_left _ _
  have hLd : L < δ := (min_le_right A (δ/2)).trans_lt (by linarith)
  have hfL : IdAt m (r+1) f L := fun z hz hzb=>eqf z hz (hzb.trans hLA)
  have hgL : IdAt m (r+1) g L := fun z hz hzb=>eqg z hz (hzb.trans hLA)
  rcases hb.lt_or_gt with hn|hb'
  · have hord (t : ℝ) (ht : t∈Icc (0:ℝ) L) : f t ≤ g t := by
      by_cases h0 : t=0
      · simp [h0,hf0,hg0]
      have h := hh t (lt_of_le_of_ne ht.1 (Ne.symm h0)) (ht.2.trans_lt hLd)
      rw [abs_of_neg hn,abs_le] at h
      nlinarith [mul_neg_of_neg_of_pos hn (pow_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) k)]
    have sm : SmallAt (fun t=>g t-f t-(-b)*t^k) k := by
      intro ε he
      obtain ⟨u,hu,hh⟩ := small ε he
      refine ⟨u,hu,?_⟩
      intro t ht htu
      have h := hh t ht htu
      change |g t-f t-(-b)*t^k| ≤ ε*t^k
      rw [show g t-f t-(-b)*t^k= -(f t-g t-b*t^k) by ring,abs_neg]
      exact h
    exact no_lead hm r hg hf hp hg0 hf0 hL hord hgL hfL hk (neg_ne_zero.mpr hb) sm
  · have hord (t : ℝ) (ht : t∈Icc (0:ℝ) L) : g t ≤ f t := by
      by_cases h0 : t=0
      · simp [h0,hf0,hg0]
      have h := hh t (lt_of_le_of_ne ht.1 (Ne.symm h0)) (ht.2.trans_lt hLd)
      rw [abs_of_pos hb',abs_le] at h
      nlinarith [mul_pos hb' (pow_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) k)]
    exact no_lead hm r hf hg hp hf0 hg0 hL hord hfL hgL hk hb small

theorem coeff_vanish {a : ℕ → ℝ} {h : ℝ → ℝ} {K : ℕ}
    (h0 : a 0=0) (h1 : a 1=0)
    (tay : ∀ j ≤ K, SmallAt (fun x=>h x-∑ i∈Finset.range (j+1),a i*x^i) j)
    (exclude : ∀ j, 2≤j → j≤K → ∀ b : ℝ, b≠0 →
      SmallAt (fun x=>h x-b*x^j) j → False) :
    ∀ j ≤ K, a j=0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hj2 : 2≤j
    · by_contra hn
      apply exclude j hj2 hj _ hn
      have aux (x : ℝ) : ∑ i∈Finset.range j,a i*x^i=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have h := Finset.mem_range.mp hi
        rw [ih i h (h.le.trans hj),zero_mul]
      simpa only [Finset.sum_range_succ,aux,zero_add] using tay j hj
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact h0
      · exact h1

theorem all_jets {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hp : 0 < f 0)
    (hfd : ∀ K : ℕ, ContDiffOn ℝ K f (Icc 0 A))
    (ident : RawId m (r+1) f) (j : ℕ) :
    iteratedDerivWithin j f (Icc 0 A) 0 =
      iteratedDerivWithin j (expo (f 0) (slope f A)) (Icc 0 A) 0 := by
  let K := max 1 j
  let d := m+r+1
  let F := clip A f
  let G := expo (f 0) (slope f A)
  let L := A/(d:ℝ)
  have hd : 0 < (d:ℝ) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hLd : (d:ℝ)*L ≤ A := by dsimp [L]; field_simp <;> norm_num
  have hFC := clip_cont hA.le (hfd 1).continuousOn
  have hGC := expo_cont (f 0) (slope f A)
  have hFd : ContDiffOn ℝ K F (Icc 0 A) := clip_diff hA (hfd K)
  have hGd : ContDiffOn ℝ K G (Icc 0 A) := (expo_diff _ _ _).contDiffOn
  have hF0 : F 0=f 0 := (clip_eq f 0 ⟨le_rfl,hA.le⟩).symm
  have hG0 : G 0=f 0 := by simp [G,expo]
  have hG1 : derivWithin G (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0 := by
    have hh := (expo_deriv_zero (f 0) (slope f A)).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt (show (0:ℝ)∈Icc 0 A from ⟨le_rfl,hA.le⟩))
    change derivWithin G (Icc 0 A) 0 = (f 0)*slope f A at hh
    rw [hh,slope]; field_simp
  have hF1 : derivWithin F (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0 := clip_deriv hA
  have idF : IdAt m (r+1) F L := clip_id hm hLd (raw_to_id hm ident L)
  have idG : IdAt m (r+1) G L := expo_id m (r+1) hm _ _ _
  have hfg0 : F 0=G 0 := hF0.trans hG0.symm
  have hfg1 : derivWithin F (Icc 0 A) 0=derivWithin G (Icc 0 A) 0 := hF1.trans hG1.symm
  have hcoeff := zero_coeffs hA (le_max_left 1 j) hFd hGd hfg0 hfg1
  have tay := taylor_all hA (hFd.sub hGd)
  have hv := coeff_vanish hcoeff.1 hcoeff.2 tay
    (fun j hj _ b hb hsmall => no_lead_any hm r hFC hGC hp hF0 hG0 hL idF idG hj hb hsmall)
      j (le_max_right 1 j)
  unfold coeff at hv
  have hd0 : iteratedDerivWithin j (fun t=>F t-G t) (Icc 0 A) 0=0 :=
    (div_eq_zero_iff.mp hv).resolve_right (by positivity)
  have hmem : (0:ℝ)∈Icc 0 A := ⟨le_rfl,hA.le⟩
  have hsub := iteratedDerivWithin_sub hmem (uniqueDiffOn_Icc hA)
    ((hFd.of_le (by exact_mod_cast (le_max_right 1 j))).contDiffWithinAt hmem)
    ((hGd.of_le (by exact_mod_cast (le_max_right 1 j))).contDiffWithinAt hmem)
  change iteratedDerivWithin j (fun t=>F t-G t) (Icc 0 A) 0 = _ at hsub
  rw [hd0] at hsub
  have hF := iteratedDerivWithin_congr (n:=j) (fun t ht=>clip_eq f t ht) hmem
  rw [hF]
  exact sub_eq_zero.mp hsub.symm

def QuasiUnique (C : (ℝ→ℝ)→Prop) (A : ℝ) : Prop :=
  ∀ f g : ℝ→ℝ, C f → C g →
    (∀ j : ℕ, iteratedDerivWithin j f (Icc 0 A) 0=iteratedDerivWithin j g (Icc 0 A) 0) →
    ∃ B, 0 < B ∧ LocalEq f g B

theorem quasi_characterization (titch : TitchmarshPrior) {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    {f : ℝ → ℝ} (pdf : Pdf f) (hp : 0 < f 0)
    {A : ℝ} (hA : 0 < A) (hf : ∀ K : ℕ, ContDiffOn ℝ K f (Icc 0 A))
    {C : (ℝ→ℝ)→Prop} (hq : QuasiUnique C A) (hcf : C f)
    (hcg : C (expo (f 0) (slope f A))) (ident : RawId m (r+1) f) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] (fun x=>f 0*Real.exp (-(f 0)*x)) := by
  obtain ⟨B,hB,hEq⟩ := hq f (expo (f 0) (slope f A)) hcf hcg
    (all_jets hm r hA hp hf ident)
  have hlocal : LocalAE f (expo (f 0) (slope f A)) B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hEq t ht
  have hglobal := propagate titch hm r (pdf_loc pdf) hp hB ident hlocal
  have hrate := normalize_expo pdf hp hglobal
  rw [hrate] at hglobal
  exact hglobal

end Maxima
