import ABT.Gain

/-! A fixed rectangle family produces good starts. A harmonic potential counts them. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

open scoped Classical

def cutoff : ℕ := 100000000
def J (m : ℕ) := Finset.Icc ((m+1999)/2000) (m/1000)
def T (j : ℕ) := Finset.Icc ((j+1)/2) j
def seeds (m : ℕ) : Finset Ix := (J m).sigma T
def seed (m : ℕ) (i : Ix) : Set Box :=
  band m (2*i.1) 0 0.008 ×ˢ band (2*i.1) i.2 0.99 0.999

lemma seed_indices {m : ℕ} (hm : cutoff ≤ m) {i : Ix} (hi : i ∈ seeds m) :
    100000 ≤ 2*i.1 ∧ 500*(2*i.1) ≤ m ∧ 2*i.1 < m ∧
    10000 ≤ i.2 ∧ 2*i.2 ≤ 2*i.1 ∧ i.2 < 2*i.1 := by
  simp only [seeds, mem_sigma, J, T, Finset.mem_Icc] at hi
  unfold cutoff at hm
  omega

lemma seed_meas (m : ℕ) (i : Ix) : MeasurableSet (seed m i) := (meas_band ..).prod (meas_band ..)

lemma seed_labels {m : ℕ} {i : Ix} {p : Box} (hp : p ∈ seed m i) :
    k₀ m p = 2*i.1 ∧ last m p = i.2 := by
  have a : k₀ m p = 2*i.1 := hp.1.1
  exact ⟨a, by rw [last,a]; exact hp.2.1⟩

lemma seed_good {m : ℕ} (hm : cutoff ≤ m) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 4)
    {i : Ix} (hi : i ∈ seeds m) {p : Box} (hp : p ∈ seed m i) :
    Good (last m p) (finish m e p) := by
  obtain ⟨hk,hk',hkm,hl,hl',-⟩ := seed_indices hm hi
  obtain ⟨a,b⟩ := seed_labels hp
  have m₀ : (100000000:ℝ) ≤ m := by unfold cutoff at hm; exact_mod_cast hm
  have m₁ : 500*(k₀ m p:ℝ) ≤ m := by rw [a]; exact_mod_cast hk'
  have k₁ : (100000:ℝ) ≤ k₀ m p := by rw [a]; exact_mod_cast hk
  have l₁ : 2*(last m p:ℝ) ≤ k₀ m p := by rw [a,b]; exact_mod_cast hl'
  have t : q m p.1 < 0.008 := hp.1.2.2
  have s : q (k₀ m p) p.2 ∈ Set.Ico 0.99 0.999 := by rw [a]; exact hp.2.2
  have u : (p.1:ℝ) ≤ 0.00225 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by linarith)
    unfold q at t; unfold k₀ at m₁
    linarith
  have v : (p.2:ℝ) ≤ 0.51 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k₀ m p by linarith)
    have h := s.2
    unfold q at h; unfold last at l₁
    linarith
  have h₁ : err m e p.1 ≤ 0.017 := by
    unfold err; linarith [mul_le_mul he' u (lo _) (by norm_num)]
  refine ⟨b.symm ▸ hl, ?_, ?_⟩
  · exact le_add_of_nonneg_of_le (mul_nonneg (elo he _) (lo _)) s.1
  · unfold finish err
    have h₂ := mul_le_mul h₁ v (lo _) (by norm_num)
    unfold err at h₂
    linarith [s.2]

lemma seed_mass {m : ℕ} (hm : cutoff ≤ m) :
    η ≤ volume.real (⋃ i ∈ seeds m, seed m i) := by
  have hd : Set.PairwiseDisjoint (↑(seeds m)) (seed m) :=
    pairwise_rect (m := m) (d := 0) fun _ _ _ hp ↦ seed_labels hp
  have h : 100000000 ≤ m := hm
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hJ : m ≤ 2500 * (J m).card := by rw [J, Nat.card_Icc]; omega
  have hj : (m:ℝ) ≤ 2500 * ((J m).card:ℝ) := by exact_mod_cast hJ
  rw [measureReal_biUnion_finset hd (fun i _ ↦ seed_meas m i), seeds, Finset.sum_sigma]
  calc
    _ ≤ ∑ _j ∈ J m, (0.00001:ℝ)/m := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ mp, η]
      linarith
    _ ≤ _ := by
      refine sum_le_sum fun j hmem ↦ ?_
      have ht : 2*j ≤ 4*(T j).card := by rw [T, Nat.card_Icc]; omega
      have ht' : (↑(2*j:ℕ):ℝ) ≤ 4*((T j).card:ℝ) := by exact_mod_cast ht
      have hpos : (0:ℝ) < (↑(2*j:ℕ):ℝ) := by
        rw [J, Finset.mem_Icc] at hmem
        exact_mod_cast (show 0 < 2*j by omega)
      calc
        _ ≤ ∑ _l ∈ T j, 0.008 / (m:ℝ) * (0.009 / (↑(2*j:ℕ):ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
          field_simp
          linarith
        _ = _ := by
          refine sum_congr rfl fun l hl ↦ ?_
          obtain ⟨-,-,hkm,-,-,hlk⟩ := seed_indices (i := ⟨j,l⟩) hm (mem_sigma.mpr ⟨hmem,hl⟩)
          rw [seed, show (volume : Measure Box) = volume.prod volume from rfl,
            measureReal_prod_prod, mass_band hkm le_rfl (by norm_num) (by norm_num),
            mass_band hlk (by norm_num) (by norm_num) (by norm_num)]
          norm_num

def nextMark (m : ℕ) (e : ℝ) (p : Box) := mark (last m p) (finish m e p)
lemma int_nextMark (m : ℕ) (e : ℝ) : Integrable (nextMark m e) := by
  unfold nextMark
  refine abs_int (by fun_prop) fun p ↦ ?_
  rw [abs_of_nonneg (mark_range _ _).1]
  exact (mark_range _ _).2

theorem good_frequency {m : ℕ} (hm : cutoff ≤ m) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 4) :
    η ≤ ∫ p, nextMark m e p := by
  let S := ⋃ i ∈ seeds m, seed m i
  have hs : MeasurableSet S := Finset.measurableSet_biUnion _ fun i _ ↦ seed_meas _ i
  apply (seed_mass hm).trans
  have eq : volume.real S = ∫ p, S.indicator (fun _ ↦ (1:ℝ)) p := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [eq]
  apply integral_mono ((integrable_const _).indicator hs) (int_nextMark m e)
  intro p
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    simp only [S, mem_iUnion, exists_prop] at hp
    obtain ⟨i,hi,hp⟩ := hp
    simp [nextMark,mark,seed_good hm he he' hi hp]
  · rw [indicator_of_notMem hp]; exact (mark_range _ _).1

lemma box_int {f : Box → ℝ} (h : Integrable f) :
    (∫ p, f p) = ∫ u : U, ∫ v : U, f (u,v) := integral_prod f h

lemma int_finish (m : ℕ) {e : ℝ} (he : 0 ≤ e) : Integrable (finish m e) := by
  refine bounded (by fun_prop) (e+2) fun p ↦ ?_
  rw [abs_of_nonneg (finish_nn m he p)]; exact finish_le m he p

lemma mean_finish (m : ℕ) {e : ℝ} (he : 0 ≤ e) : (∫ p, finish m e p) ≤ e/4 + 0.75 := by
  have h := int_finish m he
  rw [box_int h]
  calc
    _ ≤ ∫ u, err m e u / 2 + 1/2 :=
      integral_mono (Integrable.integral_prod_left h)
        (((int_err m e).div_const _).add (integrable_const _))
        (fun u ↦ mean_err (step m u) (err m e u))
    _ ≤ _ := by
      rw [integral_add ((int_err m e).div_const _) (integrable_const _), integral_div,
        integral_const]
      simp; linarith [mean_err m e]

lemma int_lastH (m : ℕ) : Integrable (fun p ↦ H (last m p)) := by
  refine bounded ((measurable_of_countable H).comp
    (show Measurable (fun p ↦ last m p) by fun_prop)) (H m) fun p ↦ ?_
  change |H (last m p)| ≤ _
  rw [abs_of_nonneg (H_nn _)]
  exact H_mono ((last_le m p).trans (step_le m p.1))

lemma drift_pair (m : ℕ) : H m - 2 ≤ ∫ p, H (last m p) := by
  have h := int_lastH m
  rw [box_int h]
  calc
    _ ≤ ∫ u, H (step m u) - 1 := by
      rw [integral_sub (int_H _) (integrable_const _), integral_const]
      simp; linarith [drift m]
    _ ≤ _ := integral_mono ((int_H _).sub (integrable_const _))
      (Integrable.integral_prod_left h) (fun u ↦ drift (step m u))

end ABT
