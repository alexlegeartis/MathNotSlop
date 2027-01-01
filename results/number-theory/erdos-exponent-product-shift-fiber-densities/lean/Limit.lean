import Approx

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

theorem period_times {α : Type*} (a : ℕ → α) (L : ℕ) (h : Function.Periodic a L) (v n : ℕ) :
    a (n+L*v) = a n := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

noncomputable def capOffsets (P B K m : ℕ) : Finset ℕ := by
  classical
  exact (range (K+1)).filter fun k =>
    0 < k ∧ cap 1 P B (m+modulus P B*(K+1)-k) = (k:ℝ)

theorem mem_capOffsets {P B K m k : ℕ} : k ∈ capOffsets P B K m ↔
    k<K+1 ∧ 0<k ∧ cap 1 P B (m+modulus P B*(K+1)-k) = (k:ℝ) := by
  classical
  rw [capOffsets,Finset.mem_filter,Finset.mem_range]

theorem capOffsets_period (P B K : ℕ) :
    Function.Periodic (capOffsets P B K) (modulus P B) := by
  intro m
  ext k
  simp only [mem_capOffsets]
  by_cases hk : k<K+1
  · have hL : 0 < modulus P B := modulus_pos _ _
    have hmul : K+1 ≤ modulus P B*(K+1) := by
      simpa using Nat.mul_le_mul_right (K+1) (show 1 ≤ modulus P B by omega)
    have he : m+modulus P B+modulus P B*(K+1)-k =
      m+modulus P B*(K+1)-k+modulus P B := by omega
    rw [he,cap_period]
  · simp [hk]

def capBad (P B m k : ℕ) : Prop :=
  k < m ∧ ((∃ p : ℕ, p.Prime ∧ P < p ∧ p^2 ∣ m-k) ∨ ∃ p ∈ primeSet P, p^B ∣ m-k)

theorem capOffsets_eq {P B K m : ℕ} (hm : K<m)
    (hbad : ∀ k ∈ range (K+1), ¬capBad P B m k) :
    capOffsets P B K m = offsets m K := by
  ext k
  rw [mem_capOffsets,mem_offsets]
  by_cases hk : k<K+1
  · have hkm : k<m := by omega
    have hc : cap 1 P B (m-k) = (d0 (m-k):ℝ) := by
      have hh := hbad k (Finset.mem_range.mpr hk)
      have hbig (p : ℕ) (hpp : p.Prime) (hp : P<p) : ¬ p^2∣m-k :=
        fun hd => hh ⟨hkm,Or.inl ⟨p,hpp,hp,hd⟩⟩
      have hsmall (p : ℕ) (hp : p∈primeSet P) : ¬ p^B∣m-k :=
        fun hd => hh ⟨hkm,Or.inr ⟨p,hp,hd⟩⟩
      simpa using cap_eq (by omega : 0<m-k) hbig hsmall 1
    have he : m+modulus P B*(K+1)-k = (m-k)+modulus P B*(K+1) := by omega
    rw [he,period_times _ _ (cap_period 1 P B),hc]
    simp [hk,isMatch,hkm]
  · simp [hk]

theorem cap_choice (K : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ P B : ℕ, ((K+1:ℕ):ℝ)*(primeTail P + (P+1:ℝ)/(2:ℝ)^B) ≤ ε := by
  let δ : ℝ := ε/(2*(K+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨P,hP⟩ := Metric.tendsto_atTop.mp primeTail_vanish δ hδ
  have ht := hP P le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (primeTail_nonneg P)] at ht
  have hu : Tendsto (fun B : ℕ => (P+1:ℝ)/(2:ℝ)^B) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)<1)).const_mul (P+1:ℝ)
    simpa [div_eq_mul_inv,div_pow] using hh
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp hu δ hδ
  have hv := hB B le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hv
  refine ⟨P,B,?_⟩
  have he : (K+1:ℝ)* (δ+δ) = ε := by
    dsimp [δ]
    field_simp
    ring
  norm_cast
  push_cast
  rw [← he]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem finite_pattern_density (K : ℕ) (E : ℕ → Prop) (L : ℕ) (hL : 0<L)
    (hE : ∀ n, E (n+L) ↔ E n) (U : Set (Finset ℕ)) :
    ∃ b, HasDensity (fun m => E m ∧ offsets m K ∈ U) b := by
  classical
  apply density_from_approximations
  intro ε hε
  obtain ⟨P,B,hPB⟩ := cap_choice K (show 0<ε/2 by positivity)
  let Q : ℕ → Prop := fun m => E m ∧ capOffsets P B K m ∈ U
  have hL' := modulus_pos P B
  have hP' : ∀ m, Q (m+L*modulus P B) ↔ Q m := by
    intro m
    have e1 : Function.Periodic E L := fun n => propext (hE n)
    have e2 := period_times _ _ (capOffsets_period P B K) L m
    dsimp [Q]
    rw [period_times _ _ e1]
    rw [Nat.mul_comm L (modulus P B),e2]
  refine ⟨Q, freq (L*modulus P B) Q,freq_periodic Q _ (by positivity) hP',?_⟩
  have hv : Tendsto (fun X : ℕ => (K:ℝ)/(X:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv (ε/2) (by positivity)
  apply eventually_atTop.mpr
  refine ⟨N,fun X hX => ?_⟩
  apply freq_close
  have hbad : freq X (fun m => ¬((E m ∧ offsets m K ∈ U) ↔ Q m)) ≤
      freq X (fun m => m≤K ∨ ∃ k∈range (K+1), capBad P B m k) :=
    freq_mono _ (by
      intro m hm hmX hdiff
      by_contra! h
      have he := capOffsets_eq h.1 h.2
      exact hdiff (by simp [Q,he]))
  apply hbad.trans
  apply (freq_union _ _ _).trans
  have h₁ := freq_small X K
  have h₂ : freq X (fun m => ∃ k∈range (K+1),capBad P B m k) ≤
      ((K+1:ℕ):ℝ)*(primeTail P+(P+1:ℝ)/(2:ℝ)^B) := by
    apply (freq_union_fin _ _ _).trans
    calc
      _ ≤ ∑ k∈range (K+1), (primeTail P+(P+1:ℝ)/(2:ℝ)^B) :=
        Finset.sum_le_sum fun k hk => bad_cap_bound X k P B
      _ = _ := by simp [nsmul_eq_mul]; ring
  have h₃ := hN X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h₃
  linarith

theorem trunc_density (K i : ℕ) : ∃ b, HasDensity (fun m => trunc m K=i) b := by
  obtain ⟨b,hb⟩ := finite_pattern_density K (fun _ => True) 1 (by decide)
    (fun _ => Iff.rfl) {s | s.card=i}
  exact ⟨b,by simpa [trunc] using hb⟩

def late (m K : ℕ) : Prop := ∃ k > K, isMatch m k

theorem late_freq_image (K X : ℕ) :
    freq X (fun m => late m K) ≤ freq X (fun n => K<d0 n) := by
  classical
  rw [freq_card,freq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (sample X (fun m => late m K)).card ≤ (sample X (fun n => K<d0 n)).card := by
    apply (Finset.card_le_card (t := (sample X (fun n => K<d0 n)).image (fun n => shift (n+1)-1)) ?_).trans Finset.card_image_le
    intro m hm
    rw [mem_sample] at hm
    obtain ⟨k,hk,hk0,hk1,hk2⟩ := hm.2
    rw [Finset.mem_image]
    refine ⟨m-k,?_,?_⟩
    · rw [mem_sample]
      have he : m-k+1 = m+1-k := by omega
      exact ⟨by omega,by simpa [he,hk2] using hk⟩
    · unfold shift
      rw [show m-k+1=m+1-k by omega,hk2]
      omega
  exact_mod_cast hc

theorem tail_freq (s K X : ℕ) : freq X (fun n => K<d0 n) ≤ boundC s/(K+1:ℝ)^s := by
  have hK : 0 < (K+1:ℝ)^s := by positivity
  have h₀ : freq X (fun n => K<d0 n) ≤ avg X (fun n => (d0 n:ℝ)^s/(K+1:ℝ)^s) := by
    apply avg_mono
    intro n hn hX
    by_cases h : K<d0 n
    · rw [ind_eq_one h,le_div_iff₀ hK,one_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show K+1≤d0 n by omega)) _
    · rw [ind_eq_zero h]
      positivity
  apply h₀.trans
  have he : avg X (fun n => (d0 n:ℝ)^s/(K+1:ℝ)^s) =
    avg X (fun n => (d0 n:ℝ)^s)/(K+1:ℝ)^s := by
    unfold avg; rw [← Finset.sum_div]; ring
  rw [he]
  apply div_le_div_of_nonneg_right _ hK.le
  unfold avg
  by_cases hX : X=0
  · simp [hX]; exact (boundC_pos _).le
  · apply (div_le_iff₀ (by positivity : 0<(X:ℝ))).mpr
    simpa [mul_comm] using uniform_moment s X

theorem late_freq_bound (s K X : ℕ) :
    freq X (fun m => late m K) ≤ boundC s/(K+1:ℝ)^s :=
  (late_freq_image _ _).trans (tail_freq _ _ _)

theorem no_late_eq {m K : ℕ} (h : ¬late m K) : R m = trunc m K :=
  trunc_eq_of_no_late _ _ (fun k hk hm => h ⟨k,hk,hm⟩)

theorem trunc_le_K (m K : ℕ) : trunc m K ≤ K := by
  classical
  unfold trunc
  have hc : (offsets m K).card ≤ (Finset.Icc 1 K).card := by
    apply Finset.card_le_card
    intro k hk
    rw [mem_offsets,isMatch] at hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simpa using hc

theorem R_density (i : ℕ) : ∃ b, HasDensity (fun m => R m=i) b := by
  classical
  apply density_from_approximations
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (boundC 1/ε)
  obtain ⟨b,hb⟩ := trunc_density K i
  refine ⟨_,b,hb,Eventually.of_forall (fun X => ?_)⟩
  apply freq_close
  apply (freq_mono X (Q := fun m => late m K) (fun m hm hX hn => by
    by_contra! h
    exact hn (by rw [no_late_eq h]))).trans
  apply (late_freq_bound 1 K X).trans
  rw [pow_one,div_le_iff₀ (by positivity : 0<(K+1:ℝ))]
  have hh := (div_lt_iff₀ hε).mp hK
  nlinarith

noncomputable def beta (i : ℕ) : ℝ := Classical.choose (R_density i)
theorem beta_density (i : ℕ) : HasDensity (fun m => R m=i) (beta i) :=
  Classical.choose_spec (R_density i)
theorem beta_nonneg (i : ℕ) : 0 ≤ beta i := density_nonneg (beta_density i)

theorem freq_complement (X : ℕ) (hX : 0<X) (P : ℕ → Prop) :
    freq X P + freq X (fun m => ¬P m) = 1 := by
  unfold freq
  rw [← avg_add]
  calc
    _ = avg X (fun _ => 1) := by
      congr 1
      funext n
      by_cases h : P n <;> simp [ind,h]
    _ = _ := avg_const _ hX.ne' _

theorem freq_Rle_sum (X K : ℕ) :
    freq X (fun m => R m≤K) = ∑ i∈range (K+1),freq X (fun m => R m=i) := by
  unfold freq
  rw [← avg_sum]
  congr 1
  funext n
  by_cases h : R n≤K
  · rw [ind_eq_one h]
    symm
    rw [Finset.sum_eq_single (R n)]
    · exact ind_eq_one rfl
    · intro i hi hne
      exact ind_eq_zero fun he => hne he.symm
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [ind_eq_zero h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    apply ind_eq_zero
    intro he
    have := Finset.mem_range.mp hi
    omega

theorem beta_partial_bounds (K : ℕ) :
    1-boundC 1/(K+1:ℝ) ≤ ∑ i∈range (K+1),beta i ∧ ∑ i∈range (K+1),beta i ≤ 1 := by
  have ht : Tendsto (fun X => ∑ i∈range (K+1),freq X (fun m => R m=i)) atTop
      (𝓝 (∑ i∈range (K+1),beta i)) := tendsto_finset_sum _ (fun i _ => beta_density i)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    rw [← freq_Rle_sum]
    have h := freq_complement X hX (fun m => R m≤K)
    have hb : freq X (fun m => ¬R m≤K) ≤ boundC 1/(K+1:ℝ) := by
      apply (freq_mono X (Q := fun m => late m K) (fun m hm hmX hn => by
        by_contra! hnot
        exact hn ((no_late_eq hnot).symm ▸ trunc_le_K m K))).trans
      simpa using late_freq_bound 1 K X
    linarith
  · apply le_of_tendsto ht
    exact Eventually.of_forall fun X => by rw [← freq_Rle_sum]; exact freq_le_one X _

theorem beta_hasSum : HasSum beta 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg beta_nonneg _).mpr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (boundC 1/ε+1)
  refine ⟨N,fun K hK => ?_⟩
  have hK0 : 0<K := by
    have hh := div_nonneg (boundC_pos 1).le hε.le
    have hNK : (N:ℝ)≤K := by exact_mod_cast hK
    exact_mod_cast (show 0<(K:ℝ) by linarith)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0.ne'
  obtain ⟨hlo,hhi⟩ := beta_partial_bounds k
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hhi)]
  have he : boundC 1/(k+1:ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity : 0<(k+1:ℝ))).mpr
    have hNK : (N:ℝ) ≤ k+1 := by exact_mod_cast hK
    have hh : boundC 1/ε < (k+1:ℝ) := by linarith
    have := (div_lt_iff₀ hε).mp hh
    nlinarith
  linarith

#print axioms beta_density
#print axioms beta_hasSum
end ErdosShift
