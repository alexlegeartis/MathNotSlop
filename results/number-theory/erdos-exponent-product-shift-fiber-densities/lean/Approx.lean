import Uniform
import Means

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

def primeSet (P : ℕ) : Finset ℕ := (range (P+1)).filter Nat.Prime
theorem mem_primeSet {P p : ℕ} : p ∈ primeSet P ↔ p ≤ P ∧ p.Prime := by
  simp [primeSet, Nat.lt_succ_iff]
def modulus (P B : ℕ) : ℕ := ∏ p ∈ primeSet P, p^B
theorem modulus_pos (P B : ℕ) : 0 < modulus P B := by
  unfold modulus
  exact Finset.prod_pos fun p hp => pow_pos (mem_primeSet.mp hp).2.pos _
theorem pow_dvd_modulus {P B p a : ℕ} (hp : p ∈ primeSet P) (ha : a ≤ B) :
    p^a ∣ modulus P B := (pow_dvd_pow _ ha).trans (Finset.dvd_prod_of_mem _ hp)

noncomputable def cap (s P B n : ℕ) : ℝ := W s (fun p : primeSet P => p.val) B n

theorem cap_as_prod (s P B n : ℕ) :
    cap s P B n = ∏ p ∈ primeSet P, ∑ a : Fin B, if p^(a:ℕ) ∣ n then w s a else 0 := by
  unfold cap W
  exact Finset.prod_coe_sort (s := primeSet P) (f := fun p : ℕ => ∑ a : Fin B, if p^(a:ℕ) ∣ n then w s a else 0)

theorem cap_period (s P B : ℕ) : Function.Periodic (cap s P B) (modulus P B) := by
  intro n
  rw [cap_as_prod,cap_as_prod]
  apply Finset.prod_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro a ha
  have hd := pow_dvd_modulus hp a.isLt.le
  have he : p^(a:ℕ) ∣ n + modulus P B ↔ p^(a:ℕ) ∣ n := (Nat.dvd_add_iff_left hd).symm
  simp only [he]

theorem cap_eq {P B n : ℕ} (hn : 0 < n)
    (hbig : ∀ p : ℕ, p.Prime → P < p → ¬ p^2 ∣ n)
    (hsmall : ∀ p ∈ primeSet P, ¬p^B ∣ n) (s : ℕ) :
    cap s P B n = (d0 n : ℝ)^s := by
  rw [cap_as_prod]
  unfold d0
  simp only [Nat.cast_prod, ← Finset.prod_pow]
  calc
    _ = ∏ p ∈ primeSet P, (f (n.factorization p) : ℝ)^s := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := (mem_primeSet.mp hp).2
      have hB : n.factorization p < B :=
        lt_of_not_ge (fun h => hsmall p hp ((hprime.pow_dvd_iff_le_factorization hn.ne').mpr h))
      rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => if p^a ∣ n then w s a else 0)]
      exact local_dvd_sum hn.ne' hprime hB s
    _ = ∏ p ∈ (primeSet P ∪ n.primeFactors), (f (n.factorization p) : ℝ)^s := by
      apply Finset.prod_subset Finset.subset_union_left
      intro p hp hnot
      have hn' := (Finset.mem_union.mp hp).resolve_left hnot
      have hprime := Nat.prime_of_mem_primeFactors hn'
      have hlarge : P < p := by
        by_contra! h
        exact hnot (mem_primeSet.mpr ⟨h,hprime⟩)
      have hval : n.factorization p ≤ 1 := by
        by_contra! h
        exact hbig p hprime hlarge ((hprime.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
      rw [f,max_eq_left hval, Nat.cast_one,one_pow]
    _ = _ := by
      symm
      apply Finset.prod_subset Finset.subset_union_right
      intro p hp hnot
      rw [← Nat.support_factorization] at hnot
      simp [Finsupp.notMem_support_iff.mp hnot,f]

noncomputable def sample (X : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range X).filter fun n => P (n+1)

theorem mem_sample {X n : ℕ} {P : ℕ → Prop} : n ∈ sample X P ↔ n<X ∧ P (n+1) := by
  classical
  rw [sample,Finset.mem_filter,Finset.mem_range]

theorem freq_card (X : ℕ) (P : ℕ → Prop) :
    freq X P = ((sample X P).card:ℝ)/(X:ℝ) := by
  classical
  unfold freq avg ind sample
  rw [← Finset.sum_filter, Finset.sum_const]
  simp

theorem freq_dvd (X d : ℕ) (hd : 0 < d) :
    freq X (fun n => d ∣ n) ≤ 1/(d:ℝ) := by
  classical
  rw [freq_card]
  have he : (sample X (fun n => d∣n)).card = X/d := by
    rw [sample, ← Nat.card_multiples X d]
    congr 1
    ext n
    simp only [Finset.mem_filter]
  rw [he]
  by_cases hX : X=0
  · simp [hX]
  · have hX' : 0 < (X:ℝ) := by positivity
    have hd' : 0 < (d:ℝ) := by positivity
    have hfloor : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
      rw [le_div_iff₀ hd']
      exact_mod_cast Nat.div_mul_le_self X d
    calc
      _ ≤ ((X:ℝ)/(d:ℝ))/(X:ℝ) := div_le_div_of_nonneg_right hfloor hX'.le
      _ = _ := by field_simp

theorem freq_shift_dvd (X k d : ℕ) (hd : 0 < d) :
    freq X (fun m => k < m ∧ d ∣ m-k) ≤ 1/(d:ℝ) := by
  classical
  apply (show freq X (fun m => k < m ∧ d ∣ m-k) ≤ freq X (fun n => d ∣ n) from ?_).trans (freq_dvd _ _ hd)
  rw [freq_card,freq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (sample X (fun m => k < m ∧ d ∣ m-k)).card ≤ (sample X (fun n => d∣n)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n-k)
    · intro n hn
      rw [Finset.mem_coe,mem_sample] at hn ⊢
      dsimp
      exact ⟨by omega,by simpa [show n-k+1=n+1-k by omega] using hn.2.2⟩
    · intro a ha b hb he
      simp only [Finset.mem_coe,mem_sample] at ha hb
      change a-k=b-k at he
      omega
  exact_mod_cast hc

theorem freq_small (X K : ℕ) : freq X (fun n => n ≤ K) ≤ (K:ℝ)/(X:ℝ) := by
  classical
  rw [freq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (sample X (fun n => n≤K)).card ≤ (range K).card := by
    apply Finset.card_le_card
    intro n hn
    rw [mem_sample] at hn
    exact Finset.mem_range.mpr (by omega)
  simpa using (show (((sample X (fun n => n≤K)).card:ℕ):ℝ) ≤ ((range K).card:ℝ) by exact_mod_cast hc)

noncomputable def primeTail (P : ℕ) : ℝ := S2 - ∑ n ∈ range (P+1), (n:ℝ)⁻¹ ^2

theorem primeTail_nonneg (P : ℕ) : 0 ≤ primeTail P := by
  unfold primeTail S2
  exact sub_nonneg.mpr (S2_summable.sum_le_tsum _ (fun n _ => by positivity))

theorem primeTail_vanish : Tendsto primeTail atTop (𝓝 0) := by
  have h := S2_summable.hasSum.tendsto_sum_nat
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => S2 - ∑ i ∈ range (n+1), (i:ℝ)⁻¹^2) atTop (𝓝 (S2-S2)) :=
    tendsto_const_nhds.sub h'
  rw [sub_self] at he
  exact he

theorem primeTail_sums (S : Finset ℕ) (P : ℕ) (hS : ∀ p ∈ S, P < p) :
    ∑ p ∈ S, (p:ℝ)⁻¹^2 ≤ primeTail P := by
  have hd : Disjoint (range (P+1)) S := Finset.disjoint_left.mpr fun p hp hps => by
    have := Finset.mem_range.mp hp
    have := hS p hps
    omega
  have hu := S2_summable.sum_le_tsum (range (P+1) ∪ S) (fun n _ => by positivity)
  rw [Finset.sum_union hd] at hu
  unfold primeTail S2
  linarith

theorem bad_cap_bound (X k P B : ℕ) :
    freq X (fun m => k < m ∧
      ((∃ p : ℕ, p.Prime ∧ P < p ∧ p^2 ∣ m-k) ∨ ∃ p ∈ primeSet P, p^B ∣ m-k))
    ≤ primeTail P + (P+1:ℝ)/(2:ℝ)^B := by
  apply (freq_mono X (Q := fun m =>
    (∃ p ∈ (range (X+1)).filter (fun p => p.Prime ∧ P < p), k<m ∧ p^2∣m-k) ∨
    ∃ p ∈ primeSet P, k<m ∧ p^B ∣ m-k) (by
      intro m hm hmX h
      rcases h.2 with ⟨p,hp,hP,hd⟩ | ⟨p,hp,hd⟩
      · left
        refine ⟨p,?_,h.1,hd⟩
        simp only [Finset.mem_filter,Finset.mem_range]
        have hle := Nat.le_of_dvd (by omega : 0<m-k) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
        exact ⟨by omega,hp,hP⟩
      · exact Or.inr ⟨p,hp,h.1,hd⟩)).trans
  apply (freq_union _ _ _).trans
  apply _root_.add_le_add
  · apply (freq_union_fin _ _ _).trans
    apply (Finset.sum_le_sum (g := fun n : ℕ => (n:ℝ)⁻¹^2) ?_).trans (primeTail_sums _ P _)
    · intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      simpa [one_div, inv_pow, Nat.cast_pow] using freq_shift_dvd X k (p^2) (pow_pos hpp.1.pos _)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.2
  · apply (freq_union_fin _ _ _).trans
    calc
      _ ≤ ∑ p ∈ primeSet P, (1:ℝ)/(2:ℝ)^B := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (mem_primeSet.mp hp).2
        apply (freq_shift_dvd X k (p^B) (pow_pos hpp.pos _)).trans
        rw [Nat.cast_pow]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpp.two_le) _
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hcard := Finset.card_le_card (Finset.filter_subset Nat.Prime (range (P+1)))
        simp only [Finset.card_range] at hcard
        unfold primeSet
        have hcard' : (((range (P+1)).filter Nat.Prime).card:ℝ) ≤ P+1 := by exact_mod_cast hcard
        calc
          _ ≤ (P+1:ℝ) * ((1:ℝ)/(2:ℝ)^B) := mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = _ := by ring

end ErdosShift
