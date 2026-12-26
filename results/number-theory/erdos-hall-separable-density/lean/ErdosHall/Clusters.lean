import ErdosHall.Hit

/-!
Independent repetitions give a bounded ratio with arbitrarily high probability.
Ratios from disjoint prime sets cannot coincide. Subtracting two upper-half
logarithms halves the error, and multiplying two pairs gives a triple.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical
variable {s t : PS}
def Often (P : ℕ → Prop) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ U : PS, Pr U ∧ (∀ p ∈ U, k < p) ∧
    E U (fun t => mark (¬P (radix t))) ≤ ε

lemma radix_union (h : Disjoint s t) : radix (s ∪ t) = radix s * radix t := prod_union h

lemma radix_coprime (hs : Pr s) (ht : Pr t) (h : Disjoint s t) :
    (radix s).Coprime (radix t) := by
  rw [← Nat.disjoint_primeFactors (pr_pos hs).ne' (pr_pos ht).ne',radix,radix,
    Nat.primeFactors_prod hs,Nat.primeFactors_prod ht]
  exact h

lemma radix_bits {N : ℕ} (hs : Pr s) (hN : 0 < N) : radix (bits s N) ∣ N := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd N)
  apply radix_mono
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hs p hp, hd,hN.ne'⟩

lemma disj_cut {k : ℕ} (h : ∀ p ∈ t, max k (s.sup id) < p) : Disjoint s t := by
  exact disjoint_left.mpr fun p hp hp' =>
    (h p hp').not_ge (le_max_of_le_right (le_sup (f := id) hp))

lemma Often.join {P Q R : ℕ → Prop} (hp : Often P) (hq : Often Q)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P a → Q b → R (a*b)) : Often R := by
  intro k ε he
  obtain ⟨s,hs,hk,ha⟩ := hp k (ε/2) (by linarith)
  obtain ⟨t,ht,hl,hb⟩ := hq (max k (s.sup id)) (ε/2) (by linarith)
  have hd := disj_cut hl
  refine ⟨s ∪ t,pr_union hs ht,fun p hh => (mem_union.mp hh).elim (hk p)
    (fun h' => (le_max_left _ _).trans_lt (hl p h')),?_⟩
  rw [E_union hd]
  trans E s (fun u => mark (¬ P (radix u)) + E t (fun v => mark (¬ Q (radix v))))
  · apply E_mono
    intro u hu
    rw [← E_const t (mark (¬ P (radix u))),← E_add]
    apply E_mono
    intro v hv
    have hd' := hd.mono hu hv
    rw [radix_union hd']
    by_cases hh : P (radix u) ∧ Q (radix v)
    · rw [mark_no (not_not.mpr (h _ _ (pr_pos (hs.sub hu)) (pr_pos (ht.sub hv))
        (radix_coprime (hs.sub hu) (ht.sub hv) hd') hh.1 hh.2))]
      exact add_nonneg (mark_nonneg _) (mark_nonneg _)
    unfold mark
    split_ifs <;> norm_num
    all_goals grind
  rw [E_add,E_const]
  linarith

lemma Often.transfer {P : ℕ → Prop} (hp : Often P) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N in atTop, mean N (fun n =>
      mark (¬∃ a : ℕ, 0 < a ∧ a ≤ M ∧ a ∣ n ∧ P a)) ≤ ε := by
  obtain ⟨s,hs,_,h⟩ := hp 0 (ε/2) (by linarith)
  refine ⟨radix s,pr_pos hs,?_⟩
  filter_upwards [(mean_bits hs (fun t => mark (¬ P (radix t)))).eventually
    (gt_mem_nhds (show E s (fun t => mark (¬ P (radix t))) < ε by linarith))] with N hN
  apply le_trans _ hN.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n hn
  have hb : bits s n ⊆ s := filter_subset ..
  by_cases hq : P (radix (bits s n))
  · have hex : ∃ a : ℕ, 0 < a ∧ a ≤ radix s ∧ a ∣ n ∧ P a :=
      ⟨_,pr_pos (hs.sub hb),Nat.le_of_dvd (pr_pos hs) (radix_mono hb),
        radix_bits hs (mem_Icc.mp hn).1,hq⟩
    rw [mark_no (not_not.mpr hex)]
    exact mark_nonneg _
  rw [mark_yes hq]
  exact mark_le _

namespace Scale
variable (d : Scale)

lemma w_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : d.w a < d.w b ↔ a < b := by
  rw [w,w,div_lt_div_iff_of_pos_right d.pos,log_lt_log_iff (by positivity) (by positivity),
    Nat.cast_lt]

lemma blocks (k n : ℕ) :
    ∃ s : PS, Pr s ∧ (∀ p ∈ s, k < p) ∧
      E s (fun t => mark (¬d.Hit t)) ≤ (1 - 1e-30:ℝ)^n := by
  induction n with
  | zero => exact ⟨∅,by simp [Pr],by simp,by rw [E_empty,pow_zero]; exact mark_le _⟩
  | succ n ih =>
    obtain ⟨s,hs,hk,h⟩ := ih
    let j := max k (s.sup id)
    obtain ⟨t,ht,hl,hb⟩ := d.hit_block (d.w (j+1))
    have hm : ∀ p ∈ t, j < p := fun p hp =>
      lt_trans (Nat.lt_succ_self _) ((d.w_lt (Nat.succ_pos j) (ht p hp).pos).mp (hl p hp))
    have hd := disj_cut hm
    refine ⟨s ∪ t,pr_union hs ht,fun p hp => (mem_union.mp hp).elim (hk p)
      (fun hp' => (le_max_left _ _).trans_lt (hm p hp')),?_⟩
    rw [E_union hd,pow_succ,mul_comm]
    trans E s (fun u => (1 - 1e-30) * mark (¬d.Hit u))
    · apply E_mono
      intro u hu
      by_cases hh : d.Hit u
      · rw [mark_no (not_not.mpr hh),mul_zero,← E_const t 0]
        apply E_mono
        intro v hv
        exact (mark_no (not_not.mpr (hh.mono (pr_union (hs.sub hu) (ht.sub hv))
          subset_union_left))).le
      rw [mark_yes hh,mul_one]
      trans E t (fun v => 1 - mark (d.Hit v))
      · apply E_mono
        intro v hv
        by_cases hy : d.Hit v
        · rw [mark_yes hy,mark_no (not_not.mpr (hy.mono (pr_union (hs.sub hu) (ht.sub hv))
            subset_union_right)), sub_self]
        rw [mark_no hy,sub_zero]
        exact mark_le _
      rw [E_sub,E_const]
      linarith
    rw [E_mul]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

def Pair (r : ℝ) (n : ℕ) : Prop :=
  ∃ a b : ℕ, a ∣ n ∧ b ∣ n ∧ a < b ∧ d.w b - d.w a ≤ r

def Triple (r : ℝ) (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a ∣ n ∧ b ∣ n ∧ c ∣ n ∧ a < b ∧ b < c ∧ d.w c - d.w a ≤ r

lemma pairs4 : Often (d.Pair 4) := by
  intro k ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (1 - 1e-30:ℝ)<1 by norm_num)
  obtain ⟨s,hs,hk,h⟩ := d.blocks k n
  refine ⟨s,hs,hk,le_trans ?_ (h.trans hn.le)⟩
  apply E_mono
  intro u hu
  by_cases hh : d.Hit u
  · obtain ⟨x,hx,h0,h4⟩ := hh
    obtain ⟨a,b,ha,hb,rfl⟩ := (d.mem_signed (hs.sub hu)).mp hx
    have hp := pr_pos (hs.sub hu)
    have hq : d.Pair 4 (radix u) := ⟨b,a,hb,ha,(d.w_lt (Nat.pos_of_dvd_of_pos hb hp)
      (Nat.pos_of_dvd_of_pos ha hp)).mp (by linarith),h4⟩
    rw [mark_no (not_not.mpr hq)]
    exact mark_nonneg _
  rw [mark_yes hh]
  exact mark_le _

lemma halve {r : ℝ} (h : Often (d.Pair r)) : Often (d.Pair (r/2)) := by
  apply h.join h
  rintro m n hm hn hmn ⟨a,b,ha,hb,hab,h₁⟩ ⟨c,e,hc,he,hce,h₂⟩
  have hpa := Nat.pos_of_dvd_of_pos ha hm
  have hpb := Nat.pos_of_dvd_of_pos hb hm
  have hpc := Nat.pos_of_dvd_of_pos hc hn
  have hpe := Nat.pos_of_dvd_of_pos he hn
  by_cases h₃ : d.w b - d.w a ≤ r / 2
  · exact ⟨a,b,dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_left hb _,hab,h₃⟩
  by_cases h₄ : d.w e - d.w c ≤ r / 2
  · exact ⟨c,e,dvd_mul_of_dvd_right hc _,dvd_mul_of_dvd_right he _,hce,h₄⟩
  have hne : a*e ≠ b*c := by
    intro hq
    have hco := (hmn.of_dvd_left hb).of_dvd_right he
    have hd : e ∣ b*c := by rw [← hq]; exact dvd_mul_left ..
    exact hce.not_ge (Nat.le_of_dvd hpc (hco.symm.dvd_of_dvd_mul_left hd))
  rcases lt_or_gt_of_ne hne with hl|hl
  · refine ⟨_,_,mul_dvd_mul ha he,mul_dvd_mul hb hc,hl,?_⟩
    rw [d.w_mul hpb hpc,d.w_mul hpa hpe]
    linarith
  refine ⟨_,_,mul_dvd_mul hb hc,mul_dvd_mul ha he,hl,?_⟩
  rw [d.w_mul hpb hpc,d.w_mul hpa hpe]
  linarith

lemma pairs {r : ℝ} (hr : 0 < r) : Often (d.Pair r) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / 4 by linarith)
    (show (1/2:ℝ) < 1 by norm_num)
  have he (i : ℕ) : Often (d.Pair (4 * (1/2:ℝ)^i)) := by
    induction i with
    | zero => simpa using d.pairs4
    | succ i ih =>
      rw [pow_succ,← mul_assoc,show 4 * (1/2:ℝ)^i * (1/2) = 4 * (1/2:ℝ)^i / 2 by ring]
      exact d.halve ih
  intro k ε hε
  obtain ⟨s,hs,hk,h⟩ := he n k ε hε
  refine ⟨s,hs,hk,le_trans ?_ h⟩
  apply E_mono
  intro t ht
  by_cases hh : d.Pair (4 * (1/2:ℝ)^n) (radix t)
  · obtain ⟨a,b,ha,hb,hab,h₁⟩ := hh
    rw [mark_no (not_not.mpr (show d.Pair r (radix t) from ⟨a,b,ha,hb,hab,by linarith⟩))]
    exact mark_nonneg _
  rw [mark_yes hh]
  exact mark_le _

lemma triples {r : ℝ} (hr : 0 < r) : Often (d.Triple r) := by
  have h := d.pairs (half_pos hr)
  apply h.join h
  rintro m n hm hn _ ⟨a,b,ha,hb,hab,h₁⟩ ⟨c,e,hc,he,hce,h₂⟩
  have hpa := Nat.pos_of_dvd_of_pos ha hm
  have hpb := Nat.pos_of_dvd_of_pos hb hm
  have hpc := Nat.pos_of_dvd_of_pos hc hn
  have hpe := Nat.pos_of_dvd_of_pos he hn
  refine ⟨a*c,b*c,b*e,mul_dvd_mul ha hc,mul_dvd_mul hb hc,mul_dvd_mul hb he,
    Nat.mul_lt_mul_of_pos_right hab hpc,Nat.mul_lt_mul_of_pos_left hce hpb,?_⟩
  rw [d.w_mul hpb hpe,d.w_mul hpa hpc]
  linarith

lemma Triple.dvd {d : Scale} {r : ℝ} {n m : ℕ} (h : d.Triple r n) (hd : n ∣ m) :
    d.Triple r m := by
  obtain ⟨a,b,c,ha,hb,hc,hh⟩ := h
  exact ⟨a,b,c,ha.trans hd,hb.trans hd,hc.trans hd,hh⟩

end Scale
end ErdosHall
