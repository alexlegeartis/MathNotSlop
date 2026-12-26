import ErdosHall.Interlock

/-!
Balanced factorizations have density zero. Apply Cauchy–Schwarz with
reciprocal multiplicative weights on a fixed finite set of primes. Their two
limiting averages have arbitrarily small product.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical
variable {s : PS}

lemma E_prod (s : PS) (a b : ℕ → ℝ) :
    E s (fun t => ∏ p ∈ s, if p ∈ t then a p else b p) =
      ∏ p ∈ s, (1 / (p:ℝ) * a p + (1 - 1 / (p:ℝ)) * b p) := by
  unfold E
  rw [prod_add]
  apply sum_congr rfl
  intro t ht
  have hh : s.filter (· ∈ t) = t := by
    ext i
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hi => mem_powerset.mp ht hi)
  have he : s.filter (· ∉ t) = s \ t := by ext; simp
  dsimp only
  rw [prod_ite,hh,he,prod_mul_distrib,prod_mul_distrib]
  ring

def up (s : PS) : ℝ := (3/2 : ℝ)^s.card
def down (s : PS) : ℝ := (2/3 : ℝ)^s.card

lemma up_nonneg (s : PS) : 0 ≤ up s := by unfold up; positivity
lemma down_nonneg (s : PS) : 0 ≤ down s := by unfold down; positivity

lemma up_down (s : PS) : up s * down s = 1 := by
  unfold up down
  rw [← mul_pow]
  norm_num

lemma avg_up (s : PS) :
    E s up = ∏ p ∈ s, (1 + (1 / (p:ℝ)) / 2) := by
  trans E s (fun t => ∏ p ∈ s, if p ∈ t then (3/2:ℝ) else 1)
  · apply E_congr
    intro t ht
    rw [← prod_filter,show s.filter (· ∈ t) = t by ext i; simp; exact @ht i,prod_const]
    rfl
  rw [E_prod s (fun _ => 3/2) (fun _ => 1)]
  exact prod_congr rfl fun _ _ => by ring

lemma avg_down (s : PS) :
    E s (fun t => E s (fun u => down (t ∪ u))) =
    ∏ p ∈ s, ((1 / (p:ℝ)) * (2/3) +
      (1 - 1 / (p:ℝ)) * (1 - (1 / (p:ℝ))/3)) := by
  rw [← E_prod s (fun _ => 2/3) (fun p => 1 - (1 / (p:ℝ))/3)]
  apply E_congr
  intro t ht
  trans E s (fun u => ∏ p ∈ s, if p ∈ u then (2/3:ℝ) else if p ∈ t then 2/3 else 1)
  · apply E_congr
    intro u hu
    rw [show down (t ∪ u) = ∏ _ ∈ t ∪ u, (2/3:ℝ) by rw [prod_const]; rfl]
    have he : s.filter (· ∈ t ∪ u) = t ∪ u := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hi => union_subset ht hu hi)
    rw [← he,prod_filter]
    apply prod_congr rfl
    intro p hp
    simp only [mem_union]
    split_ifs <;> grind
  rw [E_prod s (fun _ => 2/3) (fun p => if p ∈ t then 2/3 else 1)]
  apply prod_congr rfl
  intro p hp
  split_ifs <;> ring

lemma avg_product (hs : Pr s) :
    E s up * E s (fun t => E s (fun u => down (t ∪ u))) ≤
      exp ((-1/8) * ∑ p ∈ s, 1 / (p:ℝ)) := by
  rw [avg_up,avg_down,← prod_mul_distrib,mul_sum,exp_sum]
  have bound (p : ℕ) (hp : p ∈ s) : 0 ≤ 1 / (p:ℝ) ∧ 1 / (p:ℝ) ≤ 1/2 :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hs p hp).two_le)⟩
  apply Finset.prod_le_prod
  · intro p hp
    obtain ⟨h₀,h₁⟩ := bound p hp
    exact mul_nonneg (by linarith)
      (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  intro p hp
  obtain ⟨h₀,h₁⟩ := bound p hp
  apply le_trans _ (add_one_le_exp _)
  generalize 1 / (p:ℝ) = x at *
  have hh : x*x ≤ 1/4 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh h₀]

lemma large_reciprocal (C : ℝ) : ∃ s : PS, Pr s ∧ C < ∑ p ∈ s, 1 / (p:ℝ) := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := C) (fun i => by simp)
  intro u
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hu : Pr (u.map e) := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact q.2
  have hh := h _ hu
  rw [sum_map] at hh
  exact hh

lemma avg_tiny (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : PS, Pr s ∧ E s up * E s (fun t => E s (fun u => down (t ∪ u))) < δ := by
  obtain ⟨s,hs,h⟩ := large_reciprocal (-8 * log δ)
  refine ⟨s,hs,(avg_product hs).trans_lt ?_⟩
  rw [← lt_log_iff_exp_lt hδ]
  linarith

def box (K N : ℕ) := Nat.sqrt ((K+1)*N)

lemma box_limit (K : ℕ) : Tendsto (box K) atTop atTop := by
  rw [tendsto_atTop]
  intro a
  filter_upwards [eventually_ge_atTop (a*a)] with N hN
  exact Nat.le_sqrt.mpr (hN.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

lemma balanced_box (K N : ℕ) :
    (Icc 1 N).filter (Balanced K) ⊆
      (Icc 1 (box K N) ×ˢ Icc 1 (box K N)).image (fun z => z.1*z.2) := by
  intro n hn
  obtain ⟨hn,a,b,rfl,ha,hb⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have ha' : 0 < a := Nat.pos_of_mul_pos_right h₁
  have hb' : 0 < b := Nat.pos_of_mul_pos_left h₁
  have hh : K*(a*b) ≤ (K+1)*N := by gcongr; omega
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_Icc.mpr ⟨ha',Nat.le_sqrt.mpr ?_⟩,
    mem_Icc.mpr ⟨hb',Nat.le_sqrt.mpr ?_⟩⟩,rfl⟩
  · exact le_trans (by nlinarith [Nat.mul_le_mul_left a ha]) hh
  exact le_trans (by nlinarith [Nat.mul_le_mul_left b hb]) hh

def pairMean (s : PS) (Y : ℕ) :=
  (∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, down (bits s a ∪ bits s b)) / (Y:ℝ)^2

lemma balanced_est (hs : Pr s) (K N : ℕ) (hN : 0 < N) :
    (mean N (fun n => mark (Balanced K n)))^2 ≤
      mean N (fun n => up (bits s n)) * pairMean s (box K N) * (K+1:ℝ) := by
  let Y := box K N
  let T := Icc 1 Y
  let B := (Icc 1 N).filter (Balanced K)
  let f (n : ℕ) := up (bits s n)
  let g (n : ℕ) := down (bits s n)
  let S := ∑ n ∈ Icc 1 N, f n
  let D := ∑ a ∈ T, ∑ b ∈ T, down (bits s a ∪ bits s b)
  have hf (n : ℕ) : 0 ≤ f n := up_nonneg _
  have hg (n : ℕ) : 0 ≤ g n := down_nonneg _
  have hu : ∑ n ∈ B, f n ≤ S :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => hf n)
  have hv : ∑ n ∈ B, g n ≤ D := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (balanced_box K N) (fun n _ _ => hg n))
    trans ∑ z ∈ T ×ˢ T, g (z.1*z.2)
    · exact Finset.sum_image_le_of_nonneg (fun n _ => hg n)
    rw [sum_product]
    simp only [D,g,bits_mul hs,le_refl]
  have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul B (r := fun _ => (1:ℝ))
    (fun n _ => hf n) (fun n _ => hg n) (fun n _ => by simp only [f,g,one_pow,up_down])
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hSD := hc.trans (mul_le_mul hu hv (sum_nonneg (fun i _ => hg i))
    (sum_nonneg (fun i _ => hf i)))
  have hy : 0 < Y := Nat.le_sqrt.mpr (show 1*1 ≤ (K+1)*N from Nat.mul_pos (Nat.succ_pos K) hN)
  have hy' : (0:ℝ) < Y := by exact_mod_cast hy
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hsq : (Y:ℝ)^2 ≤ (K+1:ℝ)*N := by exact_mod_cast Nat.sqrt_le' ((K+1)*N)
  unfold mean
  rw [mark_sum (Icc 1 N) (Balanced K),div_pow]
  change (B.card:ℝ)^2 / (N:ℝ)^2 ≤ S / (N:ℝ) * (D / (Y:ℝ)^2) * (K+1:ℝ)
  field_simp
  have he := mul_le_mul_of_nonneg_left hsq (sq_nonneg (B.card:ℝ))
  have he' := mul_le_mul_of_nonneg_right hSD (by positivity : 0 ≤ ((K:ℝ)+1)*N)
  linarith only [he,he']

lemma balanced_rare (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, mean N (fun n => mark (Balanced K n)) ≤ ε := by
  obtain ⟨s,hs,hh⟩ := avg_tiny (ε^2 / ((K:ℝ)+1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hh
  have he := (((mean_bits hs up).mul ((mean_pair hs (fun t u => down (t ∪ u))).comp
    (box_limit K))).mul_const ((K:ℝ)+1)).eventually (gt_mem_nhds hh)
  filter_upwards [he,eventually_gt_atTop 0] with N h hN
  have hl := (balanced_est hs K N hN).trans_lt h
  nlinarith

end ErdosHall
