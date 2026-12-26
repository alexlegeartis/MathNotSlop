import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-!
Finite independent divisibility indicators and their limiting law.
The averages use only finite sums. The passage to the limit splits off multiples
of one prime at a time. The two-variable version will count products in a box.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

abbrev PS := Finset ℕ
def Pr (s : PS) : Prop := ∀ p ∈ s, Nat.Prime p

def E (s : PS) (f : PS → ℝ) :=
  ∑ t ∈ s.powerset, ((∏ p ∈ t, 1 / (p : ℝ)) * ∏ p ∈ s \ t, (1 - 1 / (p : ℝ))) * f t

variable {s r : PS} {p : ℕ} {f g : PS → ℝ}

lemma Pr.sub (hs : Pr s) (h : r ⊆ s) : Pr r := fun p hp => hs p (h hp)

lemma E_mono (h : ∀ t ⊆ s, f t ≤ g t) : E s f ≤ E s g := by
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left (h t (mem_powerset.mp ht))
  refine mul_nonneg (prod_nonneg fun i _ => by positivity) (prod_nonneg fun i hi => sub_nonneg.mpr ?_)
  by_cases hi : i = 0
  · simp [hi]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi) |>.trans (by norm_num)

lemma E_congr (h : ∀ t ⊆ s, f t = g t) : E s f = E s g :=
  le_antisymm (E_mono fun t ht => (h t ht).le) (E_mono fun t ht => (h t ht).ge)

lemma E_const (s : PS) (c : ℝ) : E s (fun _ => c) = c := by
  unfold E
  rw [← sum_mul, ← prod_add]
  simp

lemma E_add (s : PS) (f g : PS → ℝ) :
    E s (fun t => f t + g t) = E s f + E s g := by simp [E, mul_add, sum_add_distrib]

lemma E_sub (s : PS) (f g : PS → ℝ) :
    E s (fun t => f t - g t) = E s f - E s g := by simp [E, mul_sub, sum_sub_distrib]

lemma E_mul (s : PS) (c : ℝ) (f : PS → ℝ) :
    E s (fun t => c * f t) = c * E s f := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma E_sum {α} (s : PS) (a : Finset α) (F : α → PS → ℝ) :
    E s (fun t => ∑ i ∈ a, F i t) = ∑ i ∈ a, E s (F i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

@[simp] lemma E_empty (f : PS → ℝ) : E ∅ f = f ∅ := by simp [E]

lemma E_insert (hp : p ∉ s) (f : PS → ℝ) :
    E (insert p s) f = (1 - 1 / (p:ℝ)) * E s f + 1 / (p:ℝ) * E s (fun t => f (insert p t)) := by
  simp only [E, sum_powerset_insert hp, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
    rw [show insert p s \ t = insert p (s \ t) by ext i; simp; grind,
        prod_insert (by simp [hp])]
    ring
  · refine sum_congr rfl fun t ht => ?_
    have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
    rw [show insert p s \ insert p t = s \ t by ext i; simp; grind,
        prod_insert hpt]
    ring

lemma E_union (h : Disjoint s r) (f : PS → ℝ) :
    E (s ∪ r) f = E s (fun t => E r (fun u => f (t ∪ u))) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert p s hp ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, E_insert (by simp [hp,h.1]), E_insert hp, ih h.2, ih h.2]
    simp only [insert_union]

lemma E_extend (h : r ⊆ s) (f : PS → ℝ) :
    E s (fun t => f (t ∩ r)) = E r f := by
  conv => lhs; arg 1; rw [← union_sdiff_of_subset h]
  rw [E_union disjoint_sdiff]
  apply E_congr
  intro t ht
  suffices E (s \ r) (fun u => f ((t ∪ u) ∩ r)) = E (s \ r) (fun _ => f t) by
    rwa [E_const] at this
  apply E_congr
  intro u hu
  congr 1
  ext i
  specialize @ht i
  specialize @hu i
  simp at *
  grind

lemma E_insert_sum (s : PS) (F : ℕ → PS → ℝ) :
    E s (fun t => ∑ p ∈ s, 1 / (p:ℝ) * F p (insert p t)) =
      E s (fun t => ∑ p ∈ t, F p t) := by
  trans E s (fun t => ∑ p ∈ s, if p ∈ t then F p t else 0)
  · rw [E_sum s s (fun p t => 1 / (p:ℝ) * F p (insert p t)),
        E_sum s s (fun p t => if p ∈ t then F p t else 0)]
    apply sum_congr rfl
    intro p hp
    have h₀ : p ∉ s.erase p := notMem_erase _ _
    conv => lhs; arg 1; rw [← insert_erase hp]
    conv => rhs; arg 1; rw [← insert_erase hp]
    rw [E_insert h₀, E_insert h₀]
    have hz : E (s.erase p) (fun t => if p ∈ t then F p t else 0) = 0 := by
      apply Eq.trans _ (E_const (s.erase p) 0)
      exact E_congr fun t ht => if_neg (fun h => h₀ (ht h))
    simp only [hz, insert_idem, mem_insert_self, if_true, E_mul]
    ring
  · apply E_congr
    intro t ht
    rw [← sum_filter, show s.filter (· ∈ t) = t by ext i; simp; exact @ht i]

lemma E_weight (s : PS) (w : ℕ → ℝ) :
    E s (fun t => ∑ p ∈ t, w p) = ∑ p ∈ s, w p / (p:ℝ) := by
  rw [← E_insert_sum s (fun p _ => w p), E_const]
  simp [div_eq_mul_inv, mul_comm]

def bits (s : PS) (n : ℕ) := s.filter (· ∣ n)

lemma bits_mul (hs : Pr s) (a b : ℕ) : bits s (a*b) = bits s a ∪ bits s b := by
  ext p
  simp only [bits, mem_filter, mem_union]
  by_cases hp : p ∈ s
  · simp [hp, (hs p hp).dvd_mul]
  simp [hp]

lemma cut_mul (hs : Pr s) (hp : p.Prime) (h : p ∉ s) (m : ℕ) :
    bits s (m*p) = bits s m := by
  rw [bits_mul hs, show bits s p = ∅ by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    exact h (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd) ▸ hq), union_empty]

lemma sum_cut (hs : Pr s) (hp : p.Prime) (h : p ∉ s) (N : ℕ) (g : PS → ℝ) :
    ∑ m ∈ Icc 1 (N / p), g (bits s m) =
      ∑ n ∈ Icc 1 N with p ∣ n, g (bits s n) := by
  refine sum_bij' (fun m _ => m*p) (fun n _ => n/p) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hb⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp hb⟩, dvd_mul_left ..⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,hb⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by
      simpa using Nat.le_of_dvd hn hd), Nat.div_le_div_right hb⟩
  · exact fun m _ => Nat.mul_div_cancel _ hp.pos
  · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · exact fun m _ => congrArg g (cut_mul hs hp h m).symm

def mean (N : ℕ) (F : ℕ → ℝ) := (∑ n ∈ Icc 1 N, F n) / (N : ℝ)

lemma div_limit (hp : p.Prime) :
    Tendsto (fun N : ℕ => (↑(N / p) : ℝ) / N) atTop (𝓝 (1 / (p:ℝ))) := by
  have hd : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl := (tendsto_const_nhds (x := 1 / (p:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h : (N:ℝ) ≤ (↑(N / p) + 1:ℝ)*p := by
      exact_mod_cast (Nat.lt_mul_div_succ N hp.pos).le.trans_eq (by ring)
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have h : (↑(N / p):ℝ)*p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
    field_simp
    exact h

lemma mean_bits (hs : Pr s) (f : PS → ℝ) :
    Tendsto (fun N => mean N (fun n => f (bits s n))) atTop (𝓝 (E s f)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [E_empty]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [mean, bits, Nat.card_Icc]
    field_simp
  | @insert p s h ih =>
    have hpr := hs p (mem_insert_self ..)
    have hs' := hs.sub (subset_insert _ _)
    let g (t : PS) := f (insert p t) - f t
    have he : E (insert p s) f = E s f + E s g * (1 / (p:ℝ)) := by
      rw [E_insert h]
      unfold g
      rw [E_sub]
      ring
    rw [he]
    apply ((ih hs' f).add (((ih hs' g).comp (Nat.tendsto_div_const_atTop hpr.ne_zero)).mul
      (div_limit hpr))).congr'
    filter_upwards [eventually_ge_atTop p] with N hN
    have hq : (0:ℝ) < ↑(N/p) := by exact_mod_cast Nat.div_pos hN hpr.pos
    simp only [Function.comp_apply, mean, div_mul_div_cancel₀ hq.ne', ← add_div]
    rw [sum_cut hs' hpr h, sum_filter, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n hn
    by_cases hd : p ∣ n <;> simp [bits, filter_insert, hd, g]

lemma mean_pair (hs : Pr s) (f : PS → PS → ℝ) :
    Tendsto (fun N => (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, f (bits s a) (bits s b)) / (N:ℝ)^2)
      atTop (𝓝 (E s fun t => E s (f t))) := by
  let w (t : PS) := (∏ p ∈ t, 1 / (p : ℝ)) * ∏ p ∈ s \ t, (1 - 1 / (p : ℝ))
  let i (t u : PS) : ℝ := if t = u then 1 else 0
  have hi (t : PS) (ht : t ∈ s.powerset) : E s (i t) = w t := by
    simp [E, i, w, ht]
  change Tendsto _ _ (𝓝 (∑ t ∈ s.powerset, w t * E s (f t)))
  have htend :
    ∀ t ∈ s.powerset, Tendsto (fun N => mean N (fun a => i t (bits s a)) *
      mean N (fun b => f t (bits s b))) atTop (𝓝 (w t * E s (f t))) := by
    intro t ht
    rw [← hi t ht]
    exact (mean_bits hs (i t)).mul (mean_bits hs (f t))
  apply (tendsto_finset_sum _ htend).congr
  intro N
  simp only [mean, div_mul_div_comm, ← sum_div, sq, sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  have ha' : bits s a ∈ s.powerset := mem_powerset.mpr (filter_subset ..)
  simp [i, ha']

end ErdosHall
