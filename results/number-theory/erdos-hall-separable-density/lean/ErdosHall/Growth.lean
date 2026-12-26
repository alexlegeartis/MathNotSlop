import ErdosHall.Packing

/-!
Summing collision costs over a band gives a lower bound on the expected gain
when the packing is sparse. Its size is at most twice the total weight plus one.
The two bounds force a dense packing at some finite scale.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical

def mark (P : Prop) : ℝ := if P then 1 else 0
lemma mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
lemma mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num
lemma mark_yes {P : Prop} (h : P) : mark P = 1 := if_pos h
lemma mark_no {P : Prop} (h : ¬P) : mark P = 0 := if_neg h

lemma mark_sum {α} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ s, mark (P x) = ((s.filter P).card:ℝ) := by
  classical
  trans ∑ _ ∈ s.filter P, (1:ℝ)
  · rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : P i <;> simp [mark,hi]
  simp

lemma pr_insert {s : PS} (hs : Pr s) {p : ℕ} (hp : Nat.Prime p) : Pr (insert p s) := by
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · exact hp
  exact hs q hq

lemma pr_union {s r : PS} (hs : Pr s) (hr : Pr r) : Pr (s ∪ r) := by
  intro q hq
  exact (mem_union.mp hq).elim (hs q) (hr q)

namespace Scale
variable (d : Scale) {X : ℝ}

def stepX (X : ℝ) := (1.01:ℝ)*X

lemma band_mass (hX : 100000 ≤ X) :
    0.0098 ≤ mass (d.band X (stepX X)) ∧ mass (d.band X (stepX X)) ≤ 0.011 := by
  have h : 0 < X := by linarith
  have hn : X ≤ stepX X := by unfold stepX; linarith
  have hl := d.mass_ge h.le hn
  have hu := d.mass_le h.le hn
  constructor
  · apply (mul_le_mul_iff_right₀ h).mp
    unfold stepX at *
    linarith
  · apply (mul_le_mul_iff_right₀ h).mp
    unfold stepX at *
    linarith

lemma window (hX : 100000 ≤ X) (v : ℝ) :
    (∑ p ∈ d.band X (stepX X), X * (1 / (p:ℝ)) * mark (|d.w p - v| < 1)) ≤ 4 := by
  have h : 0 < X := by linarith
  let a := max X (v-1)
  let b := max a (v+1)
  have ha : X ≤ a := le_max_left ..
  have hb : a ≤ b := le_max_left ..
  have hb' : b ≤ a + 2 := max_le (by linarith) (by linarith [show v-1 ≤ a from le_max_right ..])
  let t := (d.band X (stepX X)).filter (fun p => |d.w p - v| < 1)
  have ht : t ⊆ d.band a b := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpu,_⟩ := d.mem_band.mp hp
    exact d.mem_band.mpr ⟨hpp,max_lt hpu (by linarith [abs_lt.mp hp']),
      le_trans (by linarith [abs_lt.mp hp'] : d.w p ≤ v+1) (le_max_right ..)⟩
  trans X * mass t
  · simp [mass,t,sum_filter,mark,mul_sum]
  have he : mass t ≤ mass (d.band a b) :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
  calc
    _ ≤ a * mass (d.band a b) :=
      mul_le_mul ha he (sum_nonneg fun _ _ => by positivity) (h.le.trans ha)
    _ ≤ 4 := by linarith [d.mass_le (h.le.trans ha) hb]

lemma loss_sum (hX : 100000 ≤ X) (s : PS) :
    (∑ p ∈ d.band X (stepX X), X * (1 / (p:ℝ)) * d.loss s p) ≤ 8 * d.size s * d.size s := by
  let B := d.band X (stepX X)
  let S := d.pack s
  let F (x y : ℝ) (p : ℕ) := X * (1 / (p:ℝ)) *
    (mark (|d.w p - (|x-y|)| < 1) + mark (|d.w p - |x-y| / 2| < 1))
  have h : 0 < X := by linarith
  have hF (x y : ℝ) (p : ℕ) : 0 ≤ F x y p :=
    mul_nonneg (by positivity) (add_nonneg (mark_nonneg _) (mark_nonneg _))
  trans ∑ p ∈ B, ∑ x ∈ S, ∑ y ∈ S, F x y p
  · apply sum_le_sum
    intro p hp
    unfold loss
    rw [← mark_sum, mul_sum]
    apply sum_le_sum
    intro x hx
    by_cases ht : bad S (d.w p) x
    · rw [mark_yes ht,mul_one]
      obtain ⟨y,hy,hd⟩ := ht
      apply le_trans _ (single_le_sum (f := fun y => F x y p) (fun y _ => hF x y p) hy)
      apply le_mul_of_one_le_right (by positivity)
      rcases hd with hd|hd
      · rw [mark_yes (show |d.w p - (|x-y|)| < 1 by rwa [abs_sub_comm])]
        exact le_add_of_nonneg_right (mark_nonneg _)
      · rw [mark_yes (show |d.w p - |x-y| / 2| < 1 by
          rw [abs_lt]; constructor <;> linarith [abs_lt.mp hd])]
        exact le_add_of_nonneg_left (mark_nonneg _)
    · rw [mark_no ht,mul_zero]
      exact sum_nonneg fun y _ => hF x y p
  rw [sum_comm]
  trans ∑ x ∈ S, ∑ y ∈ S, (8:ℝ)
  · apply sum_le_sum
    intro x hx
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    unfold F B
    simp only [mul_add,sum_add_distrib]
    linarith [d.window hX |x-y|,d.window hX (|x-y| / 2)]
  simp [size,S]
  nlinarith

lemma sum_gain (hX : 100000 ≤ X) {s : PS} (hs : Pr s)
    (h : Disjoint s (d.band X (stepX X))) (ht : d.size s ≤ 0.000001 * X) :
    0.0105 ≤ ∑ p ∈ d.band X (stepX X), 1 / (p:ℝ) * (d.score (insert p s) - d.score s) := by
  let B := d.band X (stepX X)
  have hx : 0 < X := by linarith
  have h0 : 0 < d.size s := by linarith [d.size_one hs]
  trans ∑ p ∈ B, (1.08 * (1 / (p:ℝ)) -
    3 / (X * d.size s) * (X * (1 / (p:ℝ)) * d.loss s p))
  · rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    have he : 3 / (X * d.size s) *
        (∑ p ∈ B, X * (1 / (p:ℝ)) * d.loss s p) ≤ 0.000024 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hx h0)]
      have hh := d.loss_sum hX s
      unfold B
      linarith only [hh,mul_le_mul_of_nonneg_right ht h0.le]
    have hm : 0.0098 ≤ ∑ p ∈ B, 1 / (p:ℝ) := (d.band_mass hX).1
    linarith only [he,hm]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpp,hp',_⟩ := d.mem_band.mp hp
  have hh := d.grow hs hpp (disjoint_left.mp h · hp) (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(p:ℝ)))
  apply le_of_eq
  field_simp

lemma gain (hX : 100000 ≤ X) {s : PS} (hs : Pr s)
    (h : Disjoint s (d.band X (stepX X))) (ht : d.size s ≤ 0.000001 * X) :
    d.score s + 0.0103 ≤ E (d.band X (stepX X)) (fun u => d.score (s ∪ u)) := by
  let B := d.band X (stepX X)
  let F (p : ℕ) (u : PS) := if u = {p} then d.score (insert p s) - d.score s else 0
  have hu (p : ℕ) (hp : p ∈ B) (u : PS) : 0 ≤ F p u := by
    unfold F
    split
    · exact sub_nonneg.mpr (d.score_mono (pr_insert hs (d.pr_band _ _ p hp)) (subset_insert _ _))
    exact le_rfl
  have he : E B (fun u => 0.0105 - 0.0105 * ∑ _ ∈ u, (1:ℝ)) ≤
      E B (fun u => ∑ p ∈ B, 1 / (p:ℝ) * F p (insert p u)) := by
    apply E_mono
    intro u hU
    rcases u.eq_empty_or_nonempty with rfl|ne
    · simpa [F,B] using d.sum_gain hX hs h ht
    have hp : (1:ℝ) ≤ u.card := by exact_mod_cast card_pos.mpr ne
    refine le_trans ?_ (sum_nonneg ?_)
    swap
    · exact fun p hP => mul_nonneg (by positivity) (hu p hP (insert p u))
    simp
    linarith
  rw [E_sub,E_const,E_mul,E_weight,E_insert_sum] at he
  have hh : E B (fun u => ∑ p ∈ u, F p u) ≤
      E B (fun u => d.score (s ∪ u) - d.score s) := by
    apply E_mono
    intro u hU
    by_cases hq : ∃ p, u = {p}
    · obtain ⟨p,rfl⟩ := hq
      simp [F]
    have hne : ∀ p, u ≠ {p} := not_exists.mp hq
    simp only [F, if_neg (hne _),sum_const_zero]
    exact sub_nonneg.mpr (d.score_mono (pr_union hs ((d.pr_band _ _).sub hU)) subset_union_left)
  rw [E_sub,E_const] at hh
  have hm : (∑ p ∈ B, 1 / (p:ℝ)) ≤ 0.011 := (d.band_mass hX).2
  change _ ≤ E B _
  linarith only [he,hh,hm]

def dense (X : ℝ) (s : PS) : Prop := 0.000001 * X < d.size s

lemma interval {L X Y : ℝ} (h : L ≤ X) (h' : X ≤ Y) :
    d.band L Y = d.band L X ∪ d.band X Y ∧ Disjoint (d.band L X) (d.band X Y) := by
  constructor
  · ext p
    simp only [mem_union,d.mem_band]
    grind
  apply disjoint_left.mpr
  intro p hp hp'
  exact (d.mem_band.mp hp').2.1.not_ge (d.mem_band.mp hp).2.2

lemma increment {L : ℝ} (hL : L ≤ X) (hX : 100000 ≤ X)
    (ha : E (d.band L X) (fun t => mark (d.dense X t)) ≤ 0.01) :
    E (d.band L X) d.score + 0.0101 ≤ E (d.band L (stepX X)) d.score := by
  have h := d.interval hL (show X ≤ stepX X by unfold stepX; linarith)
  rw [h.1,E_union h.2]
  trans E (d.band L X) (fun t => d.score t + (0.0103 - 0.0103 * mark (d.dense X t)))
  · rw [E_add,E_sub,E_const,E_mul]
    linarith
  apply E_mono
  intro t ht
  have hp := (d.pr_band L X).sub ht
  by_cases ha : d.dense X t
  · rw [mark_yes ha,mul_one,sub_self,add_zero]
    conv => lhs; rw [← E_const (d.band X (stepX X)) (d.score t)]
    exact E_mono fun u hu => d.score_mono (pr_union hp ((d.pr_band _ _).sub hu)) subset_union_left
  rw [mark_no ha,mul_zero,sub_zero]
  exact d.gain hX hp (h.2.mono_left ht) (le_of_not_gt ha)

lemma W_avg {L : ℝ} (hL : 0 ≤ L) (hX : L ≤ X) :
    E (d.band L X) d.W ≤ X + 2 := by
  unfold W
  rw [E_weight]
  linarith [abs_le.mp (d.band_est hL hX)]

lemma score_cap {L : ℝ} (hL : 0 ≤ L) (hX : L ≤ X) (h1 : 1 ≤ X) :
    E (d.band L X) d.score ≤ log X + 6 := by
  have h0 : 0 < X := by linarith
  trans E (d.band L X) (fun t => (log X - 1 + 1 / X) + (2 / X) * d.W t)
  · apply E_mono
    intro t ht
    have hp := (d.pr_band L X).sub ht
    have he : 0 < d.size t := by linarith [d.size_one hp]
    have hl := log_le_sub_one_of_pos (div_pos he h0)
    rw [log_div he.ne' h0.ne'] at hl
    unfold score
    have hb := div_le_div_of_nonneg_right (d.size_le hp) h0.le
    rw [add_div, mul_div_right_comm] at hb
    linarith
  rw [E_add,E_const,E_mul]
  have hh := mul_le_mul_of_nonneg_left (d.W_avg hL hX) (by positivity : 0 ≤ 2 / X)
  apply le_trans (add_le_add le_rfl hh)
  field_simp
  linarith

lemma dense_scale {L : ℝ} (hL : 100000 ≤ L) :
    ∃ X : ℝ, L ≤ X ∧ 0.01 < E (d.band L X) (fun t => mark (d.dense X t)) := by
  by_contra! h
  let seq (n : ℕ) := L * (1.01:ℝ)^n
  have hl : 0 < L := by linarith
  have hs (n : ℕ) : L ≤ seq n := le_mul_of_one_le_right hl.le
    (one_le_pow₀ (by norm_num))
  have he (n : ℕ) : log (seq n) + 0.0001*n ≤ log L + E (d.band L (seq n)) d.score := by
    induction n with
    | zero =>
      simp only [seq,pow_zero,mul_one,Nat.cast_zero,mul_zero,add_zero]
      have hh : E (d.band L L) (fun _ => 0) ≤ E (d.band L L) d.score :=
        E_mono fun t ht => d.score_nonneg ((d.pr_band _ _).sub ht)
      rw [E_const] at hh
      linarith
    | succ n ih =>
      have hg := d.increment (hs n) (hL.trans (hs n)) (h _ (hs n))
      have hh : seq (n+1) = 1.01 * seq n := by unfold seq; rw [pow_succ]; ring
      unfold stepX at hg
      rw [hh,log_mul (by norm_num) (hl.trans_le (hs n)).ne',Nat.cast_succ]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.01)]
  obtain ⟨n, hn⟩ := exists_nat_gt (10000 * (log L + 6))
  linarith [he n,d.score_cap hl.le (hs n) (by linarith [hs n])]

end Scale
end ErdosHall
