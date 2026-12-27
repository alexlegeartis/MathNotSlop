import Jordan.Bounds

namespace Jordan
noncomputable section
open Finset
open scoped Classical

variable {n L : ℕ} (hn : 0 < n) (v : Law ℕ)

lemma advance_zero : prob (advance hn L v) 0 = prob v 0 := by
  unfold prob
  rw [advance_ev]
  simp

lemma advance_prob {w : ℕ} (hw : 0 < w) (hwL : w ≤ L) :
    prob (advance hn L v) w =
    mass n L 0 * prob v w +
      ∑ i ∈ range (w-1), mass n L (i+1) *
        v.ev (fun j => hit (j * (i+1+1) = w)) := by
  let f := fun k => mass n L k * v.ev (fun j => hit (j * (k+1) = w))
  change (∑ k ∈ range (L+1), f k) = _
  have he : (∑ k ∈ range w, f k) = ∑ k ∈ range (L+1), f k := by
    refine sum_subset (range_mono (by omega)) ?_
    intro k _ hk
    have hk' : w ≤ k := Nat.le_of_not_lt (fun h => hk (mem_range.mpr h))
    have hne (j : ℕ) : j*(k+1) ≠ w := by
      intro h
      have : 0 < j := by by_contra! h0; have : j = 0 := by omega
                         simp [this] at h; omega
      have := Nat.le_mul_of_pos_left (k+1) this
      omega
    simp [f,hne]
  rw [← he]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hw]
  rw [sum_range_succ', add_comm]
  simp [f,prob]

lemma mass_first {L : ℕ} (hL : 0 < L) :
    mass n L 0 = 1 - 4/(3*Q n) := by
  simp [mass, Ne.symm hL.ne',tail]

lemma mass_pos_index (i : ℕ) (hi : i+1 < L) :
    mass n L (i+1) = 16*n/(3 * Q n ^ (i+1+1)) := by
  rw [mass,if_neg hi.ne,tail,tail,pow_succ (Q n) (i+1)]
  have := Qpos n
  field_simp
  unfold Q
  ring

theorem scaled_prob {d : ℕ → ℕ} (hL : 45 ≤ L)
    (hd : ∀ w, 0 < w → w < 45 → C * prob v w ≤ d w)
    (w : ℕ) (hw : 0 < w) (hu : w < 45) :
    C * prob (advance hn L v) w ≤ (trans n d w : ℚ) := by
  rw [advance_prob hn v hw (by omega), trans]
  simp only [Nat.cast_add, cast_sm]
  rw [mul_add,mul_sum]
  apply add_le_add
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hd w hw hu) (mass_nn hn L 0)).trans ?_
    apply up_bound (by positivity)
    have ht : 4 ≤ 3*(4*n+1) := by omega
    rw [mass_first (by omega : 0 < L), Nat.cast_mul (d w), Nat.cast_sub ht]
    push_cast
    unfold Q
    apply le_of_eq
    field_simp
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  by_cases h : (i+1+1) ∣ w
  · have hmod := Nat.mod_eq_zero_of_dvd h
    simp only [hmod, beq_self_eq_true, if_true]
    have he (j : ℕ) : j * (i+1+1) = w ↔ j = w/(i+1+1) := by
      constructor
      · intro H; rw [← H, Nat.mul_div_cancel _ (by omega)]
      · rintro rfl; exact Nat.div_mul_cancel h
    simp only [he]
    rw [mul_left_comm]
    have hp : 0 < w/(i+1+1) := Nat.div_pos (by omega) (by omega)
    refine (mul_le_mul_of_nonneg_left (hd _ hp (lt_of_le_of_lt (Nat.div_le_self _ _) hu))
      (mass_nn hn L (i+1))).trans ?_
    apply up_bound (by positivity)
    rw [mass_pos_index i (by omega : i+1 < L)]
    push_cast
    unfold Q
    apply le_of_eq
    field_simp
  · have hne (j : ℕ) : j*(i+1+1) ≠ w := by
      intro he
      exact h ⟨j,he.symm.trans (mul_comm _ _)⟩
    simp only [fun j => hit_no (hne j),Law.const,mul_zero]
    exact Nat.cast_nonneg _

structure Precise (v : Law ℕ) (c : ℚ) (x : State) : Prop where
  m : C * v.ev (fun w => (w:ℚ)) ≤ x.m
  p : C * moment v ≤ x.p
  s : C * c ≤ x.s
  z : prob v 0 = 0
  d : ∀ w, 0 < w → w < 45 → C * prob v w ≤ x.d w

structure Coarse (v : Law ℕ) (c : ℚ) (x : ℕ × ℕ) : Prop where
  p : C * moment v ≤ x.1
  s : C * c ≤ x.2

lemma initial : Precise (Law.point 1) 0 (start 0) := by
  constructor
  · simp [start,Law.point]
  · simp [moment,start,Law.point]
  · simp [start]
  · simp [prob,Law.point]
  · intro w _ _
    by_cases h : w = 1
    · simp [prob,Law.point,start,h]
    · simp [prob,Law.point,start,h,Ne.symm h]

variable {v} {c : ℚ}
lemma Precise.next {x : State} (h : Precise v c x) (hu : n ≤ 45) (hL : 45 ≤ L) :
    Precise (advance hn L v) (c + charge n v) (early n x) where
  m := scaled_first hn L v h.m
  p := scaled_second hn L v h.p
  s := by
    simp only [early, mul_add, Nat.cast_add]
    exact add_le_add h.s (scaled_exact v hn hu h.m h.z h.d)
  z := (advance_zero hn v).trans h.z
  d := scaled_prob hn v hL h.d

lemma Coarse.next {x : ℕ × ℕ} (h : Coarse v c x) (L : ℕ) :
    Coarse (advance hn L v) (c + charge n v) (late n x) where
  p := scaled_second hn L v h.p
  s := by
    simp only [late, mul_add, Nat.cast_add]
    exact add_le_add h.s (scaled_charge hn v h.p)

end
end Jordan
