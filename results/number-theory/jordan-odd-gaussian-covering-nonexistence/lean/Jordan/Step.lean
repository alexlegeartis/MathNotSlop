import Jordan.Boxes

namespace Jordan
open Finset
open scoped Classical
noncomputable section
variable {I P X : Type} [Fintype I]

lemma commute_geom (μ : Law X) {n} (hn : 0 < n) (L : ℕ) (f : X → ℕ → ℚ) :
    μ.ev (fun x => (geom hn L).ev (f x)) =
      (geom hn L).ev (fun k => μ.ev (fun x => f x k)) := by
  change μ.ev (fun x => ∑ k ∈ range (L+1), mass n L k * f x k) =
    ∑ k ∈ range (L+1), mass n L k * μ.ev (fun x => f x k)
  simp only [μ.sum, μ.scale]

namespace Boxes
variable (B : Boxes I P X) {s : Finset P} {p : P}

def bad (s : Finset P) (p : P) (y : P → X) (x : X) :=
  ∃ i, B.fresh s p i ∧ B.ok s i y ∧ B.test i p x

omit [Fintype I] in
lemma ok_update (hp : p ∉ s) (i : I) (y : P → X) (x : X) :
    B.ok (insert p s) i (Function.update y p x) ↔
      B.ok s i y ∧ B.test i p x := by
  simp only [ok, forall_mem_insert, Function.update_self]
  rw [and_comm]
  refine and_congr_left fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
  rw [Function.update_of_ne (by rintro rfl; contradiction : q ≠ p)]

omit [Fintype I] in
lemma covered_le (hp : p ∉ s) (y : P → X) (x : X) :
    hit (B.covered (insert p s) (Function.update y p x)) ≤
      hit (B.covered s y) + hit (B.bad s p y x) := by
  by_cases h : B.covered (insert p s) (Function.update y p x)
  · rw [hit_yes h]
    obtain ⟨i,hd,hi⟩ := h
    obtain ⟨hi,hx⟩ := (B.ok_update hp i y x).mp hi
    by_cases he : B.e i p = 0
    · have h0 : B.doneAt s i := by
        intro q hq
        by_cases hqp : q = p
        · rwa [hqp]
        · exact hd q (by simp [hqp,hq])
      rw [hit_yes (show B.covered s y from ⟨i,h0,hi⟩)]
      exact le_add_of_nonneg_right (hit_nn _)
    · rw [hit_yes (show B.bad s p y x from ⟨i,⟨hd,Nat.pos_of_ne_zero he⟩,hi,hx⟩)]
      exact le_add_of_nonneg_left (hit_nn _)
  rw [hit_no h]
  exact add_nonneg (hit_nn _) (hit_nn _)

lemma bad_le (u : Law X)
    (hu : ∀ i, 0 < B.e i p →
      u.ev (fun x => hit (B.test i p x)) ≤ 3/4 * tail (B.n p) (B.e i p))
    (s : Finset P) (y : P → X) :
    u.ev (fun x => hit (B.bad s p y x)) ≤ B.load s (B.price s p) y := by
  let f := fun x i => hit (B.fresh s p i ∧ B.test i p x) * hit (B.ok s i y)
  have hnn (x i) : 0 ≤ f x i := mul_nonneg (hit_nn _) (hit_nn _)
  calc
    _ ≤ u.ev (fun x => ∑ i, f x i) := by
      apply u.mono
      intro x
      by_cases h : B.bad s p y x
      · rw [hit_yes h]
        obtain ⟨i,hi,hy,hx⟩ := h
        have hf : f x i = 1 := by simp [f,hi,hx,hy]
        exact hf.ge.trans (single_le_sum (fun i _ => hnn x i) (mem_univ i))
      rw [hit_no h]
      exact sum_nonneg (fun i _ => hnn x i)
    _ ≤ _ := by
      rw [u.sum]
      apply sum_le_sum
      intro i _
      unfold f
      rw [u.mul]
      apply mul_le_mul_of_nonneg_right _ (hit_nn _)
      by_cases h : B.fresh s p i
      · simpa [price,h] using hu i h.2
      · simp [price,h]

lemma update_capacity (hp : p ∉ s) (L : ℕ) (μ : Law (P → X)) (v : Law ℕ)
    (d : (P → X) → Law X)
    (hd : ∀ y i, (d y).ev (fun x => hit (B.test i p x)) ≤
      (geom (B.pos p) L).ev (fun k => hit (B.e i p ≤ k)))
    (h : ∀ (w : I → ℚ) (b t : ℚ), (∀ i, 0 ≤ w i) → 0 ≤ b → B.capacity s w b →
      μ.ev (fun y => loss t (B.load s w y)) ≤ v.ev (fun W => loss t ((W:ℚ)*b)))
    (w : I → ℚ) (b t : ℚ) (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b)
    (hcap : B.capacity (insert p s) w b) :
    μ.ev (fun y => (d y).ev (fun x =>
      loss t (B.load (insert p s) w (Function.update y p x)))) ≤
      (advance (B.pos p) L v).ev (fun W => loss t ((W:ℚ)*b)) := by
  let g := fun y k => loss t (B.load s (fun i => w i * hit (B.e i p ≤ k)) y)
  calc
    _ ≤ μ.ev (fun y => (geom (B.pos p) L).ev (g y)) := by
      apply μ.mono
      intro y
      have aux := stopLoss (d y) (geom (B.pos p) L) (fun i x => B.test i p x)
        (fun i => B.e i p) (hd y) (fun i => w i * hit (B.ok s i y))
        (fun i => mul_nonneg (hw i) (hit_nn _)) t univ
      simpa only [load, ok_update B hp, hit_and, g, mul_assoc, mul_comm, mul_left_comm] using aux
    _ ≤ _ := by
      rw [commute_geom, advance_ev]
      apply Law.mono
      intro k
      have hk := h (fun i => w i * hit (B.e i p ≤ k)) (((k:ℚ)+1)*b) t
        (fun i => mul_nonneg (hw i) (hit_nn _)) (by positivity) (split_cap hp w hcap k)
      simpa only [g, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using hk

variable {B} {v : Law ℕ} {c : ℚ}

/-- Expose one coordinate, distort on the new classes, then compress the tests
on that coordinate before applying the induction hypothesis. -/
theorem Safe.step (h : B.Safe s v c) (hp : p ∉ s) {L : ℕ} (hL : ∀ i, B.e i p ≤ L) :
    B.Safe (insert p s) (advance (B.pos p) L v) (c + charge (B.n p) v) := by
  obtain ⟨μ,hc,hcap⟩ := h
  obtain ⟨u,hu⟩ := B.uniform p
  choose d hd hbound using fun y => distort u (B.bad s p y)
  let μ' := μ.bind fun y => (d y).map (Function.update y p)
  refine ⟨μ', ?_, ?_⟩
  · change μ.ev (fun y => (d y).ev (fun x =>
       hit (B.covered (insert p s) (Function.update y p x)))) ≤ _
    calc
      _ ≤ μ.ev (fun y => hit (B.covered s y) +
          4/3 * loss (1/4) (B.load s (B.price s p) y)) := by
        apply μ.mono
        intro y
        refine ((d y).mono (B.covered_le hp y)).trans ?_
        rw [Law.add, Law.const, hd]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (loss_mono _ (B.bad_le u hu s y)) (by norm_num))
      _ ≤ _ := by
        rw [μ.add, μ.scale]
        exact add_le_add hc (mul_le_mul_of_nonneg_left
          (hcap _ (1/(4*(B.n p:ℚ))) _ B.price_nn (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (B.price_cap s p)) (by norm_num))
  · have hd' (y i) : (d y).ev (fun x => hit (B.test i p x)) ≤
        (geom (B.pos p) L).ev (fun k => hit (B.e i p ≤ k)) := by
      rw [geom_tail _ _ (hL i)]
      by_cases he : B.e i p = 0
      · simp [B.trivial i p _ he, he, tail]
      · linarith [hbound y (B.test i p), hu i (Nat.pos_of_ne_zero he)]
    exact B.update_capacity hp L μ v d hd' hcap

end Boxes
end
end Jordan
