import PS.Finite

/-! Lexicographic substitution. The four factors of a hit either lie in
different boxes or are entirely in one box. -/

open Finset Filter Topology
noncomputable section
namespace PS
variable {ι κ X Y U V : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder U] [LinearOrder V]

def inside (x : ι → X) (u : κ → U) (p : ι × κ) : X ×ₗ U := toLex (x p.1, u p.2)

private lemma inside_lt (x : ι → X) (u : κ → U) (i j : ι) (k l : κ) :
    inside x u (i,k) < inside x u (j,l) ↔ x i < x j ∨ x i = x j ∧ u k < u l :=
  Prod.Lex.lt_iff

open Classical in
def localHit (u : κ → U) (v : κ → V) (a b c d : ι) (i j k l : κ) :=
  if b = a ∧ c = a ∧ d = a then hit u v i j k l else (0:ℝ)

open Classical in
lemma inside_hit (x : ι → X) (y : ι → Y) (u : κ → U) (v : κ → V)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (a b c d : ι) (i j k l : κ) :
    hit (inside x u) (inside y v) (a,i) (b,j) (c,k) (d,l) =
    hit x y a b c d + localHit u v a b c d i j k l := by
  unfold hit localHit
  simp only [inside_lt, hx.eq_iff, hy.eq_iff]
  by_cases h : b = a ∧ c = a ∧ d = a
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [hit]
  rw [if_neg h, add_zero]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    have hX : x a ≤ x b ∧ x b ≤ x c ∧ x c ≤ x d := by grind
    have hY : y c ≤ y a ∧ y a ≤ y d ∧ y d ≤ y b := by grind
    have eX : ∀ i j, x i = x j → i = j := fun _ _ h => hx h
    have eY : ∀ i j, y i = y j → i = j := fun _ _ h => hy h
    grind
  · grind

variable [Fintype ι] [Fintype κ]

lemma group_score (w : ι → ℝ) (z : ι → κ → ℝ) (x : ι → X) (y : ι → Y)
    (u : κ → U) (v : κ → V) :
    score (fun p : ι × κ => w p.1 * z p.1 p.2) (inside x u) (inside y v) =
      ∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
        (∑ i, ∑ j, ∑ k, ∑ l, z a i * z b j * z c k * z d l *
          hit (inside x u) (inside y v) (a,i) (b,j) (c,k) (d,l)) := by
  simp only [score, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  iterate 5 apply sum_congr rfl; intro _ _
  ring

open Classical in
theorem inflate_by (w : ι → ℝ) (z : ι → κ → ℝ) (x : ι → X) (y : ι → Y)
    (u : κ → U) (v : κ → V) (hz : ∀ a, ∑ i, z a i = 1)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    score (fun p : ι × κ => w p.1 * z p.1 p.2) (inside x u) (inside y v) =
      score w x y + ∑ i, w i ^ 4 * score (z i) u v := by
  rw [group_score]
  have each (a b c d : ι) :
      (∑ i, ∑ j, ∑ k, ∑ l, z a i * z b j * z c k * z d l *
        hit (inside x u) (inside y v) (a,i) (b,j) (c,k) (d,l)) =
      hit x y a b c d + if b = a ∧ c = a ∧ d = a then score (z a) u v else 0 := by
    simp only [inside_hit x y u v hx hy, mul_add, sum_add_distrib]
    congr 1
    · simp only [← sum_mul, ← mul_sum, hz, one_mul, mul_one]
    · by_cases h : b = a ∧ c = a ∧ d = a
      · obtain ⟨rfl,rfl,rfl⟩ := h
        simp [localHit,score]
      · simp [localHit,h]
  simp only [each, mul_add, sum_add_distrib, ite_and, mul_ite, mul_zero]
  unfold score
  congr 1
  apply sum_congr rfl
  intro a _
  simp [pow_succ, mul_assoc]

end PS
