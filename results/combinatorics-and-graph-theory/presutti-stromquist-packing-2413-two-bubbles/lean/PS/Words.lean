import PS.Cloud

/-! Alternating subwords under concatenation and reflection. -/
noncomputable section
namespace PS
open Cloud

variable {A B C D U V W Z : Line}

lemma Before.rev (h : Before A B) (i j) : ¬ B.pos j < A.pos i := (h i j).not_gt

lemma split_two (h : Before A V) (k : Before B U) :
    two (A.join U) (B.join V) = two A B + A.mass * V.mass + two U V := by
  unfold Before at h
  simp only [two, avg_join, avg_add]
  simp only [avg, h, k.rev, if_true, if_false, E_const, mul_one,
    mul_zero, add_zero, add_assoc]

lemma split_three (h : Before A V) (k : Before B U) (l : Before B W) (m : Before C V) :
    three (A.join U) (B.join V) (C.join W) =
      three A B C + two A B * W.mass + A.mass * two V W + three U V W := by
  unfold Before at h l
  simp only [three, two, avg_join, avg_add]
  simp only [avg, h, k.rev, l, m.rev, true_and, and_true,
    false_and, and_false, if_false, E_const, mul_E, mul_zero, add_zero]
  ring

lemma split_four (h : Before A V) (k : Before B U) (l : Before B W) (m : Before C V)
    (n : Before C Z) (o : Before D W) :
    four (A.join U) (B.join V) (C.join W) (D.join Z) =
      four A B C D + three A B C * Z.mass + two A B * two W Z + A.mass * three V W Z +
        four U V W Z := by
  have factor (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1:ℝ) else 0) =
        (if p then 1 else 0) * (if q then 1 else 0) := by split_ifs <;> simp_all
  unfold Before at h l n
  simp only [four, three, two, avg_join, avg_add]
  simp only [avg, h, k.rev, l, m.rev, n, o.rev,
    true_and, and_true, false_and, and_false, if_false, factor, E_const, mul_E, E_mul,
    mul_zero, add_zero]
  ring

def reflect (A : Line) := A.map (fun r => -r)

@[simp] lemma reflect_mass : (reflect A).mass = A.mass := rfl
@[simp] lemma reflect_fourth : (reflect A).fourth = A.fourth := rfl
@[simp] lemma reflect_two : two (reflect A) (reflect B) = two B A := by
  simp only [two, reflect, avg_map, neg_lt_neg_iff]
  rw [swap]

@[simp] lemma reflect_three : three (reflect A) (reflect B) (reflect C) = three C B A := by
  simp only [three, reflect, avg_map, neg_lt_neg_iff]
  conv_lhs =>
    arg 2; ext i; rw [swap]
  rw [swap]
  conv_lhs =>
    arg 2; ext k; rw [swap]
  simp only [and_comm]

@[simp] lemma reflect_four :
    four (reflect A) (reflect B) (reflect C) (reflect D) = four D C B A := by
  simp only [four, reflect, avg_map, neg_lt_neg_iff]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; rw [swap]
  conv_lhs =>
    arg 2; ext i; rw [swap]
  rw [swap]
  conv_lhs =>
    arg 2; ext k; arg 2; ext i; rw [swap]
  conv_lhs =>
    arg 2; ext k; rw [swap]
  conv_lhs =>
    arg 2; ext k; arg 2; ext i; rw [swap]
  simp only [and_comm, and_assoc]

end PS
