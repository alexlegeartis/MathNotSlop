import PS.Cloud

/-! The seven possible segment words of a sorted occurrence. Coordinates
are order coordinates, so gaps and segment lengths play no role. -/
noncomputable section
namespace PS
open Cloud

abbrev Axis := ℕ ×ₗ ℝ
abbrev Pt := Axis × Axis
def bot (u : ℝ) : Pt := (toLex (1,u), toLex (0,-u))
def top (u : ℝ) : Pt := (toLex (1,u), toLex (2,-u))
def lft (u : ℝ) : Pt := (toLex (0,u), toLex (1,u))
def rgt (u : ℝ) : Pt := (toLex (2,u), toLex (1,u))

def layout (B T : Line) :=
  ((B.map bot).join (T.map top)).join ((T.map lft).join (B.map rgt))

def count (L : Cloud Pt) := L.avg fun a => L.avg fun b => L.avg fun c => L.avg fun d =>
  hit Prod.fst Prod.snd a b c d

lemma count_score (L : Cloud Pt) :
    count L = score L.w (Prod.fst ∘ L.pos) (Prod.snd ∘ L.pos) := by
  simp only [count, avg, E, score, Finset.mul_sum, mul_assoc, hit, Function.comp_apply]
  rfl

lemma simple_layout (B T : Line) (hb : B.Simple) (ht : T.Simple) (hd : B.Apart T) :
    Function.Injective (Prod.fst ∘ (layout B T).pos) ∧
    Function.Injective (Prod.snd ∘ (layout B T).pos) := by
  have eq (a b : ℕ) (x y : ℝ) : toLex (a,x) = toLex (b,y) ↔ a = b ∧ x = y := by
    simp
  constructor <;> intro i j <;> rcases i with ((i|i)|(i|i)) <;>
    rcases j with ((j|j)|(j|j)) <;>
    simp [layout, join, map, bot, top, lft, rgt, eq, Function.comp_apply,
      (show Function.Injective B.pos from hb).eq_iff, (show Function.Injective T.pos from ht).eq_iff]
  all_goals intro h; first | exact hd _ _ h | exact hd _ _ h.symm

set_option maxHeartbeats 2500000 in
theorem count_layout (B T : Line) : count (layout B T) =
    (two T B)^2 + (three B T B + three T B T) * (B.mass + T.mass) + 2 * four B T B T := by
  simp only [count, layout, avg_join, avg_map, avg_add]
  simp [hit, bot, top, lft, rgt, Prod.Lex.lt_iff, avg_const]
  have no₁ (a b c d : ℝ) (P : Prop) :
      ¬(a < b ∧ b < c ∧ c < d ∧ a < c ∧ d < a ∧ P) := by grind
  have no₂ (a b c d : ℝ) :
      ¬(a < b ∧ b < c ∧ c < d ∧ a < c ∧ d < a) := by grind
  have no₃ (a b c d : ℝ) :
      ¬(a < b ∧ b < c ∧ c < d ∧ d < a ∧ b < d) := by grind
  have no₄ (a b c d : ℝ) :
      ¬(b < c ∧ c < d ∧ c < a ∧ a < d ∧ d < b) := by grind
  have no₅ (a b c d : ℝ) :
      ¬(a < b ∧ b < c ∧ c < a ∧ a < d ∧ d < b) := by grind
  have ok₁ (a b c d : ℝ) :
      (a < b ∧ b < c ∧ c < d ∧ a < c ∧ b < d) ↔ a < b ∧ b < c ∧ c < d := by grind
  have ok₂ (a b c : ℝ) : (a < b ∧ b < c ∧ a < c) ↔ a < b ∧ b < c := by grind
  have ok₃ (a b c : ℝ) : (a < b ∧ a < c ∧ c < b) ↔ a < c ∧ c < b := by grind
  have ok₄ (a b c d : ℝ) :
      (a < b ∧ c < d ∧ c < a ∧ a < d ∧ d < b) ↔ c < a ∧ a < d ∧ d < b := by grind
  simp only [no₁, no₂, no₃, no₄, no₅, and_false, if_false, avg_const, mul_zero, zero_add, add_zero,
    ok₁, ok₂, ok₃, ok₄, mul_avg]
  have t1 :
      (B.avg fun a => T.avg fun b => B.avg fun c =>
        if a < b ∧ b < c then B.mass else 0) = three B T B * B.mass := by
    simp only [three, ← avg_mul, ite_mul, one_mul, zero_mul]
  have t2 :
      (T.avg fun a => T.avg fun b => B.avg fun c => B.avg fun d =>
        if b < c ∧ a < d then (1:ℝ) else 0) = (two T B)^2 := by
    have factor (p q : Prop) [Decidable p] [Decidable q] :
        (if p ∧ q then (1:ℝ) else 0) =
          (if p then 1 else 0) * (if q then 1 else 0) := by by_cases a : p <;> by_cases b : q <;> simp [a,b]
    simp only [factor, mul_avg, avg_mul, two, sq]
  have t3 :
      (T.avg fun a => T.avg fun b => B.avg fun c =>
        if a < c ∧ c < b then (1:ℝ) else 0) = three T B T := by
    conv_lhs => arg 2; ext; rw [swap]
    rfl
  have t4 :
      (T.avg fun a => B.avg fun c => B.avg fun d =>
        if c < a ∧ a < d then (1:ℝ) else 0) = three B T B := by
    rw [swap]; rfl
  have t5 :
      (T.avg fun a => T.avg fun b => B.avg fun c => B.avg fun d =>
        if c < a ∧ a < d ∧ d < b then (1:ℝ) else 0) = four B T B T := by
    conv_lhs => arg 2; ext; rw [swap]
    rw [swap]
    conv_lhs => arg 2; ext; arg 2; ext; rw [swap]
    rfl
  rw [t1, t2, t3, t4, t5]
  unfold three four
  ring

end PS
