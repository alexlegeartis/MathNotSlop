import Steel.Model

/-! The all-distinct pattern and two pairs of three-state patterns suffice. -/

noncomputable section
namespace Steel
open Steel.Tree

def D : Site := (0, 1, 2, 3)
def X : Site := (0, 0, 2, 3)
def Y : Site := (0, 1, 2, 2)
def Z : Site := (0, 1, 0, 3)
def W : Site := (0, 1, 2, 1)

/-- Exactly one pendant edge of a cherry copies. -/
def single (a b : ℝ) := a * (1 - b) + b * (1 - a)

/-- All four leaves belong to different copying components. -/
def base (a b c d e : ℝ) := (1 - a * b) * (1 - c * d) - e * single a b * single c d

/-- A connected pair in a cherry, with the other two leaves separate. -/
def withinPair (a b c d e : ℝ) :=
  a * b * ((1 - e) * (1 - c * d) + e * (1 - c) * (1 - d))

/-- A connected pair across the central edge, with the other two leaves separate. -/
def across (a b c d e : ℝ) := e * a * c * (1 - b) * (1 - d)

def scaled (t : Tree) (p : Edges) (s : Site) := 256 * prob t p s

/-- Two complementary pairs in cherry order. A and B pick 12, 34 and 13, 24
respectively, while C picks 14, 23. -/
def masses (a b c d e : ℝ) : Tree → ℝ × ℝ
  | A => (withinPair a b c d e, withinPair c d a b e)
  | B => (across a b c d e, across b a d c e)
  | C => (across a b d c e, across b a c d e)

/-- In cherry order X, Y pick the matching indexed by t and Z, W pick this one. -/
def other : Tree → Tree
  | A => B
  | B => A
  | C => B

def excess (t : Tree) (p : Edges) (s : Site) :=
  64 * (prob t p s - prob t p D)

set_option maxHeartbeats 6000000 in
/-- Evaluate the hidden-state sums at the five patterns. -/
theorem readout (t : Tree) (p : Edges) :
    scaled t p D = base (p 0) (p 1) (p 2) (p 3) (p 4) ∧
    (excess t p X, excess t p Y) = masses (p 0) (p 1) (p 2) (p 3) (p 4) t ∧
    (excess t p Z, excess t p W) = masses (p 0) (p 1) (p 2) (p 3) (p 4) (other t) := by
  cases t <;>
    simp (config := {decide := true}) only [scaled, excess, prob, order, step, State,
      Fin.sum_univ_four, D, X, Y, Z, W, ↓reduceIte, masses, other, base, single,
      withinPair, across, Prod.mk.injEq] <;>
    (repeat' apply And.intro) <;> ring

section
variable {a b c d e : ℝ}

private theorem spare (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < 1 - a * b :=
  sub_pos.mpr ((mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2)

/-- The two true cherries give a strictly larger product than the crossed pairs. -/
theorem cherries_win (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hc : 0 < c ∧ c < 1) (hd : 0 < d ∧ d < 1) (he : 0 < e ∧ e < 1) :
    (masses a b c d e B).1 * (masses a b c d e B).2 <
    (masses a b c d e A).1 * (masses a b c d e A).2 := by
  have hs := spare ha hb
  have ht := spare hc hd
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hc, hc'⟩ := hc
  obtain ⟨hd, hd'⟩ := hd
  obtain ⟨he, he'⟩ := he
  simp only [masses, withinPair, across]
  calc
    _ = a * b * (e * (1 - c) * (1 - d)) * (c * d * (e * (1 - a) * (1 - b))) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos
      · exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (by positivity)) (by positivity)
      · exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (by positivity)) (by positivity)
      · positivity
      · positivity

/-- The separate-leaf event and the two exact-pair events are disjoint. -/
theorem mass_bound (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hc : 0 < c ∧ c < 1) (hd : 0 < d ∧ d < 1) (he : 0 < e ∧ e < 1) (k : Tree) :
    let m := masses a b c d e k
    0 ≤ m.1 ∧ 0 ≤ m.2 ∧ base a b c d e + m.1 + m.2 ≤ 1 := by
  have hs := spare ha hb
  have ht := spare hc hd
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hc, hc'⟩ := hc
  obtain ⟨hd, hd'⟩ := hd
  obtain ⟨he, he'⟩ := he
  have hr : 0 < single a b := by unfold single; positivity
  have hu : 0 < single c d := by unfold single; positivity
  cases k <;> simp only [masses, withinPair, across, base] <;>
    refine ⟨by positivity, by positivity, ?_⟩ <;> apply sub_nonneg.mp
  · have h : 0 ≤ a * b * c * d + e * single a b * single c d +
        e * a * b * single c d + e * c * d * single a b := by positivity
    unfold single at h ⊢
    linarith only [h]
  · have h : 0 ≤ a * b * (1 - c * d) + c * d + e * a * d * (1 - b) * (1 - c) + e * b * c * (1 - a) * (1 - d) :=
      by positivity
    unfold single
    linarith only [h]
  · have h : 0 ≤ a * b * (1 - c * d) + c * d + e * a * c * (1 - b) * (1 - d) + e * b * d * (1 - a) * (1 - c) :=
      by positivity
    unfold single
    linarith only [h]
end


def contrast (t : Tree) (p : Edges) :=
  (prob t p X - prob t p D) * (prob t p Y - prob t p D) -
  (prob t p Z - prob t p D) * (prob t p W - prob t p D)

theorem contrast_sign {p : Edges} (hp : Legal p) :
    0 < contrast A p ∧ contrast B p < 0 := by
  let m := masses (p 0) (p 1) (p 2) (p 3) (p 4)
  have key (t : Tree) : 4096 * contrast t p =
      (m t).1 * (m t).2 - (m (other t)).1 * (m (other t)).2 := by
    obtain ⟨_, h, h'⟩ := readout t p
    dsimp only [m]
    rw [← h, ← h']
    unfold contrast excess
    ring
  have h : (m B).1 * (m B).2 < (m A).1 * (m A).2 :=
    cherries_win (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
  have hA := key A
  have hB := key B
  simp only [other] at hA hB
  constructor <;> linarith only [h, hA, hB]

/-- The two choices of complementary repeated pairs. -/
def Partners (u v : Site) : Prop := (u = X ∧ v = Y) ∨ (u = Z ∧ v = W)

theorem scaled_bound (t : Tree) {p : Edges} (hp : Legal p)
    {u v : Site} (h : Partners u v) :
    scaled t p D ≤ scaled t p u ∧ scaled t p D ≤ scaled t p v ∧
    2 * scaled t p D + scaled t p u + scaled t p v ≤ 4 := by
  obtain ⟨hD, h₁, h₂⟩ := readout t p
  obtain ⟨k, hk⟩ : ∃ k, (excess t p u, excess t p v) =
      masses (p 0) (p 1) (p 2) (p 3) (p 4) k := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, h₁⟩
    · exact ⟨other t, h₂⟩
  have hb := mass_bound (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) k
  rw [← hk, ← hD] at hb
  simp only [excess, scaled] at hb ⊢
  constructor
  · linarith only [hb.1]
  exact ⟨by linarith only [hb.2.1], by linarith only [hb.2.2]⟩

end Steel
