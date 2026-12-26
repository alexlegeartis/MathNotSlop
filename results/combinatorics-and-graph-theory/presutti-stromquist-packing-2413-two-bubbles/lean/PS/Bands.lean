import PS.Limit

/-! The three initial bands are flat, rising, flat. A zero last width
recovers the two bands of §10. -/
noncomputable section
namespace PS
open Sig Set

def initial (a b c : ℝ) := ((start.flat a).up (b-a)).flat (c-b)
def bonus (a b c : ℝ) := a^4 + (b-a)^4 + (c-b)^4

def piece (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ a then 0 else if x ≤ b then x-a else if x ≤ c then b-a else f x

structure Bands (u : ℝ → ℝ) (a b c : ℝ) : Prop where
  ha : 0 ≤ a
  ab : a ≤ b
  bc : b ≤ c
  hc : c ≤ 1
  first : ∀ x ∈ Icc 0 a, u x = 0
  second : ∀ x ∈ Icc a b, u x = x-a
  third : ∀ x ∈ Icc b c, u x = b-a

variable {a b c x : ℝ} {u f : ℝ → ℝ}

lemma piece_bands (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (hc : c ≤ 1) (f) :
    Bands (piece a b c f) a b c := by
  refine ⟨ha,ab,bc,hc,?_,?_,?_⟩ <;> rintro x ⟨h,k⟩ <;> unfold piece <;> split_ifs <;> linarith

lemma piece_tail (ab : a ≤ b) (bc : b ≤ c) (e : f c = b-a) (hx : c ≤ x) :
    piece a b c f x = f x := by
  rcases eq_or_lt_of_le hx with rfl | h
  · unfold piece; split_ifs <;> linarith
  · simp [piece, not_le.mpr (ab.trans_lt (bc.trans_lt h)), not_le.mpr (bc.trans_lt h), h.not_ge]

lemma Bands.profile (h : Bands u a b c) (ht : Slopes u c 1) : Profile u := by
  refine ⟨h.first 0 ⟨le_rfl,h.ha⟩, ?_⟩
  have h₁ : Slopes u 0 a := by
    intro x y hx hxy hy
    rw [h.first x ⟨hx,hxy.trans hy⟩, h.first y ⟨hx.trans hxy,hy⟩]
    exact ⟨le_rfl,by linarith⟩
  have h₂ : Slopes u a b := by
    intro x y hx hxy hy
    rw [h.second x ⟨hx,hxy.trans hy⟩, h.second y ⟨hx.trans hxy,hy⟩]
    constructor <;> linarith
  have h₃ : Slopes u b c := by
    intro x y hx hxy hy
    rw [h.third x ⟨hx,hxy.trans hy⟩, h.third y ⟨hx.trans hxy,hy⟩]
    exact ⟨le_rfl,by linarith⟩
  exact h₁.join (h₂.join (h₃.join ht))

lemma piece_profile (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (hc : c ≤ 1)
    (e : f c = b-a) (ht : Slopes f c 1) : Profile (piece a b c f) :=
  (piece_bands ha ab bc hc f).profile
    (ht.congr (fun _ h => (piece_tail ab bc e h.1).symm))

lemma initial_boxes (a b c) : (initial a b c).boxes = bonus a b c := by
  simp [initial, bonus, start, Sig.flat, Sig.up]

lemma Bands.fit (h : Bands u a b c) (p : Profile u) :
    Fit u 0 c (initial a b c) ∧ (initial a b c).b = u c := by
  obtain ⟨ha,ab,bc,hc,h₁,h₂,h₃⟩ := h
  have f₁ := (fit_start u 0).flat p le_rfl ha (ab.trans (bc.trans hc)) (by
    intro t ht; simp [start,h₁ t ht])
  rw [sub_zero] at f₁
  have f₂ := f₁.up p ha ab (bc.trans hc) (by
    intro t ht
    simp only [Sig.flat, start, zero_add, h₂ t ht, sub_self, abs_zero]
    exact ⟨sub_nonneg.mpr ht.1, by linarith [ht.2], le_rfl⟩)
  refine ⟨f₂.flat p (ha.trans ab) bc hc ?_, ?_⟩
  · intro t ht
    simp only [Sig.flat, Sig.up, start, zero_add, h₃ t ht, sub_self, abs_zero]
    exact ⟨sub_nonneg.mpr ab, by linarith, le_rfl⟩
  · simp [initial, Sig.flat, Sig.up, start, h₃ c ⟨bc,le_rfl⟩]

lemma Bands.c0 (h : Bands u a b c) : 0 ≤ c := (h.ha.trans h.ab).trans h.bc

lemma Bands.small (h : Bands u a b c) : bonus a b c < 64 := by
  have le (x : ℝ) (l : 0 ≤ x) (r : x ≤ 1) : x^4 ≤ 1 :=
    (pow_le_pow_left₀ l r 4).trans (by norm_num)
  have ⟨ha,ab,bc,hc,_,_,_⟩ := h
  unfold bonus
  linarith [le a ha (ab.trans (bc.trans hc)), le (b-a) (sub_nonneg.mpr ab) (by linarith),
    le (c-b) (sub_nonneg.mpr bc) (by linarith)]

lemma Bands.integrals (h : Bands u a b c) (p : Profile u)
    (eq : EqOn u f (Icc c 1)) :
    (∫ x in (0:ℝ)..1, u x) = (initial a b c).area + (∫ x in c..1, f x) ∧
    (∫ x in (0:ℝ)..1, energy u x) = (initial a b c).cost + (∫ x in c..1, energy f x) := by
  have hf := (h.fit p).1
  have ha := hf.area
  have hc := hf.cost
  simp only [zero_mul, mul_zero, abs_nonpos_iff, sub_eq_zero] at ha hc
  have eq' : EqOn u f (uIcc c 1) := by rw [uIcc_of_le h.hc]; exact eq
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (p.int le_rfl h.c0 h.hc) (p.int h.c0 h.hc le_rfl), ← ha, intervalIntegral.integral_congr eq']
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (p.eint le_rfl h.c0 h.hc) (p.eint h.c0 h.hc le_rfl), ← hc]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [energy,eq' hx]

end PS
