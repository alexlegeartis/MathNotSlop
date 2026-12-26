import PS.Compact

/-! Rationalize a strict comparison. The first three widths get one
extra unit each, so even a degenerate limiting band becomes positive.
Put unused mass at the end. -/
noncomputable section
namespace PS.Round
open Sig Filter Topology

def RatVal (x : ℝ) : Prop := ∃ q : ℚ, x = q

lemma rat_nat (n : ℕ) : RatVal n := ⟨n, by simp⟩
lemma rat_ofNat (n : ℕ) [n.AtLeastTwo] : RatVal (OfNat.ofNat n : ℝ) := ⟨n, by simp; rfl⟩
lemma rat_zero : RatVal 0 := ⟨0,by norm_num⟩
lemma rat_one : RatVal 1 := ⟨1,by norm_num⟩
lemma rat_add {x y} (h : RatVal x) (k : RatVal y) : RatVal (x+y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := k; exact ⟨a+b,by simp⟩
lemma rat_sub {x y} (h : RatVal x) (k : RatVal y) : RatVal (x-y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := k; exact ⟨a-b,by simp⟩
lemma rat_mul {x y} (h : RatVal x) (k : RatVal y) : RatVal (x*y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := k; exact ⟨a*b,by simp⟩
lemma rat_div {x y} (h : RatVal x) (k : RatVal y) : RatVal (x/y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := k; exact ⟨a/b,by simp⟩
lemma rat_pow {x} (n : ℕ) (h : RatVal x) : RatVal (x^n) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a^n,by simp⟩
lemma rat_neg {x} (h : RatVal x) : RatVal (-x) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨-a,by simp⟩

macro "rational" : tactic => `(tactic|
  with_reducible repeat' first | assumption | exact rat_zero | exact rat_one
                                 | apply rat_ofNat | apply rat_nat | apply rat_add | apply rat_sub | apply rat_mul
                                 | apply rat_neg | apply rat_div | apply rat_pow)

def RationalSig (s : Sig) :=
  RatVal s.b ∧ RatVal s.t ∧ RatVal s.q ∧ RatVal s.v ∧ RatVal s.z ∧ RatVal s.d

variable {s t : Sig} {a b c x y : ℝ}

lemma RationalSig.up (h : RationalSig s) (r : RatVal x) : RationalSig (s.up x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [RationalSig,Sig.up]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rational

lemma RationalSig.flat (h : RationalSig s) (r : RatVal x) : RationalSig (s.flat x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [RationalSig,Sig.flat]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rational

def price (s : Sig) (a b c : ℝ) := 3/32*s.value / (1-bonus a b c/64)

lemma RationalSig.price_rat (h : RationalSig s) (ha : RatVal a) (hb : RatVal b)
    (hc : RatVal c) : RatVal (price s a b c) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [price, value, cost, area, bonus]
  rational

/-- A sequence of rational unfilled steps after the three recursion bands. -/
inductive Tail (s : Sig) : Sig → Prop
  | nil : Tail s s
  | up {t w} : Tail s t → RatVal w → 0 ≤ w → Tail s (t.up w)
  | flat {t w} : Tail s t → RatVal w → 0 ≤ w → Tail s (t.flat w)

lemma Tail.rat (h : Tail s t) (hs : RationalSig s) : RationalSig t := by
  induction h with
  | nil => exact hs
  | up _ r _ ih => exact ih.up r
  | flat _ r _ ih => exact ih.flat r

lemma Tail.built (h : Tail s t) (hs : s.Built) : t.Built ∧ s.boxes ≤ t.boxes := by
  induction h with
  | nil => exact ⟨hs,le_rfl⟩
  | @up t w _ _ hw ih =>
    exact ⟨ih.1.up hw, ih.2.trans (le_add_of_nonneg_right (by positivity : 0 ≤ w^4))⟩
  | @flat t w _ _ hw ih =>
    exact ⟨ih.1.flat hw, ih.2.trans (le_add_of_nonneg_right (by positivity : 0 ≤ w^4))⟩

structure Certificate (a b c : ℝ) (s : Sig) : Prop where
  ra : RatVal a
  rb : RatVal b
  rc : RatVal c
  ha : 0 < a
  ab : a < b
  bc : b < c
  hc : c < 1
  tail : Tail (initial a b c) s
  total : s.width = 1

theorem Certificate.valid (h : Certificate a b c s) :
    RatVal (price s a b c) ∧ (∃ L, Draw s L ∧ count L = s.value) := by
  have h₁ := h.ha.le
  have h₂ := sub_nonneg.mpr h.ab.le
  have h₃ := sub_nonneg.mpr h.bc.le
  have hs : RationalSig start := by simp [RationalSig,start,rat_zero]
  have hi := ((hs.flat h.ra).up (rat_sub h.rb h.ra)).flat (rat_sub h.rc h.rb)
  obtain ⟨hb,_⟩ := h.tail.built (((Built.nil.flat h₁).up h₂).flat h₃)
  obtain ⟨L,hl⟩ := draw hb
  exact ⟨(h.tail.rat hi).price_rat h.ra h.rb h.rc, ⟨L,hl,(hl.plot h.total).2.2.2.2⟩⟩

def unit (n : ℕ) := 1/((n:ℝ)+4)
def cut (x : ℝ) (n : ℕ) := (⌊x*n⌋₊ : ℝ)*unit n
def pad (x : ℝ) (n : ℕ) := cut x n + unit n

lemma unit_pos (n) : 0 < unit n := by unfold unit; positivity
lemma cut_nn (x n) : 0 ≤ cut x n := mul_nonneg (by positivity) (unit_pos n).le
lemma pad_pos (x n) : 0 < pad x n := add_pos_of_nonneg_of_pos (cut_nn x n) (unit_pos n)
lemma cut_le (h : 0 ≤ x) (n) : cut x n ≤ x*n*unit n :=
  mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg h (by positivity))) (unit_pos n).le

lemma unit_zero : Tendsto unit atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma cut_lim (h : 0 ≤ x) : Tendsto (cut x) atTop (𝓝 x) := by
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)*unit n) atTop (𝓝 1) := by
    have h₂ := tendsto_const_nhds (x := (1:ℝ)) |>.sub (unit_zero.const_mul 4)
    simp only [mul_zero,sub_zero] at h₂
    apply h₂.congr'
    filter_upwards with n
    unfold unit
    field_simp
    ring
  have h₃ := ((tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop).mul h₁
  rw [mul_one] at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,cut]
  field_simp

lemma pad_lim (h : 0 ≤ x) : Tendsto (pad x) atTop (𝓝 x) := by
  simpa using (cut_lim h).add unit_zero
lemma cut_rat (x n) : RatVal (cut x n) := by unfold cut unit; rational
lemma pad_rat (x n) : RatVal (pad x n) := by unfold pad cut unit; rational

end PS.Round
