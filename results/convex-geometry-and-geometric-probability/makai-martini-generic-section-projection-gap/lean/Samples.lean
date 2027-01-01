import Base
open scoped BigOperators
namespace MM
noncomputable section
def t {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) / m
def aa {m} (i : Fin m) : ℝ := (1 - t i ^ 2) / (1 + t i ^ 2)
def bb {m} (i : Fin m) : ℝ := (2 * t i) / (1 + t i ^ 2)
lemma t_nonneg {m} (i : Fin m) : 0 ≤ t i := by
  unfold t; positivity
lemma t_lt_one {m} (i : Fin m) : t i < 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold t
  apply (div_lt_iff₀ hm).2
  simp [i.isLt]
lemma aa_pos {m} (i : Fin m) : 0 < aa i := by
  unfold aa
  apply div_pos _ (by positivity)
  have := t_nonneg i
  have := t_lt_one i
  nlinarith
lemma aa_bb_unit {m} (i : Fin m) : aa i * aa i + bb i * bb i = 1 := by
  unfold aa bb
  have H : (1 + t i ^ 2) ≠ 0 := by positivity
  field_simp
  ring
lemma bb_eq {m} (i : Fin m) : bb i = t i * (1+aa i) := by
  unfold aa bb
  have H : (1 + t i ^ 2) ≠ 0 := by positivity
  field_simp
  ring
lemma ab_injective {m} {i j : Fin m} (ha : aa i = aa j) (hb : bb i = bb j) : i=j := by
  have h := bb_eq i
  rw [hb,ha,bb_eq j] at h
  have ha0 := aa_pos j
  have ht : t i = t j := by
    exact (mul_right_cancel₀ (show 1+aa j ≠ 0 by linarith)) h.symm
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  unfold t at ht
  have hv : (i.val:ℝ) = j.val := (div_left_inj' hm).mp ht
  exact Fin.ext (by exact_mod_cast hv)
def sample {d m} (v w : V d) (i : Fin m) : V d := aa i • v + bb i • w
def orthoPair {d} (v w : V d) : Prop := unit v ∧ unit w ∧ dot v w = 0
lemma sample_dot_v {d m} {v w : V d} (h : orthoPair v w) (i : Fin m) :
    dot (sample v w i) v = aa i := by
  unfold sample
  have hv := h.1; change dot v v = 1 at hv
  have ho : dot w v = 0 := (dot_comm w v).trans h.2.2
  simp [dot_add_left,dot_smul_left,hv,ho]
lemma sample_dot_w {d m} {v w : V d} (h : orthoPair v w) (i : Fin m) :
    dot (sample v w i) w = bb i := by
  unfold sample
  have hw := h.2.1; change dot w w = 1 at hw
  simp [dot_add_left,dot_smul_left,h.2.2,hw]
lemma sample_unit {d m} {v w : V d} (h : orthoPair v w) (i : Fin m) :
    unit (sample v w i) := by
  unfold unit
  rw [show sample v w i = aa i • v + bb i • w by rfl, dot_add_right,
    dot_smul_right,dot_smul_right]
  -- Expand the first argument only via projections.
  have hv := sample_dot_v h i
  have hw := sample_dot_w h i
  change dot (sample v w i) v = aa i at hv
  change dot (sample v w i) w = bb i at hw
  change aa i * dot (sample v w i) v + bb i * dot (sample v w i) w = 1
  rw [hv,hw,aa_bb_unit]
lemma sample_inj {d m} {v w : V d} (h : orthoPair v w) :
    Function.Injective (sample (m:=m) v w) := by
  intro i j hij
  have hv := congrArg (fun x => dot x v) hij
  have hw := congrArg (fun x => dot x w) hij
  exact ab_injective ((sample_dot_v h i).symm.trans (hv.trans (sample_dot_v h j)))
    ((sample_dot_w h i).symm.trans (hw.trans (sample_dot_w h j)))
lemma sample_ne_neg {d m} {v w : V d} (h : orthoPair v w) (i j : Fin m) :
    sample v w i ≠ -sample v w j := by
  intro he
  have hh := congrArg (fun x => dot x v) he
  change dot (sample v w i) v = dot (-sample v w j) v at hh
  rw [dot_neg_left,sample_dot_v h i,sample_dot_v h j] at hh
  linarith [aa_pos i,aa_pos j]
def twoSided {d m} (v w : V d) : Fin m ⊕ Fin m → V d :=
  Sum.elim (sample v w) (fun i => -sample v w i)
lemma twoSided_inj {d m} {v w : V d} (h : orthoPair v w) :
    Function.Injective (twoSided (m:=m) v w) := by
  intro i j e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (sample_inj h e)
    | inr j => exact False.elim (sample_ne_neg h i j e)
  | inr i =>
    cases j with
    | inl j => exact False.elim (sample_ne_neg h j i e.symm)
    | inr j =>
      apply congrArg Sum.inr
      apply sample_inj h
      exact neg_injective e
lemma frame_pair {d k} {f : Fin k → V d} (hf : onFrame f)
    {i j : Fin k} (hij : i ≠ j) : orthoPair (f i) (f j) := by
  refine ⟨?_,?_,?_⟩
  · simpa [unit] using hf i i
  · simpa [unit] using hf j j
  · simpa [hij] using hf i j
end
end MM
