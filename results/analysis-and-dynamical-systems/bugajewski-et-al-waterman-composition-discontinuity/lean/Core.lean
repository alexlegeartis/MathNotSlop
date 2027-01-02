import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open Set MeasureTheory Filter Function
open scoped ENNReal Topology
namespace Water
/-- Ordered finite interval family; the order of the enumeration is unrestricted.
Degenerate intervals have zero contribution. -/
structure Fam (n : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  ha : ∀ i<n, 0≤a i
  hab : ∀ i<n, a i≤b i
  hb : ∀ i<n, b i≤1
  apart : ∀ i<n, ∀ j<n, i≠j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))
def Fam.cut {n m : ℕ} (f : Fam n) (h : m≤n) : Fam m where
  a:=f.a
  b:=f.b
  ha:=fun i hi=>f.ha i (hi.trans_le h)
  hab:=fun i hi=>f.hab i (hi.trans_le h)
  hb:=fun i hi=>f.hb i (hi.trans_le h)
  apart:=fun i hi j hj hne=>f.apart i (hi.trans_le h) j (hj.trans_le h) hne
def Fam.tail {n m : ℕ} (f : Fam n) : Fam (n-m) where
  a:=fun i=>f.a (m+i)
  b:=fun i=>f.b (m+i)
  ha:=fun i hi=>f.ha _ (by omega)
  hab:=fun i hi=>f.hab _ (by omega)
  hb:=fun i hi=>f.hb _ (by omega)
  apart:=fun i hi j hj hne=>f.apart _ (by omega) _ (by omega) (by omega)
def Fam.empty : Fam 0 where
  a:=fun _=>0
  b:=fun _=>0
  ha:=by omega
  hab:=by omega
  hb:=by omega
  apart:=by omega
def Fam.single {t : ℝ} (ht: t∈Icc (0:ℝ) 1) : Fam 1 where
  a:=fun _=>0
  b:=fun _=>t
  ha:=by simp
  hab:=fun _ _=>ht.1
  hb:=fun _ _=>ht.2
  apart:=by omega
theorem lengths {n : ℕ} (f : Fam n) : ∑ i ∈ Finset.range n, (f.b i-f.a i) ≤ 1 := by
  let S : Fin n → Set ℝ := fun i=>Ioo (f.a i) (f.b i)
  have hD : Pairwise (Disjoint on S) := by
    intro i j h
    exact f.apart i i.isLt j j.isLt (fun h' => h (Fin.ext h'))
  have hM : ∀ i, MeasurableSet (S i) := fun _=>measurableSet_Ioo
  have hU : (⋃ i, S i) ⊆ Ioo (0:ℝ) 1 := by
    rintro z ⟨_,⟨⟨i,rfl⟩,hz⟩⟩
    exact ⟨(f.ha i i.isLt).trans_lt hz.1,hz.2.trans_le (f.hb i i.isLt)⟩
  have B := measure_mono (μ:=volume) hU
  rw [measure_iUnion hD hM,tsum_fintype,Real.volume_Ioo] at B
  have E : ∀ i : Fin n, volume (S i)=ENNReal.ofReal (f.b i-f.a i) := fun i=>Real.volume_Ioo
  simp_rw [E,sub_zero] at B
  have E' := ENNReal.ofReal_sum_of_nonneg (s:=(Finset.univ : Finset (Fin n))) (f:=fun i => f.b i-f.a i) (fun i _=>sub_nonneg.mpr (f.hab i i.isLt))
  rw [←E',ENNReal.ofReal_le_ofReal_iff (by norm_num)] at B
  simpa [Fin.sum_univ_eq_sum_range] using B
noncomputable def wlog (α : ℝ) (i : ℕ) : ℝ := (Real.log ((i:ℝ)+2))^(-α)
def Waterman (w : ℕ→ℝ) : Prop := (∀ i,0<w i) ∧ Antitone w ∧ ¬Summable w
noncomputable def total (w : ℕ→ℝ) (x : ℝ→ℝ) {n : ℕ} (f : Fam n) : ℝ :=
  ∑ i ∈ Finset.range n, w i*|x (f.b i)-x (f.a i)|
def Values (w : ℕ→ℝ) (x : ℝ→ℝ) : Set ℝ := {z|∃ (n : ℕ) (f : Fam n),total w x f=z}
def BV (w : ℕ→ℝ) (x : ℝ→ℝ) : Prop := BddAbove (Values w x)
noncomputable def V (w : ℕ→ℝ) (x : ℝ→ℝ) := sSup (Values w x)
noncomputable def N (w : ℕ→ℝ) (x : ℝ→ℝ) := |x 0|+V w x
def shift (w : ℕ→ℝ) (m : ℕ) (i : ℕ) := w (m+i)
theorem zero_mem (w : ℕ→ℝ) (x : ℝ→ℝ) : 0 ∈ Values w x := ⟨0,Fam.empty,by simp [total]⟩
theorem le_V {w : ℕ→ℝ} {x : ℝ→ℝ} (h : BV w x) {n : ℕ} (f : Fam n) : total w x f≤V w x :=

  le_csSup h ⟨n,f,rfl⟩
theorem V_le {w : ℕ→ℝ} {x : ℝ→ℝ} {C : ℝ} (H : ∀ n (f : Fam n),total w x f≤C) : V w x≤C :=
  csSup_le ⟨0,zero_mem _ _⟩ (by rintro z ⟨n,f,rfl⟩; exact H n f)
theorem BV_of_bound {w : ℕ→ℝ} {x : ℝ→ℝ} {C : ℝ} (H : ∀ n (f : Fam n),total w x f≤C) : BV w x :=
  ⟨C,by rintro z ⟨n,f,rfl⟩; exact H n f⟩
theorem V_nonneg {w : ℕ→ℝ} {x : ℝ→ℝ} (h : BV w x) : 0≤V w x := le_csSup h (zero_mem _ _)
theorem N_nonneg {w : ℕ→ℝ} {x : ℝ→ℝ} (h : BV w x) : 0≤N w x := add_nonneg (abs_nonneg _) (V_nonneg h)
theorem V_const (w : ℕ→ℝ) (c : ℝ) : BV w (fun _=>c) ∧ V w (fun _=>c)=0 := by
  have h : ∀ n (f : Fam n), total w (fun _=>c) f≤0 := by intro n f; simp [total]
  exact ⟨BV_of_bound h,le_antisymm (V_le h) (V_nonneg (BV_of_bound h))⟩
theorem BV_shift {w : ℕ→ℝ} {x : ℝ→ℝ} (hw : Antitone w) (h : BV w x) (m : ℕ) : BV (shift w m) x := by
  apply BV_of_bound (C:=V w x)
  intro n f
  apply le_trans _ (le_V h f)
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hw (by omega)) (abs_nonneg _)
theorem V_shift {w : ℕ→ℝ} {x : ℝ→ℝ} (hw : Antitone w) (h : BV w x) (m : ℕ) : V (shift w m) x≤V w x := by
  apply V_le
  intro n f
  apply le_trans _ (le_V h f)
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hw (by omega)) (abs_nonneg _)
theorem total_add_bound {w : ℕ→ℝ} (hw : ∀ i,0≤w i) (x y : ℝ→ℝ) {n : ℕ} (f : Fam n) :
    total w (fun z=>x z+y z) f≤total w x f+total w y f := by
  unfold total
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [←mul_add,show x (f.b i)+y (f.b i)-(x (f.a i)+y (f.a i)) =
    (x (f.b i)-x (f.a i))+(y (f.b i)-y (f.a i)) by ring]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (hw i)
theorem BV_add {w : ℕ→ℝ} (hw : ∀ i,0≤w i) {x y : ℝ→ℝ} (hx : BV w x) (hy : BV w y) :
    BV w (fun z=>x z+y z) := BV_of_bound (fun _ f=>(total_add_bound hw x y f).trans (add_le_add (le_V hx f) (le_V hy f)))
theorem V_add {w : ℕ→ℝ} (hw : ∀ i,0≤w i) {x y : ℝ→ℝ} (hx : BV w x) (hy : BV w y) :
    V w (fun z=>x z+y z)≤V w x+V w y := V_le (fun _ f=>(total_add_bound hw x y f).trans (add_le_add (le_V hx f) (le_V hy f)))
theorem BV_neg {w : ℕ→ℝ} {x : ℝ→ℝ} (hx : BV w x) : BV w (fun z=>-x z) := by
  apply BV_of_bound (C:=V w x)
  intro n f
  have h : total w (fun z=>-x z) f=total w x f := by unfold total; simp only [neg_sub_neg,abs_sub_comm]
  rw [h]; exact le_V hx f
theorem BV_sub {w : ℕ→ℝ} (hw : ∀ i,0≤w i) {x y : ℝ→ℝ} (hx : BV w x) (hy : BV w y) : BV w (fun z=>x z-y z) := by
  simpa only [sub_eq_add_neg] using BV_add hw hx (BV_neg hy)
theorem point_bound {w : ℕ→ℝ} (hw : 0<w 0) {x : ℝ→ℝ} (hx : BV w x) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    |x t|≤|x 0|+V w x/w 0 := by
  have h := le_V hx (Fam.single ht)
  simp [total,Fam.single] at h
  have H : |x t-x 0|≤V w x/w 0 := (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using h)
  have hh := abs_add_le (x t-x 0) (x 0)
  rw [sub_add_cancel] at hh
  linarith
def LocLip (h : ℝ→ℝ) : Prop := ∀ R>0, ∃ L≥0, ∀ x y, |x|≤R → |y|≤R → |h x-h y|≤L*|x-y|
def Acts (w : ℕ→ℝ) (h : ℝ→ℝ) : Prop := ∀ x, BV w x→BV w (h ∘ x)
theorem lip_total {w : ℕ→ℝ} (hw : ∀ i,0≤w i) {h x : ℝ→ℝ} {L : ℝ}
    (H : ∀ a∈Icc (0:ℝ) 1, ∀ b∈Icc (0:ℝ) 1, |h (x b)-h (x a)|≤L*|x b-x a|) {n : ℕ} (f : Fam n) :
    total w (h ∘ x) f≤L*total w x f := by
  unfold total
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have ha : f.a i∈Icc (0:ℝ) 1 := ⟨f.ha i hi',(f.hab i hi').trans (f.hb i hi')⟩
  have hb : f.b i∈Icc (0:ℝ) 1 := ⟨(f.ha i hi').trans (f.hab i hi'),f.hb i hi'⟩
  dsimp [Function.comp_def]
  calc
    _ ≤ w i*(L*|x (f.b i)-x (f.a i)|) := mul_le_mul_of_nonneg_left (H (f.a i) ha (f.b i) hb) (hw i)
    _ = _ := by ring
theorem acts_of_locLip {w : ℕ→ℝ} (hw : ∀ i,0<w i) {h : ℝ→ℝ} (H : LocLip h) : Acts w h := by
  intro x hx
  let R:=1+|x 0|+V w x/w 0
  have hr : 0<R := by dsimp [R]; linarith [abs_nonneg (x 0),div_nonneg (V_nonneg hx) (hw 0).le]
  obtain ⟨L,hL,hLip⟩:=H R hr
  apply BV_of_bound (C:=L*V w x)
  intro n f
  apply (lip_total (fun i=>(hw i).le) (L:=L) ?_ f).trans
    (mul_le_mul_of_nonneg_left (le_V hx f) hL)
  intro a ha b hb
  exact hLip (x b) (x a) ((point_bound (hw 0) hx hb).trans (by dsimp [R]; linarith))
    ((point_bound (hw 0) hx ha).trans (by dsimp [R]; linarith))
end Water
