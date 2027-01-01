import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology Finset
namespace CatalanConv
noncomputable section
variable {b d f : ℕ → ℝ}
def mass (b d : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Icc 1 n, |d i| * b (n-i)

lemma inward (hb : ∀ i, 0 < b i) (hl : Monotone (fun i => b (i+1)/b i))
    (i j : ℕ) (h : i+2 ≤ j) :
    b (i+2) * b j ≤ b 2 * b (j+i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have H := (div_le_div_iff₀ (hb (i+2)) (hb j)).mp (hl (show i+2 ≤ j by omega))
    have L := ih (j+1) (by omega)
    rw [show j+1+i=j+i.succ by omega] at L
    rw [show i.succ+2=i+2+1 by omega]
    exact H.trans (by rw [mul_comm (b (j+1))]; exact L)

lemma middle (hb : ∀ i, 0 < b i) (hl : Monotone (fun i => b (i+1)/b i))
    {i n : ℕ} (hi : 2 ≤ i) (hn : i ≤ n-2) :
    b i * b (n-i) ≤ b 2 * b (n-2) := by
  by_cases h : i ≤ n-i
  · have H := inward hb hl (i-2) (n-i) (by omega)
    rwa [show i-2+2=i by omega,show n-i+(i-2)=n-2 by omega] at H
  · have H := inward hb hl (n-i-2) i (by omega)
    rw [show n-i-2+2=n-i by omega,show i+(n-i-2)=n-2 by omega,mul_comm (b (n-i))] at H
    exact H

lemma mass_small (hb : ∀ i, 0 < b i) (hl : Monotone (fun i => b (i+1)/b i))
    (h1 : Tendsto (fun n => b (n-1)/b n) atTop (𝓝 0))
    (h2 : Tendsto (fun n : ℕ => (n:ℝ)*b (n-2)/b n) atTop (𝓝 0))
    (hd : Tendsto (fun n => d n/b n) atTop (𝓝 0)) :
    Tendsto (fun n => mass b d n / b n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hd.abs.bddAbove_range
  have B (i : ℕ) : |d i| ≤ C * b i := by
    have H : |d i/b i| ≤ C := hC (Set.mem_range_self i)
    rwa [abs_div,abs_of_pos (hb i),div_le_iff₀ (hb i)] at H
  have cp : 0 ≤ C := le_of_mul_le_mul_right ((show 0*b 0 ≤ |d 0| by simp).trans (B 0)) (hb 0)
  have L := ((h2.const_mul (C*b 2)).add (h1.const_mul (2*C*b 1))).add (hd.abs.mul_const (b 0))
  simp only [abs_zero,mul_zero,zero_mul,add_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hb _).le) (hb n).le
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  let A := C*b 2*b (n-2)
  let E := C*b 1*b (n-1)
  have ap : 0 ≤ A := mul_nonneg (mul_nonneg cp (hb _).le) (hb _).le
  have ep : 0 ≤ E := mul_nonneg (mul_nonneg cp (hb _).le) (hb _).le
  have dp := mul_nonneg (abs_nonneg (d n)) (hb 0).le
  have H : mass b d n ≤ ∑ i ∈ Icc 1 n, (A + (if i=1 then E else 0) +
      (if i=n-1 then E else 0) + (if i=n then |d n| *b 0 else 0)) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    by_cases h : i=n
    · subst i
      simp only [Nat.sub_self,if_true,if_pos rfl,if_neg (show n ≠ 1 by omega),if_neg (show n ≠ n-1 by omega)]
      linarith
    have hB := mul_le_mul_of_nonneg_right (B i) (hb (n-i)).le
    rw [if_neg h]
    by_cases h' : i=1
    · rw [if_pos h',if_neg (show i ≠ n-1 by omega)]
      subst i
      exact hB.trans (by change E ≤ _; linarith)
    rw [if_neg h']
    by_cases h'' : i=n-1
    · rw [if_pos h'']
      rw [h'',show n-(n-1)=1 by omega] at hB
      rw [h'',show n-(n-1)=1 by omega]
      exact hB.trans (by unfold E; linarith)
    rw [if_neg h'']
    have hm := mul_le_mul_of_nonneg_left (middle hb hl (i:=i) (n:=n) (by omega) (by omega)) cp
    unfold A
    linarith
  have hI : 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hJ : n-1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hK : n ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',
    if_pos hI,if_pos hJ,if_pos hK,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at H
  apply (div_le_div_of_nonneg_right H (hb n).le).trans
  rw [abs_div,abs_of_pos (hb n)]
  unfold A E
  exact le_of_eq (by ring)
end
end CatalanConv
