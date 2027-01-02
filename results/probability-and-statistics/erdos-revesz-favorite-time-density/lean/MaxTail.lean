import PathCover
import Edges
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Real
namespace ER
lemma reachable {f : Path} (hz : f 0 = 0)
    (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1) (i : ℕ) :
    -(i:ℤ) ≤ f i ∧ f i ≤ (i:ℤ) := by
  induction i with
  | zero => simp [hz]
  | succ i ih => have H := hs i; omega

theorem max_tail (μ : Measure Path) [IsProbabilityMeasure μ]
    (τ : Path → ℤ → ℕ → ℕ) (q : ℕ → ℝ) (c : ℝ)
    (hw : ∀ᵐ f ∂μ, f 0 = 0 ∧ (∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1) ∧
      ∀ x i, f (τ f x i) = x ∧ occ f (τ f x i+1) x = i+1)
    (hm : ∀ x k N, μ.real {f | ∀ i < k, τ f x (i+1)-τ f x i ≤ N} = (1-q N)^k)
    (hq : ∀ N : ℕ, c/√((N:ℝ)+1) ≤ q N ∧ q N ≤ 1)
    (N H : ℕ) (hp : 0 < H) :
    μ.real {f | H ≤ height f (N+1)} ≤
      (2*(N:ℝ)+1)*exp (-c*((H:ℝ)-1)/√((N:ℝ)+1)) := by
  let S := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let A := fun x : ℤ => {f : Path | ∀ i < H-1, τ f x (i+1)-τ f x i ≤ N}
  have sub : {f | H ≤ height f (N+1)} ≤ᵐ[μ] ⋃ x ∈ S, A x := by
    filter_upwards [hw] with f hf
    intro h
    change H ≤ height f (N+1) at h
    obtain ⟨x,hx⟩ := height_attain f (Nat.succ_pos N)
    have hi : H ≤ occ f (N+1) x := h.trans_eq hx.symm
    obtain ⟨j,hj,rfl⟩ := (occ_pos_iff f (N+1) x).mp (hp.trans_le hi)
    have r := reachable hf.1 hf.2.1 j
    refine mem_iUnion₂.mpr ⟨f j,Finset.mem_Icc.mpr (by omega),?_⟩
    intro i hi'
    let t := τ f (f j) (i+1)
    have he := hf.2.2 (f j) (i+1)
    have ht : t ≤ N := by
      by_contra! hnt
      have hle : occ f (N+1) (f j) ≤ occ f t (f j) := occ_mono f (f j) hnt
      have hr : occ f (t+1) (f j) = i+1+1 := he.2
      rw [occ_succ, if_pos he.1] at hr
      omega
    exact (Nat.sub_le _ _).trans ht
  have card : S.card = 2*N+1 := by unfold S; rw [Int.card_Icc]; omega
  have Q := hq N
  have est : (1-q N)^(H-1) ≤ exp (-c*((H:ℝ)-1)/√((N:ℝ)+1)) := by
    have h1 : 1-q N ≤ exp (-(c/√((N:ℝ)+1))) := by
      linarith [Real.add_one_le_exp (-(c/√((N:ℝ)+1))),Q.1]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr Q.2) h1 (H-1)).trans
    rw [← Real.exp_nat_mul,Nat.cast_sub hp,Nat.cast_one]
    exact le_of_eq (congrArg Real.exp (by ring))
  calc
    _ ≤ μ.real (⋃ x ∈ S, A x) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)
    _ ≤ ∑ x ∈ S, μ.real (A x) := measureReal_biUnion_finset_le S A
    _ = (2*(N:ℝ)+1)*(1-q N)^(H-1) := by
      simp only [A,hm,Finset.sum_const,card,nsmul_eq_mul]; push_cast <;> rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left est (by positivity)
end ER
