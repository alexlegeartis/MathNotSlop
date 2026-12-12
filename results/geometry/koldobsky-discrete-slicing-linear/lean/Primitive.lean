import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace KoldobskyPrim
abbrev ZP (n : ℕ) := Fin n → ℤ
abbrev RP (n : ℕ) := Fin n → ℝ
def zp {n : ℕ} (a b : ZP n) : ℤ := ∑ i, a i * b i
def lift {n : ℕ} (a : ZP n) : RP n := fun i => a i

theorem primitive_of_shortest {n : ℕ} (v : ZP n) (hv : v ≠ 0)
    (support : RP n → ℝ)
    (hpos : 0 < support (lift v))
    (hhom : ∀ (r : ℝ) (x : RP n), 0 ≤ r → support (fun i => r * x i) = r * support x)
    (hmin : ∀ u : ZP n, u ≠ 0 → support (lift v) ≤ support (lift u)) :
    ∃ z : ZP n, zp v z = 1 := by
  classical
  let e (i : Fin n) : ZP n := fun j => if i = j then 1 else 0
  have he (i) : zp v (e i) = v i := by simp [zp,e]
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hi
  let P (k : ℕ) : Prop := 0 < k ∧ ∃ x : ZP n, zp v x = (k : ℤ)
  have heP : ∃ k, P k := by
    refine ⟨(v i).natAbs, Int.natAbs_pos.mpr hi, ?_⟩
    by_cases h : 0 ≤ v i
    · exact ⟨e i, by rw [he, Int.natAbs_of_nonneg h]⟩
    · refine ⟨fun j => -(e i j), ?_⟩
      have hh : zp v (fun j => -(e i j)) = -(zp v (e i)) := by
        simp [zp, Finset.sum_neg_distrib]
      rw [hh, he]
      omega
  let d := Nat.find heP
  obtain ⟨hd, z, hz⟩ := Nat.find_spec heP
  change 0 < d at hd
  change zp v z = ↑d at hz
  have aux (i : Fin n) : v i % (d : ℤ) = 0 := by
    let r : ℤ := v i % (d : ℤ)
    have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hdZ)
    have hrd : r < d := Int.emod_lt_of_pos _ hdZ
    by_contra hn
    have hrpos : 0 < r := by omega
    let q := v i / (d : ℤ)
    have hz' : zp v (fun j => e i j - q*z j) = r := by
      have hh : zp v (fun j => e i j - q*z j) = zp v (e i) - q * zp v z := by
        unfold zp
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hh, he, hz]
      dsimp [r,q]
      have hh := Int.emod_add_mul_ediv (v i) (d : ℤ)
      linarith
    have hPr : P r.toNat := ⟨by omega, ⟨_, by rwa [Int.toNat_of_nonneg hr0]⟩⟩
    have hminr := Nat.find_min' heP hPr
    omega
  let u : ZP n := fun i => v i / (d : ℤ)
  have hu (i : Fin n) : (d : ℤ)*u i = v i := by
    dsimp [u]
    have h := aux i
    simpa [h] using Int.emod_add_mul_ediv (v i) (d : ℤ)
  have hu0 : u ≠ 0 := by
    intro h
    apply hv
    funext j
    rw [← hu j, h]
    simp
  have hlin : lift v = (fun i => (d : ℝ) * lift u i) := by
    funext j
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hu j)
    push_cast at hh
    exact hh.symm
  have hsupport : support (lift v) = (d : ℝ) * support (lift u) := by
    conv_lhs => rw [hlin]
    exact hhom _ _ (by positivity)
  have hdu : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : (d : ℝ) ≤ 1 := by
    by_contra! hc
    have hm := hmin u hu0
    have hpo : 0 < support (lift u) := hpos.trans_le hm
    nlinarith [mul_pos (sub_pos.mpr hc) hpo]
  have heq : d = 1 := by exact_mod_cast le_antisymm hle hdu
  exact ⟨z, by simpa [heq] using hz⟩

theorem exists_shortest_primitive {n : ℕ} (u₀ : ZP n) (hu₀ : u₀ ≠ 0)
    (support : RP n → ℝ) (r : ℝ) (hr : 0 < r)
    (haxis : ∀ (u : ZP n) (i : Fin n), r * |(u i : ℝ)| ≤ support (lift u))
    (hhom : ∀ (k : ℝ) (x : RP n), 0 ≤ k →
      support (fun i => k*x i) = k * support x) :
    ∃ v : ZP n, v ≠ 0 ∧ (∀ u : ZP n, u ≠ 0 → support (lift v) ≤ support (lift u)) ∧
      ∃ z, zp v z = 1 := by
  classical
  let S : Set (ZP n) := {u | u ≠ 0 ∧ support (lift u) ≤ support (lift u₀)}
  let B : ℤ := ⌈support (lift u₀) / r⌉
  let proj : (Fin n → ↥(Finset.Icc (-B) B)) → ZP n := fun u i => u i
  have hf : S.Finite := (Set.finite_range proj).subset (by
    intro u hu
    change u ≠ 0 ∧ support (lift u) ≤ support (lift u₀) at hu
    have hc (i) : |(u i : ℝ)| ≤ (B : ℝ) :=
      (le_div_iff₀ hr).mpr (by simpa [mul_comm] using (haxis u i).trans hu.2)
        |>.trans (Int.le_ceil _)
    have hmem (i) : u i ∈ Finset.Icc (-B) B := by
      obtain ⟨hl, hh⟩ := abs_le.mp (hc i)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
    exact ⟨fun i => ⟨u i,hmem i⟩, rfl⟩)
  obtain ⟨v,hv,hm⟩ := S.exists_min_image (fun u => support (lift u)) hf ⟨u₀,hu₀,le_rfl⟩
  have hm' : ∀ u : ZP n, u ≠ 0 → support (lift v) ≤ support (lift u) := by
    intro u hu
    by_cases h : support (lift u) ≤ support (lift u₀)
    · exact hm u ⟨hu,h⟩
    · exact hv.2.trans (le_of_not_ge h)
  have hp : 0 < support (lift v) := by
    have h : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv.1 (funext h)
    obtain ⟨i,hi⟩ := h
    exact (mul_pos hr (abs_pos.mpr (by exact_mod_cast hi))).trans_le (haxis v i)
  exact ⟨v,hv.1,hm',primitive_of_shortest v hv.1 support hp hhom hm'⟩

def supportDot {n : ℕ} (u x : RP n) : ℝ := ∑ i, u i * x i

theorem shortest_body_normal {n : ℕ} (K : Set (RP n)) (u₀ : ZP n) (hu₀ : u₀ ≠ 0)
    (r : ℝ) (hr : 0 < r) (hball : Metric.ball 0 r ⊆ K) (p : RP n → ℝ)
    (hp : ∀ u, IsLUB (supportDot u '' K) (p u)) :
    ∃ v : ZP n, v ≠ 0 ∧ (∀ u : ZP n, u ≠ 0 → p (lift v) ≤ p (lift u)) ∧
      ∃ z, zp v z = 1 := by
  classical
  have h0 : (0 : RP n) ∈ K := hball (Metric.mem_ball_self hr)
  have hnonneg (x : RP n) : 0 ≤ p x := by
    have hh := (hp x).1 (Set.mem_image_of_mem (supportDot x) h0)
    simpa [supportDot] using hh
  have haxis (u : ZP n) (i : Fin n) : (r/2) * |(u i : ℝ)| ≤ p (lift u) := by
    let a : ℝ := if (u i : ℝ) < 0 then -(r/2) else r/2
    have ha : |a| = r/2 := by dsimp [a]; split <;> simp [abs_of_pos (half_pos hr)]
    have hx : Pi.single i a ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs, ha]
      linarith)
    have hh := (hp (lift u)).1 (Set.mem_image_of_mem (supportDot (lift u)) hx)
    have he : supportDot (lift u) (Pi.single i a) = (u i : ℝ) * a := by
      classical
      simp [supportDot, lift, Pi.single_apply, mul_ite]
    rw [he] at hh
    by_cases h : (u i : ℝ) < 0
    · simpa [a,h,abs_of_neg h, mul_comm, mul_neg,neg_mul] using hh
    · simpa [a,h,abs_of_nonneg (le_of_not_gt h),mul_comm] using hh
  have hh (t : ℝ) (x : RP n) (ht : 0 ≤ t) : p (fun i => t * x i) = t * p x := by
    have hmul (y) : supportDot (fun i => t*x i) y = t * supportDot x y := by
      unfold supportDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    apply le_antisymm
    · apply (hp _).2
      rintro _ ⟨y,hy,rfl⟩
      rw [hmul]
      exact mul_le_mul_of_nonneg_left ((hp x).1 (Set.mem_image_of_mem _ hy)) ht
    · rcases ht.eq_or_lt with rfl | ht'
      · rw [zero_mul]; apply hnonneg
      · rw [← le_div_iff₀' ht']
        apply (hp _).2
        rintro _ ⟨y,hy,rfl⟩
        rw [le_div_iff₀' ht', ← hmul]
        exact (hp _).1 (Set.mem_image_of_mem _ hy)
  exact exists_shortest_primitive u₀ hu₀ p (r/2) (half_pos hr) haxis hh

#print axioms shortest_body_normal
end KoldobskyPrim
