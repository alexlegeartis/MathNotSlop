import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
namespace Erdos945

theorem mod_eq_of_affine_dvd {a M d i x y : ℕ} (h : M.Coprime d)
    (hx : d ∣ a+x*M+i) (hy : d ∣ a+y*M+i) : x % d = y % d := by
  apply (ZMod.natCast_eq_natCast_iff' x y d).1
  have hx' : (a : ZMod d)+(x : ZMod d)*(M : ZMod d)+(i : ZMod d)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (a+x*M+i) d).2 hx
  have hy' : (a : ZMod d)+(y : ZMod d)*(M : ZMod d)+(i : ZMod d)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (a+y*M+i) d).2 hy
  have he : (x : ZMod d) * (M : ZMod d) = (y : ZMod d) * (M : ZMod d) :=
    add_left_cancel (add_right_cancel (hx'.trans hy'.symm))
  let u := ZMod.unitOfCoprime M h
  have hU : (u : ZMod d) = M := ZMod.coe_unitOfCoprime M h
  rw [← hU] at he
  have := congrArg (fun z : ZMod d => z * (↑(u⁻¹) : ZMod d)) he
  simpa only [mul_assoc, Units.mul_inv, mul_one] using this

def fiber (a M d i T : ℕ) : Finset ℕ :=
  (range T).filter (fun t => d ∣ a+t*M+i)

theorem card_fiber_le (a M d i T : ℕ) (h : M.Coprime d) :
    (fiber a M d i T).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  refine card_le_card_of_injOn (fun t => t/d) ?_ ?_
  · intro x hx
    have H := (mem_filter.1 (show x ∈ fiber a M d i T from hx)).1
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 H).le))
  · intro x hx y hy he
    have h₁ := (mem_filter.1 (show x ∈ fiber a M d i T from hx)).2
    have h₂ := (mem_filter.1 (show y ∈ fiber a M d i T from hy)).2
    have he' : x/d=y/d := he
    simpa only [Nat.div_add_mod] using congrArg₂ (·+·)
      (congrArg (d*·) he') (mod_eq_of_affine_dvd h h₁ h₂)

theorem telescope (W : ℕ) (hW : 0 < W) (B : ℕ) :
    ∑ j ∈ range B, (1:ℝ) / ((W+j+1 : ℕ):ℝ)^2 ≤ 1/(W:ℝ)-1/((W+B:ℕ):ℝ) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one] at *
      have hA : 0 < (W:ℝ)+(B:ℝ) := by positivity
      have hS : 0 < (W:ℝ)+(B:ℝ)+1 := by positivity
      have hh : (1:ℝ)/((W:ℝ)+(B:ℝ)+1)^2 ≤
          1/((W:ℝ)+(B:ℝ)) - 1/((W:ℝ)+(B:ℝ)+1) := by
        field_simp
        nlinarith
      rw [← add_assoc]
      linarith


def excluded (a M k W B T : ℕ) : Finset ℕ :=
  (range k).biUnion fun i => (range B).biUnion fun j =>
    if M.Coprime ((W+j+1)^2) then fiber a M ((W+j+1)^2) (i+1) T else ∅

theorem excluded_le (a M k W B T : ℕ) (hW : 0 < W) :
    ((excluded a M k W B T).card : ℝ) ≤
      (k:ℝ) * ((T:ℝ)/(W:ℝ) + (B:ℝ)) := by
  let f (i j : ℕ) := if M.Coprime ((W+j+1)^2) then fiber a M ((W+j+1)^2) (i+1) T else ∅
  have hc : (excluded a M k W B T).card ≤
      ∑ i ∈ range k, ∑ j ∈ range B, (f i j).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))
  have hr : ((excluded a M k W B T).card : ℝ) ≤
      ∑ i ∈ range k, ∑ j ∈ range B, ((f i j).card : ℝ) := by simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hc
  refine hr.trans ?_
  have one (i j : ℕ) : ((f i j).card : ℝ) ≤
      (T:ℝ)/((W+j+1:ℕ):ℝ)^2 + 1 := by
    dsimp [f]
    split_ifs with h
    · have hq : ((T / (W+j+1)^2 : ℕ):ℝ) ≤ (T:ℝ)/((W+j+1:ℕ):ℝ)^2 := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self T ((W+j+1)^2)
      have hd : ((fiber a M ((W+j+1)^2) (i+1) T).card : ℝ) ≤
          ((T / (W+j+1)^2 : ℕ):ℝ) + 1 := by
        exact_mod_cast card_fiber_le a M ((W+j+1)^2) (i+1) T h
      linarith
    · simp
      positivity
  calc
    _ ≤ ∑ _i ∈ range k, ∑ j ∈ range B, ((T:ℝ)/((W+j+1:ℕ):ℝ)^2 + 1) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => one i j))
    _ = (k:ℝ)*((T:ℝ)*(∑ j ∈ range B, (1:ℝ)/((W+j+1:ℕ):ℝ)^2)+(B:ℝ)) := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_add, Finset.mul_sum, mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_one_div]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := telescope W hW B
      have h' : (0:ℝ) ≤ 1 / ((W+B:ℕ):ℝ) := by positivity
      linarith

theorem square_free_translate (a M k : ℕ) (hk : 0 < k) (hM : 0 < M) (ha : a < M) :
    ∃ t < 100*k^2*M, ∀ i p : ℕ, 1 ≤ i → i ≤ k → 16*k < p →
      M.Coprime (p^2) → ¬ p^2 ∣ a+t*M+i := by
  let T := 100*k^2*M
  let B := 11*k*M
  change ∃ t < T, _
  have htpos : 0 < T := by dsimp [T]; positivity
  have hW : 0 < 16*k := by positivity
  have hcard := excluded_le a M k (16*k) B T hW
  have hrk : (0:ℝ) < k := by exact_mod_cast hk
  have hcalc : (k:ℝ)*((T:ℝ)/((16*k:ℕ):ℝ)+(B:ℝ)) = (69/400:ℝ)*(T:ℝ) := by
    dsimp [T, B]
    push_cast
    field_simp
    ring
  rw [hcalc] at hcard
  have hrt : (0:ℝ) < T := by exact_mod_cast htpos
  have hstrict : (excluded a M k (16*k) B T).card < T := by
    exact_mod_cast (show ((excluded a M k (16*k) B T).card : ℝ) < T by linarith)
  have hnsub : ¬ range T ⊆ excluded a M k (16*k) B T := by
    intro h
    have := card_le_card h
    rw [card_range] at this
    omega
  obtain ⟨t, ht, hgood⟩ := not_subset.1 hnsub
  refine ⟨t, mem_range.1 ht, ?_⟩
  intro i p hi hik hp hcop hdvd
  have hdvd' : p^2 ≤ a+t*M+i := Nat.le_of_dvd (by omega) hdvd
  have ha' : a+t*M < (t+1)*M := by rw [Nat.add_mul, one_mul]; omega
  have hm' := Nat.mul_le_mul_right M (show t+1≤T from mem_range.1 ht)
  have hsize : a+t*M+i ≤ T*M+k := by omega
  have hkM : k ≤ k*M := by
    simpa using Nat.mul_le_mul_left k (show 1≤M by omega)
  have hhq : k*M ≤ (k*M)^2 := by
    rw [pow_two]
    have hpos : 1 ≤ k*M := Nat.succ_le_of_lt (Nat.mul_pos hk hM)
    simpa using Nat.mul_le_mul_left (k*M) hpos
  have hB : T*M+k ≤ B^2 := by
    dsimp [T, B]
    nlinarith [hkM.trans hhq]
  have hpB : p ≤ B := by
    by_contra! h
    have hn : B^2 < p^2 := Nat.pow_lt_pow_left h (by decide)
    omega
  have hj : p - (16*k+1) < B := by omega
  apply hgood
  refine mem_biUnion.2 ⟨i-1, mem_range.2 (by omega), ?_⟩
  refine mem_biUnion.2 ⟨p-(16*k+1), mem_range.2 hj, ?_⟩
  have ep : 16*k + (p-(16*k+1)) + 1 = p := by omega
  have ei : i-1+1=i := by omega
  rw [ep, ei, if_pos hcop]
  exact mem_filter.2 ⟨ht, hdvd⟩

#print axioms square_free_translate
end Erdos945
