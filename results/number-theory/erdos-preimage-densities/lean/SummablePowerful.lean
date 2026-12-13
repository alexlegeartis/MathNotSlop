import Truncation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace ErdosMultiplicity

theorem summable_shifted_square :
    Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  apply summable_of_sum_range_le (c := 2)
  · intro n
    positivity
  intro n
  have H (j : ℕ) : (∑ i ∈ Finset.range j, 1/((i:ℝ)+1)^2) ≤ 2-2/((j:ℝ)+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have hp : (0:ℝ) < (j:ℝ)+1 := by positivity
      have hq : (0:ℝ) < (j:ℝ)+2 := by positivity
      have hw : (0:ℝ) ≤ (j:ℝ)*((j:ℝ)+1) := by positivity
      have hsc : 1/((j:ℝ)+1)^2 ≤ 2/((j:ℝ)+1) - 2/((j:ℝ)+2) := by
        apply le_of_mul_le_mul_right ?_ (show 0<((j:ℝ)+1)^2*((j:ℝ)+2) by positivity)
        field_simp
        nlinarith
      have e : (j:ℝ)+1+1=(j:ℝ)+2 := by ring
      rw [e]
      linarith
  have hp : (0:ℝ) ≤ 2/((n:ℝ)+1) := by positivity
  linarith [H n]

theorem summable_shifted_cube :
    Summable (fun n : ℕ => 1/((n:ℝ)+1)^3) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_shifted_square
  have h : (0:ℝ) < ((n:ℝ)+1)^2 := by positivity
  have h₁ : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3 := by
    have h₀ : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [show (0:ℝ)≤n by positivity]
    calc
      ((n:ℝ)+1)^2 = ((n:ℝ)+1)^2*1 := by ring
      _ ≤ ((n:ℝ)+1)^2*((n:ℝ)+1) := mul_le_mul_of_nonneg_left h₀ h.le
      _ = ((n:ℝ)+1)^3 := by ring
  exact one_div_le_one_div_of_le h h₁

noncomputable def reciprocalPowerful (d : ℕ) : ℝ := by
  classical
  exact if Powerful d then 1/(d:ℝ) else 0

theorem reciprocalPowerful_summable : Summable reciprocalPowerful := by
  classical
  let f : ℕ → ℝ := fun n => 1/((n:ℝ)+1)^2
  let g : ℕ → ℝ := fun n => 1/((n:ℝ)+1)^3
  have hf : Summable f := summable_shifted_square
  have hg : Summable g := summable_shifted_cube
  have hfg : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := by
    apply (summable_prod_of_nonneg (fun _ => by dsimp [f,g]; positivity)).2
    refine ⟨fun x => hg.mul_left (f x), ?_⟩
    simp_rw [hg.tsum_mul_left]
    exact hf.mul_right _
  have chooseRep (p : {d : ℕ // Powerful d}) :
      ∃ (q : ℕ × ℕ), ((q.1+1)^2*(q.2+1)^3 : ℕ) = p.1 := by
    obtain ⟨a,b,ha,hb,h⟩ := p.2
    refine ⟨(a-1,b-1),?_⟩
    simp only
    rw [show a-1+1=a by omega, show b-1+1=b by omega]
    exact h.symm
  let e : {d : ℕ // Powerful d} → ℕ × ℕ := fun p => Classical.choose (chooseRep p)
  have he (p : {d : ℕ // Powerful d}) :
      ((e p).1+1)^2*((e p).2+1)^3 = p.1 := Classical.choose_spec (chooseRep p)
  have inj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    rw [←he x,←he y,h]
  have hsub : Summable (fun p : {d : ℕ // Powerful d} => 1/(p.1:ℝ)) := by
    apply (hfg.comp_injective inj).congr
    intro p
    have H := congrArg (fun n : ℕ => (n:ℝ)) (he p)
    push_cast at H
    change f (e p).1 * g (e p).2 = _
    rw [←H]
    dsimp [f,g]
    rw [one_div_mul_one_div]
  refine (summable_subtype_iff_indicator (f := fun d : ℕ => 1/(d:ℝ)) (s := {d : ℕ | Powerful d})).mp hsub |>.congr ?_
  intro n
  by_cases hn : Powerful n <;> simp [reciprocalPowerful,Set.indicator,hn]

#print axioms reciprocalPowerful_summable
end ErdosMultiplicity
