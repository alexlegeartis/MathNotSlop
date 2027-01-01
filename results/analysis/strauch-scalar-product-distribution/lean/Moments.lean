import Words
import Divide
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def WGood (m : ℕ) (w : List ℕ) : Prop := w.length ≤ m ∧ ∀ a ∈ w, a < m

/-- Finite polynomial-linear combinations of words on the chosen open cell.
    This inductive grammar is precisely the closure of monomials times words
    under finite sums, scalar multiples and equality on that cell. -/
inductive PolyRep (m j : ℕ) (b : ℝ) : (ℝ→ℝ) → Prop
  | const (c : ℝ) : PolyRep m j b (fun _ => c)
  | basis (k : ℕ) (w : List ℕ) (hw : WGood m w) :
      PolyRep m j b (fun x => x^k * wordEval b w x)
  | add {f g : ℝ→ℝ} : PolyRep m j b f → PolyRep m j b g → PolyRep m j b (fun x => f x+g x)
  | scale (c : ℝ) {f : ℝ→ℝ} : PolyRep m j b f → PolyRep m j b (fun x => c*f x)
  | congr {f g : ℝ→ℝ} : PolyRep m j b f → EqOn f g (cell j) → PolyRep m j b g

theorem PolyRep.neg {m j : ℕ} {b : ℝ} {f : ℝ→ℝ} (h : PolyRep m j b f) :
    PolyRep m j b (fun x => -f x) := (PolyRep.scale (-1) h).congr (by intro x hx; ring)

theorem PolyRep.sum {m j : ℕ} {b : ℝ} {ι : Type*} (S : Finset ι) (f : ι→ℝ→ℝ)
    (h : ∀ i∈S, PolyRep m j b (f i)) : PolyRep m j b (fun x => ∑ i∈S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (PolyRep.const 0).congr (by intro x hx; simp)
  | insert i S hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih (fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
    exact (h1.add h2).congr (by intro x hx; simp [Finset.sum_insert hi])

theorem PolyRep.mul_pow {m j : ℕ} {b : ℝ} {f : ℝ→ℝ} (h : PolyRep m j b f) (k : ℕ) :
    PolyRep m j b (fun x => x^k*f x) := by
  induction h with
  | const c =>
    exact (PolyRep.scale c (PolyRep.basis k [] (by simp [WGood]))).congr
      (by intro x hx; simp [wordEval]; ring)
  | basis l w hw =>
    exact (PolyRep.basis (k+l) w hw).congr (by intro x hx; simp [pow_add]; ring)
  | add h1 h2 ih1 ih2 => exact (ih1.add ih2).congr (by intro x hx; ring)
  | scale c hf ih => exact (PolyRep.scale c ih).congr (by intro x hx; ring)
  | congr hf heq ih => exact ih.congr (by intro x hx; exact congrArg (fun y => x^k*y) (heq hx))

theorem moment_integrable (b x : ℝ) (j k : ℕ) (w : List ℕ) (hb : b ∈ cell j) (hx : x ∈ cell j) :
    IntervalIntegrable (fun t => t^k * wordEval b w t) volume b x :=
  (((continuous_id.pow k).continuousOn.mul (word_cont b j hb w)).mono
    (uIcc_sub_cell j hb hx)).intervalIntegrable

theorem word_by_parts (b x : ℝ) (j a k : ℕ) (w : List ℕ)
    (hb : b ∈ cell j) (hx : x ∈ cell j) :
    (∫ t in b..x, t^k * wordEval b (a::w) t) =
       1/(k+1:ℝ)*(x^(k+1)*wordEval b (a::w) x -
         ((∑ i∈Finset.range (k+1), (a:ℝ)^(k-i) * ∫ t in b..x, t^i*wordEval b w t)
           + (a:ℝ)^(k+1)*wordEval b (a::w) x)) := by
  let u := fun t : ℝ => t^(k+1)/(k+1:ℝ)
  let v := wordEval b (a::w)
  let vd := fun t => wordEval b w t/(t-(a:ℝ))
  have hu (t : ℝ) : HasDerivAt u (t^k) t := by
    have hh := ((hasDerivAt_id' t).pow (k+1)).div_const (k+1:ℝ)
    convert hh using 1 <;> try rfl
    all_goals simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    all_goals field_simp
  have hv (t : ℝ) (ht : t ∈ cell j) : HasDerivAt v (vd t) t := word_deriv b t j a hb ht w
  have hiV : IntervalIntegrable vd volume b x :=
    (((word_cont b j hb w).div (continuous_id.sub continuous_const).continuousOn
      (no_integer_in_cell j a)).mono (uIcc_sub_cell j hb hx)).intervalIntegrable
  have hiU : IntervalIntegrable (fun t => t^k) volume b x := (continuous_id.pow k).intervalIntegrable _ _
  have hh := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ => hu t) (fun t ht => hv t (uIcc_sub_cell j hb hx ht)) hiU hiV
  have hA := moment_integrable b x j k (a::w) hb hx
  have hB : IntervalIntegrable (fun t => u t * vd t) volume b x :=
    hiV.continuousOn_mul ((by fun_prop : Continuous u).continuousOn)
  rw [intervalIntegral.integral_add hA hB] at hh
  have hvb : v b = 0 := by simp [v,wordEval]
  simp only [hvb,mul_zero,sub_zero] at hh
  have heq : (∫ t in b..x, u t * vd t) =
      1/(k+1:ℝ) * ((∑ i∈Finset.range (k+1), (a:ℝ)^(k-i) * ∫ t in b..x, t^i*wordEval b w t)
        + (a:ℝ)^(k+1)*wordEval b (a::w) x) := by
    have hlocal : (∫ t in b..x, u t*vd t) = ∫ t in b..x, (1/(k+1:ℝ)) *
        ((∑ i∈Finset.range (k+1), (a:ℝ)^(k-i)*(t^i*wordEval b w t)) + (a:ℝ)^(k+1)*vd t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := uIcc_sub_cell j hb hx ht
      have hne : t ≠ (a:ℝ) := sub_ne_zero.mp (no_integer_in_cell j a t ht')
      change t^(k+1)/(k+1:ℝ) * (wordEval b w t/(t-(a:ℝ))) =
        (1/(k+1:ℝ))*((∑ i∈Finset.range (k+1), (a:ℝ)^(k-i)*(t^i*wordEval b w t)) +
          (a:ℝ)^(k+1)*(wordEval b w t/(t-(a:ℝ))))
      have hdiv := mono_div t a k hne
      have hsum : (∑ i∈Finset.range (k+1), (a:ℝ)^(k-i)*(t^i*wordEval b w t)) =
        (∑ i∈Finset.range (k+1), (a:ℝ)^(k-i)*t^i)*wordEval b w t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      calc
        _ = (1/(k+1:ℝ))*(t^(k+1)/(t-(a:ℝ))*wordEval b w t) := by ring
        _ = _ := by rw [hdiv]; ring
    rw [hlocal,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
        rfl
      · intro i hi
        exact (moment_integrable b x j i w hb hx).const_mul _
    · have hsum : (fun t => ∑ i∈Finset.range (k+1), (a:ℝ)^(k-i)*(t^i*wordEval b w t)) =
          ∑ i∈Finset.range (k+1), (fun t => (a:ℝ)^(k-i)*(t^i*wordEval b w t)) := by
        funext t
        simp [Finset.sum_apply]
      rw [hsum]
      exact IntervalIntegrable.sum (Finset.range (k+1))
        (fun i _ => (moment_integrable b x j i w hb hx).const_mul _)
    · exact hiV.const_mul _
  rw [heq] at hh
  calc
    _ = u x * v x - (∫ t in b..x, u t*vd t) := by
      rw [heq]; linarith [hh]
    _ = _ := by
      rw [heq]; unfold u v; ring

theorem moment_rep (m j : ℕ) (b : ℝ) (hb : b ∈ cell j) (w : List ℕ) (hw : WGood m w) (k : ℕ) :
    PolyRep m j b (fun x => ∫ t in b..x, t^k*wordEval b w t) := by
  induction w generalizing k with
  | nil =>
    have hbasis : PolyRep m j b (fun x => x^(k+1)*wordEval b [] x) :=
      PolyRep.basis _ [] hw
    have h := (PolyRep.scale (1/(k+1:ℝ)) hbasis).add (PolyRep.const (-(b^(k+1)/(k+1:ℝ))))
    apply h.congr
    intro x hx
    simp [wordEval,integral_pow]
    ring
  | cons a w ih =>
    have hw' : WGood m w := ⟨(Nat.le_succ _).trans hw.1,fun a' ha' => hw.2 a' (List.mem_cons_of_mem _ ha')⟩
    let B := fun x => x^(k+1)*wordEval b (a::w) x
    let S := fun x => ∑ i∈Finset.range (k+1), (a:ℝ)^(k-i) * ∫ t in b..x, t^i*wordEval b w t
    let V := fun x => (a:ℝ)^(k+1)*wordEval b (a::w) x
    have hB : PolyRep m j b B := PolyRep.basis (k+1) (a::w) hw
    have hS : PolyRep m j b S :=
      PolyRep.sum _ _ (fun i _ => PolyRep.scale _ (ih hw' i))
    have hV : PolyRep m j b V :=
      (PolyRep.scale ((a:ℝ)^(k+1)) (PolyRep.basis 0 (a::w) hw)).congr (by intro x hx; simp [V])
    have h := PolyRep.scale (1/(k+1:ℝ)) (hB.add (hS.add hV).neg)
    apply h.congr
    intro x hx
    change 1/(k+1:ℝ)*(B x + -(S x + V x)) =
      ∫ t in b..x, t^k*wordEval b (a::w) t
    rw [word_by_parts b x j a k w hb hx]
    dsimp [B,S,V]
    ring

end
end Strauch
