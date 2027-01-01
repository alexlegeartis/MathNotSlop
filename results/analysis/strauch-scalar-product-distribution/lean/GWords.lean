import Moments
import HWords
import Smooth

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

theorem weighted_integrable_H (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => t^k * H (n+1) t) volume a b :=
  ((H_integrable n).intervalIntegrable).continuousOn_mul (continuous_id.pow k).continuousOn

theorem terms_moment_rep (m j : ℕ) (b : ℝ) (hb : b ∈ cell j)
    (L : Terms) (hL : Good m L) (k : ℕ) :
    PolyRep m j b (fun x => ∫ t in b..x, t^k*evalTerms b L t) := by
  induction L with
  | nil => exact (PolyRep.const 0).congr (by intro x hx; simp [evalTerms])
  | cons c L ih =>
    have hc : WGood m c.2 := hL c List.mem_cons_self
    have hL' : Good m L := fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')
    have h1 := PolyRep.scale c.1 (moment_rep m j b hb c.2 hc k)
    have h2 := ih hL'
    apply (h1.add h2).congr
    intro x hx
    have hh : (fun t => t^k*evalTerms b (c::L) t) =
       fun t => c.1*(t^k*wordEval b c.2 t) + t^k*evalTerms b L t := by
      funext t; simp only [evalTerms,List.map_cons,List.sum_cons]; ring
    change c.1*(∫ t in b..x, t^k*wordEval b c.2 t) +
      (∫ t in b..x, t^k*evalTerms b L t) = ∫ t in b..x, t^k*evalTerms b (c::L) t
    have hi1 : IntervalIntegrable (fun t => c.1*(t^k*wordEval b c.2 t)) volume b x :=
      (moment_integrable b x j k c.2 hb hx).const_mul _
    have hi2 : IntervalIntegrable (fun t => t^k*evalTerms b L t) volume b x :=
      ((((continuous_id.pow k).continuousOn.mul (eval_cont b j hb L)).mono
        (uIcc_sub_cell j hb hx)).intervalIntegrable)
    rw [hh,intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_const_mul]

theorem H_moment_rep (n j k : ℕ) :
    PolyRep (n+1) j (mid j) (fun x => ∫ t in (0:ℝ)..x, t^k*H (n+1) t) := by
  obtain ⟨L,hL,hE⟩ := H_rep (n+1) j
  have h := terms_moment_rep (n+1) j (mid j) (mid_mem j) L hL k
  let c := ∫ t in (0:ℝ)..mid j, t^k*H (n+1) t
  apply ((PolyRep.const c).add h).congr
  intro x hx
  have hh : (∫ t in mid j..x, t^k*evalTerms (mid j) L t) =
      ∫ t in mid j..x, t^k*H (n+1) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have he := hE (uIcc_sub_cell j (mid_mem j) hx ht)
    exact congrArg (fun a : ℝ => t^k*a) he.symm
  change c+(∫ t in mid j..x, t^k*evalTerms (mid j) L t) =
    ∫ t in (0:ℝ)..x, t^k*H (n+1) t
  rw [hh]
  exact intervalIntegral.integral_add_adjacent_intervals
    (weighted_integrable_H n k 0 (mid j)) (weighted_integrable_H n k (mid j) x)

theorem binomial_smooth (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    smooth n x = (1/(n.factorial:ℝ)) *
      ∑ i∈Finset.range (n+1), (-1:ℝ)^i * (n.choose i : ℝ) *
        (x^(n-i) * ∫ t in (0:ℝ)..x, t^i*H (n+1) t) := by
  rw [smooth_formula n x hx]
  congr 1
  have heq : (fun t => (x-t)^n * H (n+1) t) =
      fun t => ∑ i∈Finset.range (n+1), ((-1:ℝ)^i * (n.choose i : ℝ)*x^(n-i)) *
        (t^i*H (n+1) t) := by
    funext t
    rw [show x-t = -t+x by ring,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← neg_one_mul t,mul_pow]
    ring
  rw [heq,intervalIntegral.integral_finsetSum (fun i _ =>
    (weighted_integrable_H n i 0 x).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem g_poly_rep (Q : DirichletIntegral) (U : LaplaceUniqueness) (n j : ℕ) :
    PolyRep (n+1) j (mid j) (g (n+1)) := by
  let fs := fun (i : ℕ) (x : ℝ) => (-1:ℝ)^i * (n.choose i : ℝ) *
    (x^(n-i) * ∫ t in (0:ℝ)..x, t^i*H (n+1) t)
  have h : PolyRep (n+1) j (mid j) (fun x => ∑ i∈Finset.range (n+1), fs i x) :=
    PolyRep.sum _ _ (fun i _ => PolyRep.scale _ ((H_moment_rep n j i).mul_pow (n-i)))
  apply (PolyRep.scale (1/(n.factorial:ℝ)) h).congr
  intro x hx
  rw [g_smooth Q U n,binomial_smooth n x (cell_pos j hx).le]

end
end Strauch
