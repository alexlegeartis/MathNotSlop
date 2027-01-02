import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace AreaScale
lemma choose_prime {e:ℝ} (he:e<1/2) :
    ∃ p:ℕ, p.Prime ∧ 7≤p ∧ p%4=3 ∧ e<((p:ℝ)-3)/(2*p) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 7 (3/(1-2*e)))
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m
    (by decide : 4≠0) (by decide : Nat.Coprime 3 4)
  have hmp : (m:ℝ)<p := by exact_mod_cast hp
  have h7 : (7:ℝ)<p := ((le_max_left _ _).trans_lt hm).trans hmp
  have h7' : 7≤p := by exact_mod_cast h7.le
  have hp0 : (0:ℝ)<p := by linarith
  have hh : (3/(1-2*e):ℝ)<p := ((le_max_right _ _).trans_lt hm).trans hmp
  have H := (div_lt_iff₀ (by linarith : 0<1-2*e)).mp hh
  refine ⟨p,hpr,h7',?_ ,(lt_div_iff₀ (by positivity : 0<2*(p:ℝ))).mpr (by linarith)⟩
  exact hmod
end AreaScale
