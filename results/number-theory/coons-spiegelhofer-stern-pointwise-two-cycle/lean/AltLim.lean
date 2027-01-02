import Norm
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology
namespace CSS
theorem alt_limit (d : ℕ → Bool) {t : ℕ} (ha : ∀ n≥t, d (n+1) ≠ d n) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ (a=phi*b ∨ b=phi*a) ∧
      Tendsto (fun h : ℕ => (run d (t+2*h)).1) atTop (𝓝 a) ∧
      Tendsto (fun h : ℕ => (run d (t+2*h+1)).1) atTop (𝓝 b) := by
  let x := fun n => if d n then (run d n).2 else (run d n).1
  let y := fun n => if d n then (run d n).1 else (run d n).2
  have hp := phi_pos
  have ho := phi_one
  have invP : phi⁻¹ = phi-1 := by
    rw [←one_div]
    symm
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [phi_sq]
  have recu (n : ℕ) (hn : t ≤ n) :
      x (n+1) = (x n+y n)/phi ∧ y (n+1) = x n/phi := by
    have a := ha n hn
    unfold x y
    rw [run]
    cases e : d n <;> cases f : d (n+1) <;> simp [e,f,nstep,step,add_comm] at a ⊢
  let u := phi*x t + y t
  have inv (n : ℕ) (hn : t ≤ n) : phi*x n + y n = u := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [(recu n hn).1,(recu n hn).2,← ih]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne',div_eq_mul_inv,invP]
      ring
  let a := u/(2*phi-1)
  have hd : 0 < 2*phi-1 := by linarith
  have ap : 0<a := by
    have p := run_pos d t
    have h1 : 0 < x t := by unfold x; split; exacts [p.2,p.1]
    have h2 : 0 < y t := by unfold y; split; exacts [p.1,p.2]
    exact div_pos (add_pos (mul_pos hp h1) h2) hd
  let q := (1-phi)/phi
  have hq : |q| < 1 := by
    dsimp only [q]
    rw [abs_div,abs_of_pos hp,abs_of_neg (by linarith : 1-phi<0),div_lt_iff₀ hp]
    linarith
  have ae : a*(2*phi-1) = u := div_mul_cancel₀ _ hd.ne'
  have it (k : ℕ) : x (t+k) = a + q^k*(x t-a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,(recu (t+k) (by omega)).1,pow_succ]
      have ey : y (t+k) = u - phi * x (t+k) := by linarith [inv (t+k) (by omega)]
      rw [ey,ih,← ae]
      change (_ : ℝ) = a + q^k * ((1-phi)/phi) * (x t-a)
      field_simp [hp.ne']
      <;> ring
  have xl : Tendsto (fun k : ℕ => x (t+k)) atTop (𝓝 a) := by
    simp_rw [it]
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const (x t-a))
  have eq : u - phi*a = a/phi := by
    rw [← ae]
    rw [div_eq_mul_inv,invP]
    ring
  have yl : Tendsto (fun k : ℕ => y (t+k)) atTop (𝓝 (a/phi)) := by
    rw [← eq]
    refine ((tendsto_const_nhds (x := u)).sub (xl.const_mul phi)).congr'
      (Eventually.of_forall fun k => ?_)
    dsimp
    linarith [inv (t+k) (by omega)]
  have e (h : ℕ) : d (t+2*h) = d t ∧ d (t+2*h+1) ≠ d t := by
    have even : d (t+2*h) = d t := by
      induction h with
      | zero => simp
      | succ h ih =>
        rw [show t+2*(h+1)=t+2*h+1+1 by omega,← ih]
        have h1 := ha (t+2*h) (by omega)
        have h2 := ha (t+2*h+1) (by omega)
        grind
    exact ⟨even,by rw [← even]; exact ha _ (by omega)⟩
  have H (j : ℕ) : Tendsto (fun h : ℕ => 2*h+j) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n,fun k hk => by omega⟩
  have ra : a = phi * (a/phi) := by field_simp [hp.ne']
  cases b : d t
  · refine ⟨a,a/phi,ap,div_pos ap hp,Or.inl ra,?_,?_⟩
    · exact (xl.comp (H 0)).congr' (Eventually.of_forall fun h => by simp [x,(e h).1,b])
    · exact (yl.comp (H 1)).congr' (Eventually.of_forall fun h => by
        have hh := (e h).2; rw [b] at hh
        simp [y,← Nat.add_assoc,show d (t+2*h+1)=true by simpa using hh])
  · refine ⟨a/phi,a,div_pos ap hp,ap,Or.inr ra,?_,?_⟩
    · exact (yl.comp (H 0)).congr' (Eventually.of_forall fun h => by simp [y,(e h).1,b])
    · exact (xl.comp (H 1)).congr' (Eventually.of_forall fun h => by
        have hh := (e h).2; rw [b] at hh
        simp [x,← Nat.add_assoc,hh])
end CSS
