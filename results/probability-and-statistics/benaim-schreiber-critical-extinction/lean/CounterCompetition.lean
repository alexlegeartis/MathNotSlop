import CounterModel
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
theorem recip_deriv (u : ℝ) (hu : 0≤u) :
    HasDerivAt (fun t=>1/(1+t)) (-1/(1+u)^2) u := by
  have hn : 1+u≠0 := by positivity
  convert (hasDerivAt_const u (1:ℝ)).fun_div ((hasDerivAt_id u).const_add 1) hn using 1 <;> try rfl
  simp
theorem recip_half_deriv (u : ℝ) (hu : 0≤u) :
    HasDerivAt (fun t=>1/(2*(1+t))) (-2/(2*(1+u))^2) u := by
  have hn : 2*(1+u)≠0 := by positivity
  convert (hasDerivAt_const u (1:ℝ)).fun_div (((hasDerivAt_id u).const_add 1).const_mul 2) hn using 1 <;> try rfl
  simp
theorem frac_deriv (u : ℝ) (hu : 0≤u) :
    HasDerivAt (fun t=>t/(1+t)) (1/(1+u)^2) u := by
  have hn : 1+u≠0 := by positivity
  convert (hasDerivAt_id u).fun_div ((hasDerivAt_id u).const_add 1) hn using 1 <;> try rfl
  simp <;> ring
theorem frac_half_deriv (u : ℝ) (hu : 0≤u) :
    HasDerivAt (fun t=>t/(2*(1+t))) (2/(2*(1+u))^2) u := by
  have hn : 2*(1+u)≠0 := by positivity
  convert (hasDerivAt_id u).fun_div (((hasDerivAt_id u).const_add 1).const_mul 2) hn using 1 <;> try rfl
  simp <;> ring

theorem ex_coord000 (e : Unit) (x : V2) : coord exA e x 0 0 0=plateauA := by
  funext t; norm_num [coord,exA]
theorem ex_coord001 (e : Unit) (x : V2) : coord exA e x 0 0 1=(fun _=>plateauA (x 0)) := by
  funext t; norm_num [coord,exA,Function.update_of_ne]
theorem ex_coord010 (e : Unit) (x : V2) : coord exA e x 0 1 0=(fun _=>1/(1+x 1)) := by
  funext t; norm_num [coord,exA,Function.update_of_ne]
theorem ex_coord011 (e : Unit) (x : V2) : coord exA e x 0 1 1=(fun t=>1/(1+t)) := by
  funext t; norm_num [coord,exA]
theorem ex_coord10 (e : Unit) (x : V2) (l : Fin 2) : coord exA e x 1 0 l=(fun _=>0) := by
  funext t; norm_num [coord,exA]
theorem ex_coord110 (e : Unit) (x : V2) : coord exA e x 1 1 0=(fun _=>1/(2*(1+x 1))) := by
  funext t; norm_num [coord,exA,Function.update_of_ne]
theorem ex_coord111 (e : Unit) (x : V2) : coord exA e x 1 1 1=(fun t=>1/(2*(1+t))) := by
  funext t; norm_num [coord,exA]
/-- Actual source A5, not simply monotonicity of the population map. -/
theorem ex_A5 : A5 exA := by
  constructor
  · intro e x hx i j l
    have h1 := hx 1
    fin_cases i <;> fin_cases j <;> fin_cases l
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 0 0 0) d (Ici 0) (x 0)
      rw [ex_coord000]
      exact ⟨plateauAp (x 0),plateauAp_nonpos _,(plateauA_deriv _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 0 0 1) d (Ici 0) (x 1)
      rw [ex_coord001]
      exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 0 1 0) d (Ici 0) (x 0)
      rw [ex_coord010]
      exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 0 1 1) d (Ici 0) (x 1)
      rw [ex_coord011]
      exact ⟨-1/(1+x 1)^2,div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity),(recip_deriv (x 1) h1).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 1 0 0) d (Ici 0) (x 0)
      rw [ex_coord10]
      exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 1 0 1) d (Ici 0) (x 1)
      rw [ex_coord10]
      exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 1 1 0) d (Ici 0) (x 0)
      rw [ex_coord110]
      exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
    · change ∃d : ℝ,d≤0 ∧ HasDerivWithinAt (coord exA e x 1 1 1) d (Ici 0) (x 1)
      rw [ex_coord111]
      exact ⟨-2/(2*(1+x 1))^2,div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity),(recip_half_deriv (x 1) h1).hasDerivWithinAt⟩
  · intro i
    refine ⟨1,1,?_⟩
    intro e x hx
    have h1 := hx 1
    fin_cases i
    · change ∃d : ℝ,d<0 ∧ HasDerivWithinAt (coord exA e x 0 1 1) d (Ici 0) (x 1)
      rw [ex_coord011]
      exact ⟨-1/(1+x 1)^2,div_neg_of_neg_of_pos (by norm_num) (by positivity),(recip_deriv (x 1) h1).hasDerivWithinAt⟩
    · change ∃d : ℝ,d<0 ∧ HasDerivWithinAt (coord exA e x 1 1 1) d (Ici 0) (x 1)
      rw [ex_coord111]
      exact ⟨-2/(2*(1+x 1))^2,div_neg_of_neg_of_pos (by norm_num) (by positivity),(recip_half_deriv (x 1) h1).hasDerivWithinAt⟩
theorem ex_popcoord00 (e : Unit) (x : V2) :
    (fun t=>pop exA e (Function.update x 0 t) 0)=(fun t=>plateauG t+x 1/(1+x 1)) := by
  funext t; rw [ex_pop0]; norm_num [Function.update_of_ne]
theorem ex_popcoord01 (e : Unit) (x : V2) :
    (fun t=>pop exA e (Function.update x 1 t) 0)=(fun t=>plateauG (x 0)+t/(1+t)) := by
  funext t; rw [ex_pop0]; norm_num [Function.update_of_ne]
theorem ex_popcoord10 (e : Unit) (x : V2) :
    (fun t=>pop exA e (Function.update x 0 t) 1)=(fun _=>x 1/(2*(1+x 1))) := by
  funext t; rw [ex_pop1]; norm_num [Function.update_of_ne]
theorem ex_popcoord11 (e : Unit) (x : V2) :
    (fun t=>pop exA e (Function.update x 1 t) 1)=(fun t=>t/(2*(1+t))) := by
  funext t; rw [ex_pop1]; simp
theorem ex_A6 : A6 exA := by
  intro e x hx i l
  have h1 := hx 1
  fin_cases i <;> fin_cases l
  · change ∃d : ℝ,0≤d ∧ HasDerivWithinAt (fun t=>pop exA e (Function.update x 0 t) 0) d (Ici 0) (x 0)
    rw [ex_popcoord00]
    exact ⟨plateauGp _,plateauGp_nonneg _,((plateauG_deriv (x 0)).add_const _).hasDerivWithinAt⟩
  · change ∃d : ℝ,0≤d ∧ HasDerivWithinAt (fun t=>pop exA e (Function.update x 1 t) 0) d (Ici 0) (x 1)
    rw [ex_popcoord01]
    exact ⟨1/(1+x 1)^2,by positivity,((frac_deriv (x 1) h1).const_add _).hasDerivWithinAt⟩
  · change ∃d : ℝ,0≤d ∧ HasDerivWithinAt (fun t=>pop exA e (Function.update x 0 t) 1) d (Ici 0) (x 0)
    rw [ex_popcoord10]
    exact ⟨0,le_rfl,(hasDerivAt_const _ _).hasDerivWithinAt⟩
  · change ∃d : ℝ,0≤d ∧ HasDerivWithinAt (fun t=>pop exA e (Function.update x 1 t) 1) d (Ici 0) (x 1)
    rw [ex_popcoord11]
    exact ⟨2/(2*(1+x 1))^2,by positivity,(frac_half_deriv (x 1) h1).hasDerivWithinAt⟩
end
end BS
