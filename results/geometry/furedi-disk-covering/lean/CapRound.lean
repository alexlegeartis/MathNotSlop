import CapMix
import RoundedRect

namespace OSP.Furedi

theorem ucos_upper (l : ℤ) (r : ℝ) (hl : 0 ≤ l) (hlr : (l:ℝ) ≤ r)
    (hr : r ≤ (N:ℝ)) :
    Real.sqrt ((N:ℝ)^2-r^2) ≤ (ucos l:ℝ) := by
  have hl0 : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hN0 : 0 ≤ (N:ℝ) := by norm_num [N]
  have hr0 : 0 ≤ r := hl0.trans hlr
  have rad : 0 ≤ N2-l*l := by
    have d := mul_nonneg (sub_nonneg.mpr (hlr.trans hr)) (add_nonneg hN0 hl0)
    have h : (0:ℝ) ≤ (N:ℝ)*(N:ℝ)-(l:ℝ)*(l:ℝ) := by nlinarith
    exact_mod_cast h
  have hu := (rounded_sqrt (N2-l*l) rad).2
  have hm : (N:ℝ)^2-r^2 ≤ ((N2-l*l:ℤ):ℝ) := by
    have d := mul_nonneg (sub_nonneg.mpr hlr) (add_nonneg hr0 hl0)
    unfold N2
    push_cast
    nlinarith
  exact (Real.sqrt_le_sqrt hm).trans hu

theorem paircut_upper (l m : ℤ) (r s : ℝ)
    (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hlr : (l:ℝ) ≤ r) (hms : (m:ℝ) ≤ s)
    (hr : r ≤ (N:ℝ)) (hs : s ≤ (N:ℝ)) :
    (Real.sqrt ((N:ℝ)^2-r^2)*Real.sqrt ((N:ℝ)^2-s^2)-r*s)/(N:ℝ)
      ≤ (cdiv (ucos l*ucos m-l*m) N:ℝ) := by
  have a := ucos_upper l r hl hlr hr
  have b := ucos_upper m s hm hms hs
  have ar := Real.sqrt_nonneg ((N:ℝ)^2-r^2)
  have br := Real.sqrt_nonneg ((N:ℝ)^2-s^2)
  have ab := mul_le_mul a b br (ar.trans a)
  have hml : (0:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hls : (0:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  have z := mul_le_mul hlr hms hml (hls.trans hlr)
  have hN : 0 ≤ (N:ℝ) := by norm_num [N]
  have nN : 0<N := by norm_num [N]
  apply le_trans (div_le_div_of_nonneg_right _ hN) (cdiv_real _ _ nN)
  push_cast
  linarith

theorem shave_lower (l h : ℤ) (r : ℝ) (hl : 0≤l) (hh : 0≤h) (h2 : h≤2*l)
    (hr : (l:ℝ)≤r) :
    let d := fsqrt (4*l^2-h*h)
    0≤(d:ℝ) ∧ (d:ℝ)*(d:ℝ)+(h:ℝ)*(h:ℝ)≤4*r*r := by
  dsimp
  have hl0 : (0:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
  have h' : (0:ℝ)≤(h:ℝ) := by exact_mod_cast hh
  have h₂ : (h:ℝ)≤2*(l:ℝ) := by exact_mod_cast h2
  have nonneg : 0≤4*l^2-h*h := by
    have q := mul_nonneg (sub_nonneg.mpr h₂) (show (0:ℝ)≤2*(l:ℝ)+(h:ℝ) by linarith)
    have e : (0:ℝ)≤4*(l:ℝ)^2-(h:ℝ)*(h:ℝ) := by nlinarith
    exact_mod_cast e
  obtain ⟨q,v,_⟩ := fsqrt_sq_bounds (4*l^2-h*h) nonneg
  have v' : (fsqrt (4*l^2-h*h):ℝ)*(fsqrt (4*l^2-h*h):ℝ) ≤ 4*(l:ℝ)^2-(h:ℝ)*(h:ℝ) := by
    exact_mod_cast v
  have mul := mul_nonneg (sub_nonneg.mpr hr) (show (0:ℝ)≤r+(l:ℝ) by linarith)
  exact ⟨by exact_mod_cast q,by nlinarith⟩

#print axioms paircut_upper
#print axioms shave_lower
end OSP.Furedi
