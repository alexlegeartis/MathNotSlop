import Energy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Set Filter Topology
namespace Kirchhoff
noncomputable section

def w2 : Vec 2 := fun i=>if i.val=0 then 2 else 1
def a2 : Vec 2 := fun i=>if i.val=0 then 1 else 0
def b2 : Vec 2 := fun i=>if i.val=0 then 0 else 4
def lam2 : Vec 2 := fun i=>(w2 i)^2
lemma w2_ne (i:Fin 2) : w2 i≠0 := by fin_cases i <;> norm_num [w2]
def V2 : LinearPath lam2 (fun _=>1) 1 a2 b2 := harmonic w2 a2 b2 w2_ne

def w4 : Vec 4 := fun i=>if i.val<2 then 1 else 2
def a4 : Vec 4 := fun i=>if i.val%2=0 then 1 else 0
def b4 : Vec 4 := fun i=>if i.val%2=0 then 0 else w4 i
def lam4 : Vec 4 := fun i=>(w4 i)^2
lemma w4_ne (i:Fin 4) : w4 i≠0 := by fin_cases i <;> norm_num [w4]
def V4 : LinearPath lam4 (fun _=>1) 1 a4 b4 := harmonic w4 a4 b4 w4_ne

lemma ex2_energy0 : energy lam2 a2=4 := by norm_num [energy,lam2,w2,a2,Fin.sum_univ_succ]
lemma ex2_normA2 : normA2 lam2 a2=16 := by norm_num [normA2,lam2,w2,a2,Fin.sum_univ_succ]
lemma ex2_kinetic : energy lam2 b2=16 := by norm_num [energy,lam2,w2,b2,Fin.sum_univ_succ]
lemma ex2_dot : dotA lam2 a2 b2=0 := by norm_num [dotA,lam2,w2,a2,b2,Fin.sum_univ_succ]
lemma ex2_positive : ∀ i,0<lam2 i := fun i=>sq_pos_of_ne_zero (w2_ne i)

lemma ex4_energy0 : energy lam4 a4=5 := by norm_num [energy,lam4,w4,a4,Fin.sum_univ_succ]
lemma ex4_normA2 : normA2 lam4 a4=17 := by norm_num [normA2,lam4,w4,a4,Fin.sum_univ_succ]
lemma ex4_kinetic : energy lam4 b4=17 := by norm_num [energy,lam4,w4,b4,Fin.sum_univ_succ]
lemma ex4_dot : dotA lam4 a4 b4=0 := by norm_num [dotA,lam4,w4,a4,b4,Fin.sum_univ_succ]
lemma ex4_positive : ∀ i,0<lam4 i := fun i=>sq_pos_of_ne_zero (w4_ne i)

lemma ex2_energy (t:ℝ) : energy lam2 (V2.f t)=4+16*(Real.sin t)^4 := by
  norm_num [energy,lam2,w2,a2,b2,V2,harmonic,hval,Fin.sum_univ_succ]
  rw [Real.cos_two_mul_eq_one_sub]
  ring

lemma ex4_energy (t:ℝ) : energy lam4 (V4.f t)=5 := by
  norm_num [energy,lam4,w4,a4,b4,V4,harmonic,hval,Fin.sum_univ_succ]
  nlinarith [Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq (2*t)]

lemma ex2_base (t:ℝ) : energy lam2 a2≤energy lam2 (V2.f t) := by
  rw [ex2_energy0,ex2_energy]
  linarith [show 0≤16*(Real.sin t)^4 by positivity]

lemma ex4_base (t:ℝ) : energy lam4 a4≤energy lam4 (V4.f t) := by rw [ex4_energy0,ex4_energy]

lemma ex2_deriv (t:ℝ) :
    deriv (fun s=>energy lam2 (V2.f s)) t=64*(Real.sin t)^3*Real.cos t := by
  rw [show (fun s=>energy lam2 (V2.f s))=(fun s=>4+16*(Real.sin s)^4) from funext ex2_energy]
  have H := (((Real.hasDerivAt_sin t).pow 4).const_mul 16).const_add 4
  have E : (16:ℝ)*(4*(Real.sin t)^(4-1)*Real.cos t)=64*(Real.sin t)^3*Real.cos t := by ring
  exact H.deriv.trans E

lemma ex2_base_limit : Tendsto (fun t=>deriv (fun s=>energy lam2 (V2.f s)) t/t^(1+1:ℕ))
    rightZero (𝓝 0) := by
  have H : Tendsto (fun t=>Real.sin t/t) rightZero (𝓝 1) := by
    simpa [Real.cos_zero,Real.sin_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have HS : Tendsto Real.sin rightZero (𝓝 0) := by
    simpa using Real.continuous_sin.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have HC : Tendsto Real.cos rightZero (𝓝 1) := by
    simpa using Real.continuous_cos.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have L := (((H.pow 2).mul HS).mul HC).const_mul (64:ℝ)
  simp only [one_pow,mul_zero,zero_mul] at L
  apply L.congr'
  filter_upwards [right_pos] with t ht
  rw [ex2_deriv]
  field_simp [ht.ne']
  <;> ring

lemma ex4_base_limit (k:ℕ) : Tendsto (fun t=>deriv (fun s=>energy lam4 (V4.f s)) t/t^(k+1))
    rightZero (𝓝 0) := by
  simp_rw [show (fun s=>energy lam4 (V4.f s))=(fun _:ℝ=>5) from funext ex4_energy,deriv_const,zero_div]
  exact tendsto_const_nhds

lemma ex2_eig_a : eig lam2 a2 4 := by
  constructor
  · intro E
    have H:=congrFun E (0:Fin 2)
    norm_num [a2] at H
  · funext i; fin_cases i <;> norm_num [diag,lam2,w2,a2,Pi.smul_apply,smul_eq_mul]
lemma ex2_eig_b : eig lam2 b2 1 := by
  constructor
  · intro E
    have H:=congrFun E (1:Fin 2)
    norm_num [b2] at H
  · funext i; fin_cases i <;> norm_num [diag,lam2,w2,b2,Pi.smul_apply,smul_eq_mul]

lemma ex2_no_common : ¬∃ e,eig lam2 a2 e ∧ eig lam2 b2 e := by
  intro H
  obtain ⟨e,ha,hb⟩:=H
  have E:=congrFun ha.2 (0:Fin 2)
  have F:=congrFun hb.2 (1:Fin 2)
  norm_num [diag,lam2,w2,a2,b2,Pi.smul_apply,smul_eq_mul] at E F
  linarith

lemma ex4_no_eig_a : ∀ e,¬eig lam4 a4 e := by
  intro e h
  have E:=congrFun h.2 (0:Fin 4)
  have F:=congrFun h.2 (2:Fin 4)
  norm_num [diag,lam4,w4,a4,Pi.smul_apply,smul_eq_mul] at E F
  linarith
lemma ex4_no_eig_b : ∀ e,¬eig lam4 b4 e := by
  intro e h
  have E:=congrFun h.2 (1:Fin 4)
  have F:=congrFun h.2 (3:Fin 4)
  norm_num [diag,lam4,w4,b4,Pi.smul_apply,smul_eq_mul] at E F
  linarith

end
end Kirchhoff
