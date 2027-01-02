import Correlation
import GaugeForm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

theorem gd_mul (a b c d : ℂ) : gd a b*gd c d=gd (a*c) (b*d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gd,Matrix.mul_apply,Fin.sum_univ_two]

theorem gd_adj (u v : ℂ) : (gd u v)ᴴ=gd (star u) (star v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gd,Matrix.conjTranspose_apply]

theorem gd_one : gd 1 1=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gd]

theorem gd_smul (c a b : ℂ) : c • gd a b=gd (c*a) (c*b) := by ext i j; fin_cases i <;> fin_cases j <;> simp [gd,Matrix.smul_apply]

theorem phase_unit (u : ℂ) (hu : ‖u‖=1) : star u*u=1 := by
  change conj u * u=1
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hu]; norm_num

theorem gd_left (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) : (gd u v)ᴴ*gd u v=1 := by rw [gd_adj,gd_mul,phase_unit u hu,phase_unit v hv,gd_one]
theorem gd_right (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) : gd u v*(gd u v)ᴴ=1 := by rw [gd_adj,gd_mul,mul_comm u,mul_comm v,phase_unit u hu,phase_unit v hv,gd_one]

theorem gd_Z (u v : ℂ) : gd u v*Z=Z*gd u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [gd,Z,Matrix.mul_apply,Fin.sum_univ_two]

def angleWave (k : ℝ) : Mat := gd (wave k (-1)) (wave k 1)

theorem angleWave_eq (k : ℝ) : angleWave k=wave k (-1) • P+wave k 1 • Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [angleWave,gd,P,Q,Matrix.smul_apply]

theorem angleWave_comm (k : ℝ) (u v : ℂ) : angleWave k * gd u v=gd u v*angleWave k := by simp [angleWave,gd_mul,mul_comm]

theorem phase_exp (u : ℂ) (hu : ‖u‖=1) : Complex.exp ((Complex.arg u:ℂ)*Complex.I)=u := by
  simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

theorem diag_phase (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ γ : ℂ,∃ θ : ℝ, ‖γ‖=1 ∧ ∀ k,angleWave k*gd u v=γ • angleWave (k+θ) := by
  let α := Complex.arg u
  let β := Complex.arg v
  let γ := Complex.exp ((((α+β)/2:ℝ):ℂ)*Complex.I)
  let θ := (β-α)/2
  refine ⟨γ,θ,?_,?_⟩
  · dsimp [γ]; exact Complex.norm_exp_ofReal_mul_I _
  · intro k
    have eu : Complex.exp ((α:ℂ)*Complex.I)=u := phase_exp u hu
    have ev : Complex.exp ((β:ℂ)*Complex.I)=v := phase_exp v hv
    have e1 : wave k (-1)*u=γ*wave (k+θ) (-1) := by
      calc wave k (-1)*u=wave k (-1)*Complex.exp ((α:ℂ)*Complex.I) := congrArg (fun z=>wave k (-1)*z) eu.symm
           _=_ := by
             dsimp [wave,γ,θ]
             rw [←Complex.exp_add,←Complex.exp_add]
             apply congrArg Complex.exp
             push_cast
             ring
    have e2 : wave k 1*v=γ*wave (k+θ) 1 := by
      calc wave k 1*v=wave k 1*Complex.exp ((β:ℂ)*Complex.I) := congrArg (fun z=>wave k 1*z) ev.symm
           _=_ := by
             dsimp [wave,γ,θ]
             rw [←Complex.exp_add,←Complex.exp_add]
             apply congrArg Complex.exp
             push_cast
             ring
    rw [angleWave,gd_mul,angleWave,gd_smul,e1,e2]

theorem conjugate_pow (T M : Mat) (hl : Tᴴ*T=1) (hr : T*Tᴴ=1) (j : ℕ) :
    (T*M*Tᴴ)^j=T*M^j*Tᴴ := by
  induction j with
  | zero => simp [hr]
  | succ j ih => rw [pow_succ,ih,pow_succ]
                 calc T*M^j*Tᴴ*(T*M*Tᴴ)=T*M^j*(Tᴴ*T)*M*Tᴴ := by noncomm_ring
                      _=_ := by rw [hl,mul_one]; simp only [mul_assoc]

theorem corr_conjugate (T V M : Mat) (hl : Tᴴ*T=1) (hr : T*Tᴴ=1) (j : ℕ) :
    corrMat (T*V*Tᴴ) (T*M*Tᴴ) j=corrMat V M j := by
  unfold corrMat
  rw [conjugate_pow T M hl hr,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he : T*V*Tᴴ*(T*((M^j)ᴴ*Tᴴ))*(T*V*Tᴴ)*(T*M^j*Tᴴ) =
      T*V*(Tᴴ*T)*(M^j)ᴴ*(Tᴴ*T)*V*(Tᴴ*T)*M^j*Tᴴ := by noncomm_ring
  rw [he,hl,mul_one,mul_one,mul_one,Matrix.trace_mul_comm,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,hl,one_mul]

theorem gauge_UV (C : Coin) (r s : ℝ) (h : r^2+s^2=1) (hr : 0<r) (hs : 0<s)
    (er : r=‖C.C 0 0‖) (es : s=Real.sqrt (1-r^2)) :
    ∃ w γ : ℂ,∃ θ : ℝ, ‖w‖=1 ∧ ‖γ‖=1 ∧
      V C=gd w 1*V (realCoin r s h)*(gd w 1)ᴴ ∧
      ∀ k, Uk C k=γ • (gd w 1*Uk (realCoin r s h) (k+θ)*(gd w 1)ᴴ) := by
  let R := realCoin r s h
  obtain ⟨u,v,w,hu,hv,hw,hC⟩ := gauge_form C r s hr hs er es h
  let T := gd w 1
  let D := gd u v
  have tl : Tᴴ*T=1 := gd_left w 1 hw (by norm_num)
  have tr : T*Tᴴ=1 := gd_right w 1 hw (by norm_num)
  have dl : Dᴴ*D=1 := gd_left u v hu hv
  have dr : D*Dᴴ=1 := gd_right u v hu hv
  change C.C=D*T*R.C*Tᴴ at hC
  obtain ⟨γ,θ,hγ,hg⟩ := diag_phase u v hu hv
  have hU (k : ℝ) : Uk C k=γ • (T*Uk R (k+θ)*Tᴴ) := by
    rw [Uk_formula,Uk_formula,←angleWave_eq,←angleWave_eq,hC]
    calc angleWave k*(D*T*R.C*Tᴴ)=((angleWave k*D)*T)*R.C*Tᴴ := by simp only [mul_assoc]
         _=_ := by
           rw [hg k,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,angleWave_comm (k+θ) w 1]
           simp only [mul_assoc]
           rfl
  have hV : V C=T*V R*Tᴴ := by
    unfold V; rw [hC,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc T*(R.Cᴴ*(Tᴴ*Dᴴ))*Z*(D*T*R.C*Tᴴ) = T*R.Cᴴ*Tᴴ*Dᴴ*(Z*D)*T*R.C*Tᴴ := by noncomm_ring
         _ = _ := by
           have zd : Z*D=D*Z := (gd_Z u v).symm
           rw [zd]
           calc T*R.Cᴴ*Tᴴ*Dᴴ*(D*Z)*T*R.C*Tᴴ = T*R.Cᴴ*Tᴴ*(Dᴴ*D)*Z*T*R.C*Tᴴ := by noncomm_ring
                _ = _ := by
                  have zt : Z*T=T*Z := (gd_Z w 1).symm
                  rw [dl,mul_one,mul_assoc (T*R.Cᴴ*Tᴴ) Z T,zt]
                  calc T*R.Cᴴ*Tᴴ*(T*Z)*R.C*Tᴴ = T*R.Cᴴ*(Tᴴ*T)*Z*R.C*Tᴴ := by noncomm_ring
                       _ = _ := by rw [tl,mul_one]; simp only [mul_assoc]
  exact ⟨w,γ,θ,hw,hγ,hV,hU⟩

theorem gauge_corr (C : Coin) (r s : ℝ) (h : r^2+s^2=1) (hr : 0<r) (hs : 0<s)
    (er : r=‖C.C 0 0‖) (es : s=Real.sqrt (1-r^2)) :
    ∃ θ : ℝ,∀ j k,corr C j k=corr (realCoin r s h) j (k+θ) := by
  obtain ⟨w,γ,θ,hw,hγ,hV,hU⟩ := gauge_UV C r s h hr hs er es
  refine ⟨θ,?_⟩
  intro j k
  unfold corr
  rw [hU k,hV,corr_phase _ _ γ (phase_unit γ hγ),corr_conjugate (gd w 1) _ _ (gd_left w 1 hw (by norm_num)) (gd_right w 1 hw (by norm_num))]

theorem wave_periodic (j : ℤ) : Function.Periodic (fun k : ℝ=>wave k j) (2*Real.pi) := by
  intro k; unfold wave
  push_cast
  rw [show (j:ℂ)*((k:ℂ)+2*(Real.pi:ℂ))*Complex.I=(j:ℂ)*(k:ℂ)*Complex.I+(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem corr_periodic (C : Coin) (j : ℕ) : Function.Periodic (corr C j) (2*Real.pi) := by
  intro k
  simp only [corr_eq,trace_eval,show ∀ i : ℤ,wave (k+2*Real.pi) i=wave k i from fun i=>wave_periodic i k]

theorem av_shift (f : ℝ→ℝ) (hp : Function.Periodic f (2*Real.pi)) (θ : ℝ) : avR (fun k=>f (k+θ))=avR f := by
  unfold avR
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi) θ,hp.intervalIntegral_add_eq θ 0,zero_add]

theorem gauge_AB (C : Coin) (r s : ℝ) (h : r^2+s^2=1) (hr : 0<r) (hs : 0<s)
    (er : r=‖C.C 0 0‖) (es : s=Real.sqrt (1-r^2)) (n : ℕ) :
    A C n=A (realCoin r s h) n ∧ B C n=B (realCoin r s h) n := by
  obtain ⟨θ,hθ⟩ := gauge_corr C r s h hr hs er es
  have hb (m : ℕ) : B C m=B (realCoin r s h) m := by
    rw [B_sum,B_sum]
    apply sum_congr rfl
    intro j hj
    have he : corr C j=fun k=>corr (realCoin r s h) j (k+θ) := funext (hθ j)
    rw [he,av_shift _ (corr_periodic _ j)]
  exact ⟨by linarith [hb (n+1),recurrence C n,recurrence (realCoin r s h) n],hb n⟩
end KNS
