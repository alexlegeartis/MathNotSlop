import Gauge
import Entry

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

theorem eval_mean_step (C : Coin) (n : ℕ) (k : ℝ) :
    eval k (K C (n+1))=V C+(Uk C k)ᴴ*eval k (K C n)*Uk C k := by
  rw [K_succ,map_add,eval_emb,eval_mul,eval_mul,eval_adj,Uk]

theorem conjugate_mean_step (T U V M : Mat) (g : ℂ) (ht : Tᴴ*T=1)
    (hg : star g*g=1) :
    T*V*Tᴴ+(g • (T*U*Tᴴ))ᴴ*(T*M*Tᴴ)*(g • (T*U*Tᴴ))=
      T*(V+Uᴴ*M*U)*Tᴴ := by
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hg1 : g*star g=1 := (mul_comm _ _).trans hg
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hg1,one_smul]
  have e : T*(Uᴴ*Tᴴ)*(T*M*Tᴴ)*(T*U*Tᴴ)=T*Uᴴ*(Tᴴ*T)*M*(Tᴴ*T)*U*Tᴴ := by noncomm_ring
  rw [e,ht,mul_one,mul_one]; noncomm_ring

theorem eval_mean_gauge (C R : Coin) (w g : ℂ) (θ : ℝ)
    (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hV : V C=gd w 1*V R*(gd w 1)ᴴ)
    (hU : ∀ k,Uk C k=g • (gd w 1*Uk R (k+θ)*(gd w 1)ᴴ)) (n : ℕ) (k : ℝ) :
    eval k (K C n)=gd w 1*eval (k+θ) (K R n)*(gd w 1)ᴴ := by
  induction n with
  | zero => simp [K_zero]
  | succ n ih =>
    rw [eval_mean_step,eval_mean_step,hV,hU k,ih]
    exact conjugate_mean_step _ _ _ _ _ (gd_left w 1 hw (by norm_num)) (phase_unit g hg)

theorem entry_periodic (f : Laurent) (i l : Fin 2) : Function.Periodic (fun k : ℝ=>eval k f i l) (2*Real.pi) := by
  intro k
  simp only [entry_eval,show ∀ j : ℤ,wave (k+2*Real.pi) j=wave k j from fun j=>wave_periodic j k]

theorem gauge_entry (w : ℂ) (M : Mat) (i l : Fin 2) :
    (gd w 1*M*(gd w 1)ᴴ) i l=(gd w 1 i i*star (gd w 1 l l))*M i l := by
  fin_cases i <;> fin_cases l <;>
    simp [gd,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem full_complex_mean_gauge (C : Coin) (r s : ℝ) (h : r^2+s^2=1)
    (hr : 0<r) (hs : 0<s) (er : r=‖C.C 0 0‖) (es : s=Real.sqrt (1-r^2)) :
    ∃ w : ℂ, ‖w‖=1 ∧ ∀ n : ℕ,ct (K C n)=gd w 1*ct (K (realCoin r s h) n)*(gd w 1)ᴴ := by
  obtain ⟨w,g,θ,hw,hg,hV,hU⟩ := gauge_UV C r s h hr hs er es
  refine ⟨w,hw,?_⟩
  intro n
  ext i l
  change coeff (K C n) 0 i l=(gd w 1*coeff (K (realCoin r s h) n) 0*(gd w 1)ᴴ) i l
  rw [←avC_entry (K C n) i l,gauge_entry]
  have he (k : ℝ) : eval k (K C n) i l=
      (gd w 1 i i*star (gd w 1 l l))*eval (k+θ) (K (realCoin r s h) n) i l := by
    rw [eval_mean_gauge C _ w g θ hw hg hV hU,gauge_entry]
  simp_rw [he,avC_const_mul,avC_shift _ (entry_periodic _ _ _),avC_entry]
end KNS
