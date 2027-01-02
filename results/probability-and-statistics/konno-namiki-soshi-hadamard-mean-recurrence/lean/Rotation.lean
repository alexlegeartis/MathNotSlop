import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

noncomputable section
open Matrix Finset Real
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS
abbrev MatR := Matrix (Fin 2) (Fin 2) ℂ

def rot (J : MatR) (t : ℝ) : MatR := ((cos t:ℝ):ℂ) • (1:MatR) + ((sin t:ℝ):ℂ) • J

theorem rot_add (J : MatR) (hj : J*J= -1) (t u : ℝ) : rot J (t+u)=rot J t*rot J u := by
  unfold rot
  rw [cos_add,sin_add,add_mul,mul_add,mul_add]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hj,smul_smul,smul_neg,add_smul,sub_smul]
  simp only [mul_comm ((cos u:ℝ):ℂ),mul_comm ((sin u:ℝ):ℂ)]
  abel

theorem rot_pow (J : MatR) (hj : J*J= -1) (t : ℝ) (n : ℕ) : (rot J t)^n=rot J ((n:ℝ)*t) := by
  induction n with
  | zero => simp [rot]
  | succ n ih => rw [pow_succ,ih,←rot_add J hj,Nat.cast_succ]; congr 1; ring

theorem rot_adj (J : MatR) (hj : Jᴴ= -J) (t : ℝ) : (rot J t)ᴴ=((cos t:ℝ):ℂ) • (1:MatR) - ((sin t:ℝ):ℂ) • J := by
  simp only [rot,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hj,smul_neg,sub_eq_add_neg,Matrix.conjTranspose_one]
  rw [show star ((cos t:ℝ):ℂ)=((cos t:ℝ):ℂ) from Complex.conj_ofReal _,show star ((sin t:ℝ):ℂ)=((sin t:ℝ):ℂ) from Complex.conj_ofReal _]

def corrMat (V M : MatR) (j : ℕ) : ℝ := (Matrix.trace (V*(M^j)ᴴ*V*M^j)).re/2

theorem tr_rot_corr (V J : MatR) (hV : V*V=1) (hJ : Jᴴ= -J) (t : ℝ) :
    Matrix.trace (V*(rot J t)ᴴ*V*rot J t)=
      (2:ℂ)*((cos t:ℝ):ℂ)^2-((sin t:ℝ):ℂ)^2*Matrix.trace (V*J*V*J) := by
  rw [rot_adj J hJ]
  unfold rot
  have he : V * (((cos t:ℝ):ℂ) • (1:MatR) - ((sin t:ℝ):ℂ) • J) * V * (((cos t:ℝ):ℂ) • (1:MatR) + ((sin t:ℝ):ℂ) • J)=
      (((cos t:ℝ):ℂ)^2) • (V*V)+(((cos t:ℝ):ℂ)*((sin t:ℝ):ℂ)) • (V*V*J)-(((cos t:ℝ):ℂ)*((sin t:ℝ):ℂ)) • (V*J*V)-(((sin t:ℝ):ℂ)^2) • (V*J*V*J) := by
    simp only [mul_add,mul_sub,sub_mul,add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,smul_smul,pow_two]
    rw [mul_comm ((sin t:ℝ):ℂ) ((cos t:ℝ):ℂ)]
    abel
  rw [he,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add]
  simp only [Matrix.trace_smul,smul_eq_mul,hV,one_mul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
  have ht : Matrix.trace (V*J*V)=Matrix.trace J := by
    rw [Matrix.trace_mul_comm (V*J) V,←Matrix.mul_assoc,hV,one_mul]
  rw [ht]; ring

theorem rot_corr (V J : MatR) (hV : V*V=1) (hJ : Jᴴ= -J) (hJ2 : J*J= -1)
    (t : ℝ) (ht : sin t≠0) (j : ℕ) :
    corrMat V (rot J t) j=1+(corrMat V (rot J t) 1-1)*(sin ((j:ℝ)*t)^2/sin t^2) := by
  unfold corrMat
  rw [rot_pow J hJ2, pow_one,tr_rot_corr V J hV hJ,tr_rot_corr V J hV hJ]
  simp only [Complex.sub_re,Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  norm_num
  have h1 : cos t^2=1-sin t^2 := by linarith [sin_sq_add_cos_sq t]
  have h2 : cos ((j:ℝ)*t)^2=1-sin ((j:ℝ)*t)^2 := by linarith [sin_sq_add_cos_sq ((j:ℝ)*t)]
  rw [h1,h2]
  field_simp [ht]
  <;> ring

theorem rot_repr (M : MatR) (t : ℝ) (ht : sin t≠0) (hU : Mᴴ*M=1)
    (hS : M+Mᴴ=(2*((cos t:ℝ):ℂ)) • (1:MatR)) :
    ∃ J : MatR, Jᴴ= -J ∧ J*J= -1 ∧ M=rot J t := by
  let a := ((cos t:ℝ):ℂ)
  let b := ((sin t:ℝ):ℂ)
  have hb : b≠0 := by dsimp [b]; exact_mod_cast ht
  let D := M-a • (1:MatR)
  let J := b⁻¹ • D
  have hm : Mᴴ=(2*a) • (1:MatR)-M := by rw [←hS]; abel
  have hD : Dᴴ= -D := by
    unfold D a
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hm]
    rw [show star ((cos t:ℝ):ℂ)=((cos t:ℝ):ℂ) from Complex.conj_ofReal _,Matrix.conjTranspose_one]
    change (2*((cos t:ℝ):ℂ)) • (1:MatR)-M-((cos t:ℝ):ℂ) • (1:MatR)=-(M-((cos t:ℝ):ℂ) • (1:MatR))
    rw [two_mul,add_smul]; abel
  have hm2 : M*M=(2*a) • M-1 := by
    rw [hm,sub_mul,Matrix.smul_mul,one_mul] at hU
    calc M*M=(2*a) • M-((2*a) • M-M*M) := by abel
         _=_ := by rw [hU]
  have hD2 : D*D=-(b^2) • (1:MatR) := by
    unfold D
    rw [sub_mul,mul_sub,mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,one_mul,hm2]
    have he : a^2+b^2=1 := by dsimp [a,b]; exact_mod_cast (cos_sq_add_sin_sq t)
    have he' : a*a-1=-(b^2) := by linear_combination he
    rw [two_mul,add_smul]
    calc
      a • M + a • M - 1 - a • M - (a • M - (a*a) • (1:MatR)) = (a*a-1) • (1:MatR) := by
        rw [sub_smul,one_smul]; abel
      _ = _ := by rw [he']
  have hJ : Jᴴ= -J := by
    unfold J; rw [Matrix.conjTranspose_smul,hD]
    rw [show star b⁻¹=b⁻¹ by rw [star_inv₀]; exact congrArg Inv.inv (Complex.conj_ofReal (sin t))]
    rw [smul_neg]
  have hJ2 : J*J= -1 := by
    unfold J; rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hD2,smul_smul]
    have he : b⁻¹*b⁻¹*-(b^2)= -1 := by field_simp <;> ring
    rw [he,neg_one_smul]
  refine ⟨J,hJ,hJ2,?_⟩
  unfold rot
  change M=a • (1:MatR)+b • (b⁻¹ • (M-a • (1:MatR)))
  rw [smul_smul,mul_inv_cancel₀ hb,one_smul]; abel

end KNS
