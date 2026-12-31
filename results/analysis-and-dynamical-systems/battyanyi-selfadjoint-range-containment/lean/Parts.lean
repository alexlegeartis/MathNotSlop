import InvertibleV
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace
namespace BD
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def jordan (A T : Op H) : Op H := T*A-A*star T
def selfSet : Set (Op H) := {A|star A=A}
def skewSet : Set (Op H) := {A|star A= -A}
def jordanRange (A : Op H) : Set (Op H) := Set.range (jordan A)
def U (A : Op H) : Op H := (1/2:ℂ) • (A+star A)
def V (A : Op H) : Op H := (-Complex.I/2) • (A-star A)
theorem U_self (A : Op H) : star (U A)=U A := by
  unfold U
  rw [star_smul,star_add,star_star,add_comm]
  norm_num
theorem V_self (A : Op H) : star (V A)=V A := by
  unfold V
  rw [star_smul,star_sub,star_star,← neg_sub A (star A),smul_neg,← neg_smul]
  congr 1
  simp <;> ring
theorem decompose (A : Op H) : A=U A+Complex.I • V A := by
  unfold U V
  rw [smul_smul]
  have hi : Complex.I*(-Complex.I/2)=1/2 := by
    calc
      _ = -(Complex.I*Complex.I)/2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; norm_num
  rw [hi,← smul_add]
  have hh : A+star A+(A-star A)=A+A := by abel
  rw [hh,smul_add,← add_smul]
  norm_num

theorem jordan_add_left (A B T : Op H) : jordan (A+B) T=jordan A T+jordan B T := by
  unfold jordan; noncomm_ring
theorem jordan_smul_left (c : ℂ) (A T : Op H) : jordan (c•A) T=c•jordan A T := by
  simp only [jordan,mul_smul_comm,smul_mul_assoc,smul_sub]
theorem jordan_star_self (A T : Op H) (hA : star A=A) : star (jordan A T)= -jordan A T := by
  unfold jordan
  rw [star_sub,star_mul,star_mul,star_star,hA,neg_sub]
theorem jordan_star_skew (A T : Op H) (hA : star A= -A) : star (jordan A T)=jordan A T := by
  unfold jordan
  rw [star_sub,star_mul,star_mul,star_star,hA]
  noncomm_ring
theorem jordan_decomp (A T : Op H) : jordan A T=jordan (U A) T+Complex.I • jordan (V A) T := by
  calc
    _ = jordan (U A+Complex.I•V A) T := congrArg (fun X=>jordan X T) (decompose A)
    _ = _ := by rw [jordan_add_left,jordan_smul_left]
theorem I_star_neg (K : Op H) (hK : star K= -K) : star (Complex.I • K)=Complex.I • K := by
  rw [star_smul,hK,smul_neg,← neg_smul]
  simp
theorem jordan_parts_of_self (A T S : Op H) (hS : star S=S) (h : jordan A T=S) :
    jordan (U A) T=0 ∧ Complex.I • jordan (V A) T=S := by
  let K := jordan (U A) T
  let L := Complex.I • jordan (V A) T
  have he : K+L=S := (jordan_decomp A T).symm.trans h
  have hK : star K= -K := jordan_star_self _ _ (U_self A)
  have hL : star L=L := I_star_neg _ (jordan_star_self _ _ (V_self A))
  have hs := congrArg star he
  rw [star_add,hK,hL,hS] at hs
  have hkneg : K= -K := add_right_cancel (he.trans hs.symm)
  have hh : K+K=0 := eq_neg_iff_add_eq_zero.mp hkneg
  have hc : (2:ℂ) • K=0 := by rw [two_smul]; exact hh
  have hk : K=0 := (smul_eq_zero.mp hc).resolve_left (by norm_num)
  exact ⟨hk,by simpa [hk] using he⟩
theorem jordan_I_flip (A T : Op H) : jordan (Complex.I • A) T=Complex.I • jordan A T :=
  jordan_smul_left _ _ _
end
end BD
