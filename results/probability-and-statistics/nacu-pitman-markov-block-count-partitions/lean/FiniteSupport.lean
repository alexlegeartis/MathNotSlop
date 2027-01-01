import Paintbox
import Append
import Nonsing
open scoped ENNReal
open MeasureTheory Filter
namespace EPPF

theorem finite_dust (R : PaintLaw) (P : Law) (h : Represents R P) (hs : Single P)
    (M : ℕ) (hM : 2≤M) (hp : Possible R M)
    (hmax : ∀ᵐ s ∂R.μ, ¬capacity s.1 (M+1)) :
    ∀ᵐ s ∂R.μ, s.2=0 ∨ ¬capacity s.1 1 := by
  let A := List.replicate M 1
  let B := M::List.replicate (M-1) 0
  have Al : A.length=M := by simp [A]
  have Bl : B.length=M := by simp [B]; omega
  have An : nonsing A=M := by simp [A,ns_rep]
  have Bn : nonsing B=1 := by simp [B,ns_cons,ns_rep,show 0<M by omega]
  have At : total A=2*M := by simp [A,total,List.sum_replicate]; omega
  have Bt : total B=2*M := by simp [B,total,List.sum_replicate]; omega
  have HA : 0<P.p A := p_pos_of_possible R P h A (by simpa [Al] using hp)
  have HB : 0<P.p B := p_pos_of_possible R P h B (by simpa [Bl] using hp)
  have Az : P.p (A++[1])=0 := by
    apply (p_zero_iff R P h _).mpr
    filter_upwards [hmax] with s hbad
    simp only [Eligible,List.length_append,List.length_singleton,Al,ns_append,An,
      ns_cons,ns_nil,Nat.lt_succ_self,if_true,Nat.add_zero] 
    exact fun H => H.elim hbad (fun H=>hbad H.2)
  have Bz : P.p (B++[1])=0 := by
    have H := app_cross P hs (At.trans Bt.symm) (Al.trans Bl.symm) 1
    rw [Az,zero_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_right HA.ne'
  have H2 : ∀ᵐ s ∂R.μ, ¬ (0<s.2 ∧ capacity s.1 2) := by
    filter_upwards [(p_zero_iff R P h _).mp Bz] with s H
    intro hh
    apply H
    right
    simpa [ns_append,Bn,ns_cons,ns_nil] using hh
  have A0 : P.p (A++[0])=0 := by
    apply (p_zero_iff R P h _).mpr
    filter_upwards [hmax,H2] with s hbad h2
    intro H
    rcases H with H|⟨hd,hcap⟩
    · exact hbad (by simpa [Al] using H)
    · apply h2
      refine ⟨hd,?_⟩
      intro i hi
      apply hcap
      simp [ns_append,An,ns_cons,ns_nil]
      omega
  have B0 : P.p (B++[0])=0 := by
    have H := app_cross P hs (At.trans Bt.symm) (Al.trans Bl.symm) 0
    rw [A0,zero_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_right HA.ne'
  filter_upwards [(p_zero_iff R P h _).mp B0] with s H
  by_cases hd : s.2=0
  · exact Or.inl hd
  · right
    intro hcap
    exact H (Or.inr ⟨pos_iff_ne_zero.mpr hd,by simpa [ns_append,Bn,ns_cons,ns_nil] using hcap⟩)

theorem one_of_not_possible_two (R : PaintLaw) (h : ¬Possible R 2) : OneAtom R := by
  exact not_not.mp h

theorem two_of_possible_two (R : PaintLaw) (P : Law) (h : Represents R P) (hs : Single P)
    (h2 : Possible R 2) (h3 : ¬Possible R 3) : TwoOrDust R := by
  have H : ∀ᵐ s ∂R.μ, ¬ capacity s.1 3 := not_not.mp h3
  have H' := finite_dust R P h hs 2 (by omega) h2 H
  filter_upwards [H,H'] with s hs h' using ⟨hs,h'⟩

end EPPF
