import Jump
import Orient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Finset
open scoped RealInnerProductSpace
namespace Covariogram
noncomputable section
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def forms {d : ℕ} {ι : Type*} (u : ι→E d) : ι→E d→L[ℝ] ℝ := fun i => innerSL ℝ (u i)

@[simp] theorem forms_apply {d : ℕ} {ι : Type*} (u : ι→E d) (i : ι) (x : E d) :
    forms u i x=⟪u i,x⟫ := rfl

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

def Agg (idx : J→ι) (M : J→J→ℝ) (i j : ι) : ℝ :=
  ∑ p, ∑ q, if idx p=i ∧ idx q=j then M p q else 0

theorem agg_weight (idx : J→ι) (M : J→J→ℝ) (f : ι→ι→ℝ) :
    (∑ i, ∑ j,Agg idx M i j*f i j) = ∑ p, ∑ q,M p q*f (idx p) (idx q) := by
  classical
  simp only [Agg,sum_mul]
  calc
    (∑ i, ∑ j, ∑ p, ∑ q, (if idx p=i ∧ idx q=j then M p q else 0)*f i j)
      = ∑ i, ∑ p, ∑ j, ∑ q, (if idx p=i ∧ idx q=j then M p q else 0)*f i j := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
    _ = ∑ p, ∑ i, ∑ j, ∑ q, (if idx p=i ∧ idx q=j then M p q else 0)*f i j := by rw [sum_comm]
    _ = ∑ p, ∑ i, ∑ q, ∑ j, (if idx p=i ∧ idx q=j then M p q else 0)*f i j := by
          apply sum_congr rfl
          intro p _
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
    _ = ∑ p, ∑ q, ∑ i, ∑ j, (if idx p=i ∧ idx q=j then M p q else 0)*f i j := by
          apply sum_congr rfl
          intro p _
          rw [sum_comm]
    _ = ∑ p, ∑ q,M p q*f (idx p) (idx q) := by
          apply sum_congr rfl
          intro p _
          apply sum_congr rfl
          intro q _
          simp only [ite_mul,zero_mul,ite_and]
          simp_rw [eq_comm (a:=idx p),eq_comm (a:=idx q)]
          simp

theorem agg_sym (idx : J→ι) (M : J→J→ℝ) (h : ∀ p q,M p q=M q p) :
    ∀ i j,Agg idx M i j=Agg idx M j i := by
  intro i j
  unfold Agg
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [and_comm (a:=idx q=i),h q p]

theorem agg_ge (idx : J→ι) (M : J→J→ℝ)
    (hn : ∀ p q,p≠q→0≤M p q) (p q : J) (h : idx p≠idx q) :
    M p q ≤ Agg idx M (idx p) (idx q) := by
  let f := fun a b => if idx a=idx p ∧ idx b=idx q then M a b else 0
  have hf (a b : J) : 0≤f a b := by
    unfold f
    split
    · rename_i h'
      exact hn a b (fun e => h (h'.1.symm.trans (congrArg idx e |>.trans h'.2)))
    · exact le_rfl
  have h1 : M p q=f p q := by simp [f]
  rw [h1]
  exact (single_le_sum (f:=f p) (fun b _ => hf p b) (mem_univ q)).trans
    (single_le_sum (f:=fun a => ∑ b,f a b) (fun a _ => sum_nonneg fun b _ => hf a b) (mem_univ p))

theorem agg_trace (idx : J→ι) (M : J→J→ℝ)
    (hz : ∀ p q,p≠q→idx p=idx q→M p q=0) :
    (∑ i,Agg idx M i i)=∑ p,M p p := by
  have h := agg_weight idx M (fun i j=>if i=j then 1 else 0)
  simp_rw [mul_ite,mul_one,mul_zero] at h
  simp only [sum_ite_eq,mem_univ,if_true] at h
  have h' : (∑ p, ∑ q,if idx p=idx q then M p q else 0) = ∑ p,M p p := by
    apply sum_congr rfl
    intro p _
    trans ∑ q, if p=q then M p q else 0
    · apply sum_congr rfl
      intro q _
      by_cases hp : p=q
      · subst q; simp
      · by_cases hi : idx p=idx q
        · simp [hp,hi,hz p q hp hi]
        · simp [hp,hi]
    · simp
  exact h.trans h'

theorem recover_trace {d : ℕ} (u : ι→E d) (hu : ∀ i,‖u i‖=1)
    (D : ι→ι→ℝ) (hquad : ∀ x,absQuad (forms u) D x=0)
    (hoff : ∀ i j,i≠j→D i j=0) : (∑ i,D i i)=0 := by
  have hd (x : E d) : (∑ i,D i i*⟪u i,x⟫^2)=0 := by
    have h := hquad x
    unfold absQuad at h
    have he (i : ι) : (∑ j,D i j*|forms u i x| * |forms u j x|) = D i i*⟪u i,x⟫^2 := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      have hz : (∑ j∈univ.erase i,D i j*|forms u i x| * |forms u j x|)=0 := by
        apply sum_eq_zero
        intro j hj
        simp [hoff i j (mem_erase.mp hj).1.symm]
      rw [hz,zero_add,forms_apply]
      -- Rewrite absolute squares.
      rw [mul_assoc,← pow_two,sq_abs]
    simpa only [he] using h
  have hsum : (∑ k : Fin d, ∑ i,D i i*⟪u i,EuclideanSpace.basisFun (Fin d) ℝ k⟫^2)=0 := by
    simp [hd]
  rw [sum_comm] at hsum
  simp_rw [EuclideanSpace.inner_basisFun_real,← mul_sum,← EuclideanSpace.real_norm_sq_eq,hu,one_pow,mul_one] at hsum
  exact hsum

theorem group_quad {d : ℕ} (u : ι→E d) (idx : J→ι) (s : J→ℝ)
    (hs : ∀ p,s p=1∨s p= -1) (M : J→J→ℝ) (x : E d) :
    absQuad (forms u) (Agg idx M) x=absQuad (forms (fun p=>s p•u (idx p))) M x := by
  unfold absQuad
  simp_rw [mul_assoc]
  rw [agg_weight]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have hx (a : J) : |forms (fun b=>s b•u (idx b)) a x|=|forms u (idx a) x| := by
    rw [forms_apply,forms_apply,real_inner_smul_left,abs_mul]
    rcases hs a with h|h <;> simp [h]
  rw [hx,hx]

/-- Recover the common orientation of the competitor from the grouped
second coefficient, nonnegative ridge weights and translation kernel. -/
theorem orientation {d : ℕ} (u : ι→E d) (hu : ∀ i,‖u i‖=1)
    (pair : PairSeparate (forms u)) (triple : TripleSeparate (forms u))
    (idx : J→ι) (s : J→ℝ) (hs : ∀ p,s p=1∨s p= -1)
    (P : ι→ι→ℝ) (H : J→J→ℝ)
    (hPs : ∀ i j,P i j=P j i) (hHs : ∀ p q,H p q=H q p)
    (hHnon : ∀ p q,p≠q→0≤H p q)
    (hHparallel : ∀ p q,p≠q→idx p=idx q→H p q=0)
    (hPacute : ∀ i j,i≠j→0<P i j→0<⟪u i,u j⟫)
    (hPkernel : ∀ i x, (∑ j,P i j*⟪u j,x⟫)=0)
    (hHkernel : ∀ p x, (∑ q,H p q*⟪s q•u (idx q),x⟫)=0)
    (hquad : ∀ x,absQuad (forms u) P x=absQuad (forms (fun p=>s p•u (idx p))) H x)
    (hconnected : ∀ p q, Relation.ReflTransGen (fun a b=>a≠b ∧ 0<H a b) p q) :
    ∀ p q,s p=s q := by
  let C := Agg idx H
  let D := fun i j=>C i j-P i j
  have hDsym : ∀ i j,D i j=D j i := by
    intro i j
    simp only [D,C,agg_sym idx H hHs i j,hPs i j]
  have hDquad : ∀ x,absQuad (forms u) D x=0 := by
    intro x
    have h := hquad x
    rw [← group_quad u idx s hs H x] at h
    change absQuad (forms u) P x=absQuad (forms u) C x at h
    unfold absQuad at *
    simpa only [D,sub_mul,sum_sub_distrib,h,sub_self]
  have hoffD : ∀ i j,i≠j→D i j=0 := fun i j hij=>recover_offdiag (forms u) D hDsym hDquad pair triple hij
  have hoff : ∀ i j,i≠j→C i j=P i j := fun i j hij=>sub_eq_zero.mp (hoffD i j hij)
  have hTrD := recover_trace u hu D hDquad hoffD
  have hTr : (∑ i,C i i)=∑ i,P i i := by
    simp only [D,sum_sub_distrib] at hTrD
    exact sub_eq_zero.mp hTrD
  let c := fun i j=>⟪u i,u j⟫
  have hcii : ∀ i,c i i=1 := by
    intro i
    simp [c,real_inner_self_eq_norm_sq,hu]
  have hP0 : (∑ i, ∑ j,P i j*c i j)=0 := by
    apply sum_eq_zero
    intro i _
    simpa [c,real_inner_comm (u i)] using hPkernel i (u i)
  have hC0 : (∑ i, ∑ j,C i j*c i j)=0 := by
    have hd : (∑ i, ∑ j,(C i j-P i j)*c i j) = 0 := by
      have hrow (i : ι) : (∑ j,(C i j-P i j)*c i j)=C i i-P i i := by
        rw [← sum_erase_add _ _ (mem_univ i)]
        have hh : (∑ j∈univ.erase i,(C i j-P i j)*c i j)=0 := by
          apply sum_eq_zero
          intro j hj
          simp [hoff i j (mem_erase.mp hj).1.symm]
        rw [hh,zero_add,hcii,mul_one]
      simp_rw [hrow,sum_sub_distrib,hTr,sub_self]
    simpa only [sub_mul,sum_sub_distrib,hP0,sub_zero] using hd
  have hU0 : (∑ p, ∑ q,H p q*c (idx p) (idx q))=0 :=
    (agg_weight idx H c).symm.trans hC0
  have hS0 : (∑ p, ∑ q,H p q*(s p*s q*c (idx p) (idx q)))=0 := by
    apply sum_eq_zero
    intro p _
    have h := hHkernel p (s p•u (idx p))
    apply Eq.trans _ h
    apply sum_congr rfl
    intro q _
    simp only [real_inner_smul_left,real_inner_smul_right,c]
    rw [real_inner_comm (u (idx q)) (u (idx p))]
    ring
  let w := fun p q=>if p=q then 0 else H p q
  have hwn : ∀ p q,0≤w p q := by
    intro p q
    by_cases h:p=q <;> simp [w,h,hHnon]
  have hwc : ∀ p q,0<w p q→0<c (idx p) (idx q) := by
    intro p q h
    have hn : p≠q := by intro e; subst q; simp [w] at h
    have hp : 0<H p q := by simpa [w,hn] using h
    have hi : idx p≠idx q := by intro e; rw [hHparallel p q hn e] at hp; exact (lt_irrefl _ hp)
    apply hPacute _ _ hi
    have hh := agg_ge idx H hHnon p q hi
    change H p q≤C (idx p) (idx q) at hh
    rw [hoff _ _ hi] at hh
    exact hp.trans_le hh
  have hloss : (∑ p, ∑ q,(1-s p*s q)*c (idx p) (idx q)*w p q)=0 := by
    have hrow (p q : J) : (1-s p*s q)*c (idx p) (idx q)*w p q=
        H p q*c (idx p) (idx q)-H p q*(s p*s q*c (idx p) (idx q)) := by
      by_cases hp : p=q
      · subst q
        rcases hs p with h|h <;> simp [w,h] <;> ring
      · simp only [w,if_neg hp]
        ring
    simp_rw [hrow,sum_sub_distrib,hU0,hS0,sub_self]
  have hconn : ∀ p q, Relation.ReflTransGen (fun a b=>0<w a b) p q := by
    intro p q
    induction hconnected p q with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (by simpa only [w,if_neg h.1] using h.2)
  exact fun p q=>traceOrient s hs (fun a b=>c (idx a) (idx b)) w hwn hwc hloss p q (hconn p q)
end
end Covariogram
