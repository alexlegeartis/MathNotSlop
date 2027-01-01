import Expr
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.UniqueFactorization
open MvPolynomial Finset Set
open scoped BigOperators Classical
namespace GS
noncomputable section
variable {σ : Type*}

def radial (w : σ→ℝ) : MvPolynomial σ ℝ→+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.C (w i)*Polynomial.X)
@[simp] lemma radial_C (w : σ→ℝ) (c : ℝ) : radial w (C c)=Polynomial.C c := by simp [radial]
@[simp] lemma radial_X (w : σ→ℝ) (i : σ) : radial w (X i)=Polynomial.C (w i)*Polynomial.X := by simp [radial]
lemma radial_eval (w : σ→ℝ) (t : ℝ) (p : MvPolynomial σ ℝ) :
    (radial w p).eval t=Expr.atRad w t p := by
  let L := (Polynomial.evalRingHom t).comp (radial w)
  have H : L=MvPolynomial.eval (fun i=>t*w i) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [L]
    · intro i; rw [MvPolynomial.eval_X]; change (radial w (X i)).eval t=t*w i; rw [radial_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_comm]
  exact DFunLike.congr_fun H p

namespace Expr
def deriv (p : MvPolynomial σ ℝ) (w : σ→ℝ) (t : ℝ) :=
  (Polynomial.derivative (radial w p)).eval t
@[simp] lemma deriv_C (c : ℝ) (w : σ→ℝ) (t : ℝ) : deriv (C c) w t=0 := by simp [deriv]
@[simp] lemma deriv_one (w : σ→ℝ) (t : ℝ) : deriv (1:MvPolynomial σ ℝ) w t=0 := by simp [deriv]
@[simp] lemma deriv_X (i : σ) (w : σ→ℝ) (t : ℝ) : deriv (X i) w t=w i := by
  simp [deriv,Polynomial.derivative_mul]
@[simp] lemma deriv_add (p q : MvPolynomial σ ℝ) (w : σ→ℝ) (t : ℝ) :
    deriv (p+q) w t=deriv p w t+deriv q w t := by simp [deriv]
@[simp] lemma deriv_sub (p q : MvPolynomial σ ℝ) (w : σ→ℝ) (t : ℝ) :
    deriv (p-q) w t=deriv p w t-deriv q w t := by simp [deriv]
@[simp] lemma deriv_mul (p q : MvPolynomial σ ℝ) (w : σ→ℝ) (t : ℝ) :
    deriv (p*q) w t=deriv p w t*atRad w t q+atRad w t p*deriv q w t := by
  simp [deriv,Polynomial.derivative_mul,radial_eval]

def jet (e : Expr σ) (w : σ→ℝ) (t : ℝ) : ℝ :=
  deriv e.num w t*e.D w t-e.N w t*deriv e.den w t
@[simp] lemma jet_const (c : ℝ) (hc : 0<c) (w : σ→ℝ) (t : ℝ) :
    (const c hc : Expr σ).jet w t=0 := by simp [jet]
@[simp] lemma jet_var (i : σ) (w : σ→ℝ) (t : ℝ) :
    (var i).jet w t=w i := by simp [jet]
@[simp] lemma jet_add (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (add e f).jet w t=e.jet w t*(f.D w t)^2+f.jet w t*(e.D w t)^2 := by
  simp only [jet,num_add,den_add,deriv_add,deriv_mul,N,D,atRad,map_mul,map_add]
  ring
@[simp] lemma jet_mul (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (mul e f).jet w t=e.jet w t*f.N w t*f.D w t+f.jet w t*e.N w t*e.D w t := by
  simp only [jet,num_mul,den_mul,deriv_mul,N,D,atRad,map_mul]
  ring
@[simp] lemma jet_star (e : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (star e).jet w t=e.jet w t := by
  simp only [jet,num_star,den_star,deriv_sub,N_star,D_star]
  ring

def HasVar : Expr σ→Prop
  | const _ _ => False
  | var _ => True
  | add e f => HasVar e ∨ HasVar f
  | mul e f => HasVar e ∨ HasVar f
  | star e => HasVar e

lemma origin_pos_of_noVar (e : Expr σ) (he : e.Proper) (hv : ¬e.HasVar) (w : σ→ℝ) :
    0<e.N w 0 := by
  induction e with
  | const c hc=>simpa using hc
  | var i=>exact (hv trivial).elim
  | add e f hie hif=>
    obtain ⟨hE,hF⟩:=he
    have H:=not_or.mp hv
    rw [N_add]
    exact add_pos (mul_pos (hie hE H.1) (origin_good f hF w).1.dpos)
      (mul_pos (hif hF H.2) (origin_good e hE w).1.dpos)
  | mul e f hie hif=>
    obtain ⟨hE,hF⟩:=he
    have H:=not_or.mp hv
    rw [N_mul]; exact mul_pos (hie hE H.1) (hif hF H.2)
  | star e hie=>rw [N_star]; exact (origin_good e he.1 w).1.dpos

lemma var_of_origin_zero (e : Expr σ) (he : e.Proper) (hz : e.origin=0) (w : σ→ℝ) :
    e.HasVar := by
  by_contra hv
  have H:=origin_pos_of_noVar e he hv w
  rw [N_zero,hz] at H
  exact (lt_irrefl _ H)

lemma jet_positive (e : Expr σ) (w : σ→ℝ) (hw : ∀ i,0<w i) (t:ℝ) (ht:0<t)
    (h : e.Good w t) : 0≤e.jet w t ∧ (e.HasVar→0<e.jet w t) := by
  induction e with
  | const c hc=>simp [HasVar]
  | var i=>simpa [HasVar] using And.intro (hw i).le (hw i)
  | add e f he hf=>
    obtain ⟨hE,hF⟩:=(good_add_iff _ _ _ _).mp h
    obtain ⟨H1,H2⟩:=he hE
    obtain ⟨J1,J2⟩:=hf hF
    rw [jet_add]
    have hdp:0<f.D w t^2:=pow_pos hF.dpos _
    have hdq:0<e.D w t^2:=pow_pos hE.dpos _
    have hp:=mul_nonneg H1 hdp.le
    have hq:=mul_nonneg J1 hdq.le
    refine ⟨add_nonneg hp hq,?_⟩
    intro hv
    rcases hv with hv|hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (H2 hv) hdp) hq
    · exact add_pos_of_nonneg_of_pos hp (mul_pos (J2 hv) hdq)
  | mul e f he hf=>
    obtain ⟨hE,hF⟩:=(good_mul_iff _ _ _ _).mp h
    obtain ⟨H1,H2⟩:=he hE
    obtain ⟨J1,J2⟩:=hf hF
    rw [jet_mul]
    have hnp:=num_pos ht hw hE
    have hnq:=num_pos ht hw hF
    have hp:=mul_nonneg (mul_nonneg H1 hnq.le) hF.dpos.le
    have hq:=mul_nonneg (mul_nonneg J1 hnp.le) hE.dpos.le
    refine ⟨add_nonneg hp hq,?_⟩
    intro hv
    rcases hv with hv|hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (H2 hv) hnq) hF.dpos) hq
    · exact add_pos_of_nonneg_of_pos hp (mul_pos (mul_pos (J2 hv) hnp) hE.dpos)
  | star e he=>
    rw [jet_star]
    exact he ((good_star_iff _ _ _).mp h).1

lemma simple_star (e : Expr σ) (he : e.Proper) (hz : e.origin=0)
    (w : σ→ℝ) (hw : ∀ i,0<w i) (R:ℝ) (hR:0<R)
    (hG:e.Good w R) (hEq:e.N w R=e.D w R) :
    deriv (e.den-e.num) w R<0 := by
  have hp := (jet_positive e w hw R hR hG).2 (var_of_origin_zero e he hz w)
  rw [jet,hEq,mul_comm (e.D w R),←sub_mul] at hp
  have H : 0<deriv e.num w R-deriv e.den w R := pos_of_mul_pos_left hp hG.dpos.le
  rw [deriv_sub]; linarith

lemma zero_jet_of_square {p : MvPolynomial σ ℝ} (w : σ→ℝ) (R:ℝ)
    (h : (Polynomial.X-Polynomial.C R)^2 ∣ radial w p) :
    atRad w R p=0 ∧ deriv p w R=0 := by
  obtain ⟨q,hq⟩:=h
  constructor
  · rw [←radial_eval,hq]
    simp
  · unfold deriv
    rw [hq,Polynomial.derivative_mul,pow_two,Polynomial.derivative_mul]
    simp

lemma find_star (e : Expr σ) (he:e.Proper) {q : MvPolynomial σ ℝ} (hq:Prime q)
    (hd:q∣e.den) :
    ∃ z : Expr σ,z.Proper ∧ z.origin=0 ∧ q∣z.den-z.num ∧
      ∀ (w:σ→ℝ) t,e.Good w t→(star z).Good w t := by
  induction e with
  | const c hc=>
    exact (hq.not_unit (isUnit_iff_dvd_one.mpr (by simpa using hd))).elim
  | var i=>exact (hq.not_unit (isUnit_iff_dvd_one.mpr (by simpa using hd))).elim
  | add e f hie hif=>
    rw [den_add] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · obtain ⟨z,hz,h0,hq,H⟩:=hie he.1 hd
      exact ⟨z,hz,h0,hq,fun w t h=>H w t ((good_add_iff _ _ _ _).mp h).1⟩
    · obtain ⟨z,hz,h0,hq,H⟩:=hif he.2 hd
      exact ⟨z,hz,h0,hq,fun w t h=>H w t ((good_add_iff _ _ _ _).mp h).2⟩
  | mul e f hie hif=>
    rw [den_mul] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · obtain ⟨z,hz,h0,hq,H⟩:=hie he.1 hd
      exact ⟨z,hz,h0,hq,fun w t h=>H w t ((good_mul_iff _ _ _ _).mp h).1⟩
    · obtain ⟨z,hz,h0,hq,H⟩:=hif he.2 hd
      exact ⟨z,hz,h0,hq,fun w t h=>H w t ((good_mul_iff _ _ _ _).mp h).2⟩
  | star e hie=>exact ⟨e,he.1,he.2,by simpa using hd,fun _ _ h=>h⟩
#print axioms simple_star
#print axioms find_star
end Expr
end
end GS
