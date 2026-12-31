import Arithmetic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial
namespace Chatelet
universe u
variable {K:Type u} [Field K]

def quad (b:K):K[X]:=X^2-C b
def slicePoly (a b c:K):K[X]:=C c*(quad b*quad (a*b))
def reverseQuad (b:K):K[X]:=1-C b*X^2
def reversePoly (a b c:K):K[X]:=C c*(reverseQuad b*reverseQuad (a*b))

lemma quad_monic (b:K):(quad b).Monic:=monic_X_pow_sub_C b (by decide:2≠0)
lemma quad_deg (b:K):(quad b).natDegree=2:=natDegree_X_pow_sub_C
lemma quad_nz (b:K):quad b≠0:=(quad_monic b).ne_zero

lemma dual_quad_coprime {b d:K} (h:b≠d):IsCoprime (quad b) (quad d):=by
  have hd:d-b≠0:=sub_ne_zero.mpr h.symm
  refine ⟨C (d-b)⁻¹,-C (d-b)⁻¹,?_⟩
  calc
    _ = C (d-b)⁻¹*(quad b-quad d):=by ring
    _ = C (d-b)⁻¹*C (d-b):=by congr 1; simp [quad,map_sub]
    _ = 1 := by rw [←C_mul,inv_mul_cancel₀ hd,C_1]

lemma slice_deg (a b:K) {c:K} (hc:c≠0):(slicePoly a b c).natDegree=4:=by
  unfold slicePoly
  rw [natDegree_C_mul_of_isUnit hc.isUnit,natDegree_mul (quad_nz b) (quad_nz (a*b)),
    quad_deg,quad_deg]

lemma slice_leading (a b c:K):(slicePoly a b c).leadingCoeff=c:=by
  unfold slicePoly
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,(quad_monic b).leadingCoeff,
      (quad_monic (a*b)).leadingCoeff]
  ring

lemma slice_eval (a b c x:K):(slicePoly a b c).eval x=c*((x^2-b)*(x^2-a*b)):=by
  simp [slicePoly,quad]

lemma reverse_eval (a b c x:K):(reversePoly a b c).eval x=c*((1-b*x^2)*(1-a*b*x^2)):=by
  simp [reversePoly,reverseQuad]

lemma slice_map {L:Type*} [Field L] (f:K→+*L) (a b c:K):
    (slicePoly a b c).map f=slicePoly (f a) (f b) (f c):=by
  simp [slicePoly,quad]

lemma reverse_map {L:Type*} [Field L] (f:K→+*L) (a b c:K):
    (reversePoly a b c).map f=reversePoly (f a) (f b) (f c):=by
  simp [reversePoly,reverseQuad]

lemma square_one : Square (1:K):=⟨1,by ring⟩
lemma ind_a_ne_one {a b:K} (hi:IndependentClasses a b):a≠1:=by
  intro h; apply hi.2.2.1; rw [h]; exact square_one
lemma ind_b_ne_ab {a b:K} (hi:IndependentClasses a b):b≠a*b:=by
  intro h
  have he:a=1:=by apply mul_right_cancel₀ hi.2.1; simpa using h.symm
  exact ind_a_ne_one hi he

lemma quad_sep [CharZero K] {d:K} (hd:d≠0):(quad d).Separable:=
  separable_X_pow_sub_C d (by norm_num : (2:K)≠0) hd

lemma quad_product_sep [CharZero K] {b d:K} (hb:b≠0) (hd:d≠0) (hbd:b≠d):
    (quad b*quad d).Separable:=
  (quad_sep hb).mul (quad_sep hd) (dual_quad_coprime hbd)

lemma scale_sep [CharZero K] {P:K[X]} (hP:P.Separable) {c:K} (hc:c≠0):
    (C c*P).Separable:=by
  rw [mul_comm]
  exact hP.mul_unit (hc.isUnit.map C)

lemma slice_sep [CharZero K] {a b c:K} (hi:IndependentClasses a b) (hc:c≠0):
    (slicePoly a b c).Separable:=
  scale_sep (quad_product_sep hi.2.1 (mul_ne_zero hi.1 hi.2.1) (ind_b_ne_ab hi)) hc

lemma reverse_quad_eq {d:K} (hd:d≠0):reverseQuad d=C (-d)*quad d⁻¹:=by
  unfold reverseQuad quad
  rw [mul_sub,←C_mul]
  have h : -d*d⁻¹= -1:=by rw [neg_mul,mul_inv_cancel₀ hd]
  rw [h]; simp
  ring

lemma reverse_poly_eq {a b c:K} (ha:a≠0) (hb:b≠0):
    reversePoly a b c=C (c*b*(a*b))*(quad b⁻¹*quad (a*b)⁻¹):=by
  unfold reversePoly
  rw [reverse_quad_eq hb,reverse_quad_eq (mul_ne_zero ha hb)]
  calc
    _= (C c*C (-b)*C (-(a*b)))*(quad b⁻¹*quad (a*b)⁻¹):=by ring
    _=_:=by rw [←C_mul,←C_mul]; congr 1; ring

lemma reverse_sep [CharZero K] {a b c:K} (hi:IndependentClasses a b) (hc:c≠0):
    (reversePoly a b c).Separable:=by
  rw [reverse_poly_eq hi.1 hi.2.1]
  apply scale_sep (quad_product_sep (inv_ne_zero hi.2.1) (inv_ne_zero (mul_ne_zero hi.1 hi.2.1)) ?_)
    (mul_ne_zero (mul_ne_zero hc hi.2.1) (mul_ne_zero hi.1 hi.2.1))
  intro h
  exact ind_b_ne_ab hi (inv_injective h)

lemma separable_root_simple {P:K[X]} (hP:P.Separable) {x:K} (hx:P.eval x=0):
    P.derivative.eval x≠0:=by
  obtain ⟨f,g,h⟩:=(separable_def' P).mp hP
  have he:=congrArg (fun p:K[X]=>p.eval x) h
  intro hd
  simp [hx,hd] at he

/-- Exact homogenization transition on the overlap x ≠ 0. -/
lemma overlap_eval (a b c:K) {x:K} (hx:x≠0):
    (reversePoly a b c).eval x⁻¹=(x⁻¹)^4*(slicePoly a b c).eval x:=by
  rw [reverse_eval,slice_eval]
  field_simp [hx]

lemma reverse_at_zero (a b c:K):(reversePoly a b c).eval 0=c:=by rw [reverse_eval]; ring

#print axioms slice_deg
#print axioms slice_sep
#print axioms reverse_sep
#print axioms overlap_eval
end Chatelet
