import Calc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace BrownVertex
open Set Real MeasureTheory
structure Law where
  w : Pt → Fin 6 → ℝ
  meas : ∀ i, Measurable (fun p => w p i)
  nonneg : ∀ p, hyp (chart p) → ∀ i, 0 ≤ w p i
  norm : ∀ p, hyp (chart p) → ∑ i, w p i = 1
  m1 : ∀ p, hyp (chart p) → w p 0 + w p 1 + w p 2 = 1-U p
  m2 : ∀ p, hyp (chart p) → w p 0 + w p 3 + w p 4 = 1-V p
  m3 : ∀ p, hyp (chart p) → w p 1 + w p 3 + w p 5 = A p
  m4 : ∀ p, hyp (chart p) → w p 2 + w p 4 + w p 5 = B p
  swapX : ∀ p, hyp (chart p) → w (negX p) 3 = w p 1
  swapY : ∀ p, hyp (chart p) → w (negY p) 3 = w p 4
variable (L : Law)
def F (p : Pt) := L.w p 3
def Q (p : Pt) := L.w p 5
noncomputable def defect (p : Pt) := F L p - g p + Q L p/2
namespace Law
lemma complement1 {p : Pt} (hp : hyp (chart p)) :
    F L p + L.w p 4 + Q L p = U p := by
  have H := L.norm p hp
  simp [Fin.sum_univ_succ] at H
  simp only [F,Q]
  linarith [L.m1 p hp]
lemma complement2 {p : Pt} (hp : hyp (chart p)) :
    L.w p 1 + L.w p 2 + Q L p = V p := by
  have H := L.norm p hp
  simp [Fin.sum_univ_succ] at H
  simp only [F,Q]
  linarith [L.m2 p hp]
lemma row {p : Pt} (hp : hyp (chart p)) :
    F L p + L.w p 4 = U p - Q L p := by linarith [L.complement1 hp]
lemma col {p : Pt} (hp : hyp (chart p)) :
    F L p + L.w p 1 = A p - Q L p := by
  simp only [F,Q]; linarith [L.m3 p hp]
lemma sumCross {p : Pt} (hp : hyp (chart p)) :
    L.w p 1 + L.w p 2 + F L p + L.w p 4 = rr p - 2*Q L p := by
  linarith [L.complement1 hp,L.complement2 hp,UV p]
lemma q_bounds {p : Pt} (hp : hyp (chart p)) :
    0 ≤ Q L p ∧ Q L p ≤ U p ∧ Q L p ≤ V p ∧ Q L p ≤ A p ∧ Q L p ≤ B p := by
  have m1 := L.complement1 hp; have m2 := L.complement2 hp
  have m3 := L.m3 p hp; have m4 := L.m4 p hp
  simp only [F,Q] at *
  have n := L.nonneg p hp
  exact ⟨n 5,by linarith [n 3,n 4],by linarith [n 1,n 2],by linarith [n 1,n 3],by linarith [n 2,n 4]⟩
lemma f_bounds {p : Pt} (hp : hyp (chart p)) :
    0 ≤ F L p ∧ F L p ≤ U p ∧ F L p ≤ A p := by
  simp only [F,Q] at *
  have n := L.nonneg p hp
  have m := L.complement1 hp
  simp only [F,Q] at m
  exact ⟨n 3,by linarith [n 4,n 5],by linarith [L.m3 p hp,n 1,n 5]⟩
lemma cap_bounds {p : Pt} (hr : 0 < rr p) (hc : cone p) (ht : rr p ≤ 1) :
    0 ≤ Q L p ∧ Q L p ≤ rr p ∧ 0 ≤ F L p ∧ F L p ≤ rr p ∧ 0 ≤ g p ∧ g p ≤ rr p := by
  have hp := cone_hyp hc ht
  have hU : 0 ≤ U p ∧ U p ≤ rr p := by
    have H := abs_le.mp hc.1
    unfold U; constructor <;> linarith
  have hA : 0 ≤ A p ∧ A p ≤ rr p := by
    have H := abs_le.mp hc.2
    unfold A; constructor <;> linarith
  have qb := L.q_bounds hp
  have fb := L.f_bounds hp
  rw [g_prod hr.ne']
  refine ⟨qb.1,qb.2.1.trans hU.2,fb.1,fb.2.1.trans hU.2,div_nonneg (mul_nonneg hU.1 hA.1) hr.le,?_⟩
  apply (div_le_iff₀ hr).2
  exact (mul_le_mul_of_nonneg_right hU.2 hA.1).trans (mul_le_mul_of_nonneg_left hA.2 hr.le)
lemma defect_bound {p : Pt} (hr : 0 < rr p) (hc : cone p) (ht : rr p ≤ 1) :
    |defect L p| ≤ 3*rr p := by
  obtain ⟨q0,qr,f0,fr,g0,gr⟩ := L.cap_bounds hr hc ht
  unfold defect
  apply abs_le.mpr
  constructor <;> linarith
lemma q_facet {p : Pt} (hc : cone p) (ht : rr p ≤ 1) (hf : facet p) : Q L p = 0 := by
  have hp := cone_hyp hc ht
  obtain ⟨q0,qu,qv,qa,qb⟩ := L.q_bounds hp
  rcases facet_coordinate hf with hu|hv|ha|hb <;> linarith
lemma defect_facet {p : Pt} (hr : 0 < rr p) (hc : cone p) (ht : rr p ≤ 1) (hf : facet p) :
    defect L p = 0 := by
  have hp := cone_hyp hc ht
  have hq := L.q_facet hc ht hf
  obtain ⟨f0,fu,fa⟩ := L.f_bounds hp
  have c1 := L.complement1 hp
  have c2 := L.complement2 hp
  have c3 := L.col hp
  have h4 := L.m4 p hp
  have n := L.nonneg p hp
  have Uv := UV p
  have Ab := AB p
  unfold defect
  rw [g_prod hr.ne',hq]
  rcases facet_coordinate hf with hu|hv|ha|hb
  · have H : F L p = 0 := by linarith
    simp [H,hu]
  · have H : F L p = A p := by linarith [n 1,n 2]
    have K : U p = rr p := by linarith
    rw [H,K]
    field_simp
    <;> ring
  · have H : F L p = 0 := by linarith
    simp [H,ha]
  · have H : F L p = U p := by
      simp only [Q] at hq
      linarith [n 2,n 4,h4]
    have K : A p = rr p := by linarith
    rw [H,K]
    field_simp
    <;> ring
lemma defect_x {p : Pt} (hr : 0 < rr p) (hc : cone p) (ht : rr p ≤ 1) (hx : xx p = 0) :
    defect L p = 0 := by
  have hp := cone_hyp hc ht
  have E : negX p = p := by rcases p with ⟨r,x,y⟩; simp [negX,rr,xx,yy] at hx ⊢; simp [hx]
  have H := L.swapX p hp
  rw [E] at H
  have M := L.col hp
  have J : U p = rr p/2 := by simp [U,hx]
  simp only [defect,F] at *
  rw [g_prod hr.ne',J]
  have K : (rr p/2)*A p/rr p=A p/2 := by field_simp
  rw [K]
  linarith
lemma defect_y {p : Pt} (hr : 0 < rr p) (hc : cone p) (ht : rr p ≤ 1) (hy : yy p = 0) :
    defect L p = 0 := by
  have hp := cone_hyp hc ht
  have E : negY p = p := by rcases p with ⟨r,x,y⟩; simp [negY,rr,xx,yy] at hy ⊢; simp [hy]
  have H := L.swapY p hp
  rw [E] at H
  have M := L.row hp
  have J : A p = rr p/2 := by simp [A,hy]
  simp only [defect,F] at *
  rw [g_prod hr.ne',J]
  have K : U p*(rr p/2)/rr p=U p/2 := by field_simp
  rw [K]
  linarith
end Law
lemma g_meas : Measurable g := by
  unfold g rr xx yy
  fun_prop
lemma h_meas : Measurable h := by
  unfold h
  have E := ((Real.continuous_rpow_const (by norm_num : 0 ≤ (9:ℝ)/4)).comp ctR)
  have J := ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1:ℝ)/4)).comp ctR)
  exact (E.sub ((continuous_const.mul J).mul ((ctX.pow 2).add (ctY.pow 2)))).measurable
lemma defect_meas : Measurable (defect L) := by
  unfold defect F Q
  exact ((L.meas 3).sub g_meas).add ((L.meas 5).div_const 2)
end BrownVertex
