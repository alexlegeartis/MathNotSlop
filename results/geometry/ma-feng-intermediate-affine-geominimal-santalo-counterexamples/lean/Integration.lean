import Jet
import Mathlib.MeasureTheory.Integral.IntegrableOn
noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators

variable {X : Type*} [MeasurableSpace X]
def E (μ : Measure X) (f : X→ℝ) : ℝ := ∫ x, f x ∂μ

theorem NB.lift_bound {f : X→ℝ} (h : NB (liftF f)) :
    ∃ M : ℝ, 0≤M ∧ ∀ x, |f x|≤M := by
  obtain ⟨M,hM,δ,hδ,hh⟩:=h
  exact ⟨M,hM,hh (δ/2) (by linarith) (by linarith)⟩

theorem NB.integrable_lift (μ : Measure X) [IsFiniteMeasure μ] {f : X→ℝ}
    (h : NB (liftF f)) (hm : Measurable f) : Integrable f μ := by
  obtain ⟨M,hM,hb⟩ := h.lift_bound
  exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))

theorem Jet.integral (μ : Measure X) [IsProbabilityMeasure μ] {F : ℝ→X→ℝ} {a b c : X→ℝ}
    (h : Jet F a b c) (hF : ∀ e, Measurable (F e))
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    SJ (fun e => E μ (F e)) (E μ a) (E μ b) (E μ c) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem
  obtain ⟨M,hM,η,hη,hbR⟩:=hR
  let S : ℝ→Unit→ℝ:=fun e _ => E μ (R e)
  have hS : NB S := by
    refine ⟨M,hM,η,hη,?_⟩
    intro e he hes u
    have hh := norm_integral_le_of_norm_le_const (μ := μ) (f := R e) (C := M)
      (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hbR e he hes x))
    simpa [S,E,Real.norm_eq_abs] using hh
  refine ⟨NB.const _,NB.const _,NB.const _,S,hS,min δ η,lt_min hδ hη,?_⟩
  intro e he hsmall u
  have haI := h.ba.integrable_lift μ ha
  have hbI := h.bb.integrable_lift μ hb
  have hcI := h.bc.integrable_lift μ hc
  have hRmeas : Measurable (R e) := by
    have hh : R e = fun x => (F e x -(a x+e*b x+e^2*c x))/e^3 := by
      funext x
      rw [hr e he (lt_min_iff.mp hsmall).1 x]
      field_simp
      <;> ring
    rw [hh]
    fun_prop
  have hRI : Integrable (R e) μ := Integrable.of_bound hRmeas.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbR e he (lt_min_iff.mp hsmall).2 x)
  change E μ (F e) = E μ a+e*E μ b+e^2*E μ c+e^3*E μ (R e)
  unfold E
  have hrep : F e = fun x => a x+e*b x+e^2*c x+e^3*R e x := funext (hr e he (lt_min_iff.mp hsmall).1)
  rw [hrep]
  change (∫ x, a x+e*b x+e^2*c x+e^3*R e x ∂μ)=_
  rw [integral_add (f:=fun x=>a x+e*b x+e^2*c x) (g:=fun x=>e^3*R e x)
    ((haI.add (hbI.const_mul e)).add (hcI.const_mul (e^2))) (hRI.const_mul (e^3)),
    integral_add (f:=fun x=>a x+e*b x) (g:=fun x=>e^2*c x)
      (haI.add (hbI.const_mul e)) (hcI.const_mul (e^2)),
    integral_add (f:=a) (g:=fun x=>e*b x) haI (hbI.const_mul e)]
  simp only [integral_const_mul]

theorem E_const (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) : E μ (fun _=>c)=c := by
  simp [E, integral_const,measureReal_def]
theorem E_add (μ : Measure X) {f g : X→ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    E μ (f+g)=E μ f+E μ g := integral_add hf hg
theorem E_sub (μ : Measure X) {f g : X→ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    E μ (f-g)=E μ f-E μ g := integral_sub hf hg
theorem E_smul (μ : Measure X) (c : ℝ) (f : X→ℝ) :
    E μ (fun x=>c*f x)=c*E μ f := integral_const_mul c f

theorem SJ.const (v : ℝ) : SJ (fun _=>v) v 0 0 := Jet.const v
theorem SJ.add {F G : ℝ→ℝ} {a b c d f g : ℝ} (hF : SJ F a b c) (hG : SJ G d f g) :
    SJ (F+G) (a+d) (b+f) (c+g) := Jet.add hF hG
theorem SJ.sub {F G : ℝ→ℝ} {a b c d f g : ℝ} (hF : SJ F a b c) (hG : SJ G d f g) :
    SJ (F-G) (a-d) (b-f) (c-g) := Jet.sub hF hG
theorem SJ.mul {F G : ℝ→ℝ} {a b c d f g : ℝ} (hF : SJ F a b c) (hG : SJ G d f g) :
    SJ (F*G) (a*d) (a*f+b*d) (a*g+b*f+c*d) := Jet.mul hF hG
theorem SJ.rpow (tr : TaylorRpow) {F : ℝ→ℝ} {b c : ℝ} (hF : SJ F 1 b c) (p : ℝ) :
    SJ (fun e=>F e ^ p) 1 (p*b) (p*c+(p*(p-1)/2)*b^2) := Jet.rpow tr hF p
theorem SJ.pow_zero_linear {F : ℝ→ℝ} {c : ℝ} (hF : SJ F 1 0 c) (n : ℕ) :
    SJ (fun e=>F e ^ n) 1 0 ((n:ℝ)*c) := by
  induction n with
  | zero => simpa using SJ.const 1
  | succ n ih =>
    have hh:=ih.mul hF
    convert hh using 1
    · funext e; simp [pow_succ]
    · ring
    · ring
    · push_cast; ring

#print axioms MF.Jet.integral
#print axioms MF.SJ.pow_zero_linear
