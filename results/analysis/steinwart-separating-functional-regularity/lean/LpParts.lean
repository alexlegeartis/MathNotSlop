import Density
import Mathlib.MeasureTheory.Function.LpOrder

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

theorem test_pairing (P : Duality ν p q) (z : Lp ℝ q ν)
    (s : Set α) (hs : MeasurableSet s) :
    P.iso z (densIndicator ν p s hs) = (ν.real s)⁻¹ * ∫ x, s.indicator z x ∂ν := by
  rw [P.eval, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [densIndicator_ae ν p s hs] with x hx
  rw [hx]
  by_cases hx' : x ∈ s
  · rw [indicator_of_mem hx',indicator_of_mem hx']; ring
  · rw [indicator_of_notMem hx',indicator_of_notMem hx']; ring

/-- All positive bounded-density tests detect the order of the positive parts.
    Taking measurable representatives avoids any hidden choice of measurable support. -/
theorem ae_part_order (P : Duality ν p q) (f g : Lp ℝ q ν)
    (htest : ∀ x ∈ Densities ν p, max (P.iso f x) 0 ≤ max (P.iso g x) 0) :
    ∀ᵐ x ∂ν, max (f x) 0 ≤ max (g x) 0 := by
  classical
  let f' := (Lp.aestronglyMeasurable f).mk f
  let g' := (Lp.aestronglyMeasurable g).mk g
  have hf' : Measurable f' := (Lp.aestronglyMeasurable f).measurable_mk
  have hg' : Measurable g' := (Lp.aestronglyMeasurable g).measurable_mk
  let s := {x | max (g' x) 0 < max (f' x) 0}
  have hs : MeasurableSet s := measurableSet_lt (hg'.max measurable_const) (hf'.max measurable_const)
  have heqf : ⇑f =ᵐ[ν] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
  have heqg : ⇑g =ᵐ[ν] g' := (Lp.aestronglyMeasurable g).ae_eq_mk
  by_cases hμ : ν s = 0
  · have hnot : ∀ᵐ x ∂ν, x ∉ s := by
      rw [ae_iff]
      have he : {x | ¬ x ∉ s} = s := by ext x; simp
      rwa [he]
    filter_upwards [hnot,heqf,heqg] with x hx hfx hgx
    rw [hfx,hgx]
    exact le_of_not_gt hx
  · exfalso
    have hμr : 0 < ν.real s := ENNReal.toReal_pos hμ (measure_ne_top ν s)
    have hfi : Integrable f' ν := (dens_integrable ν q f).congr heqf
    have hgi : Integrable g' ν := (dens_integrable ν q g).congr heqg
    have hprop (x : α) (hx : x ∈ s) : 0 < f' x ∧ g' x < f' x := by
      change max (g' x) 0 < max (f' x) 0 at hx
      have hh : 0 < max (f' x) 0 := (le_max_right _ _).trans_lt hx
      rw [lt_max_iff] at hh
      obtain hfpos | hc := hh
      · rw [max_eq_left hfpos.le] at hx
        exact ⟨hfpos,(le_max_left _ _).trans_lt hx⟩
      · exact (lt_irrefl _ hc).elim
    have integral_pos_on (w : α → ℝ) (hw : Integrable w ν)
        (hp : ∀ x ∈ s, 0 < w x) : 0 < ∫ x, s.indicator w x ∂ν := by
      apply (integral_pos_iff_support_of_nonneg (fun x => indicator_nonneg (fun y hy => (hp y hy).le) x)
        (hw.indicator hs)).2
      have hsub : s ⊆ Function.support (s.indicator w) := by
        intro x hx
        rw [Function.mem_support, indicator_of_mem hx]
        exact (hp x hx).ne'
      exact (pos_iff_ne_zero.mpr hμ).trans_le (measure_mono hsub)
    have hposf := integral_pos_on f' hfi (fun x hx => (hprop x hx).1)
    have hdiff := integral_pos_on (f'-g') (hfi.sub hgi) (fun x hx => sub_pos.mpr (hprop x hx).2)
    have he : s.indicator (f'-g') = s.indicator f' - s.indicator g' := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he] at hdiff
    change 0 < ∫ x, s.indicator f' x - s.indicator g' x ∂ν at hdiff
    rw [integral_sub (hfi.indicator hs) (hgi.indicator hs)] at hdiff
    have htest' := htest (densIndicator ν p s hs) (densIndicator_mem ν p s hs hμ)
    rw [test_pairing ν p q P f s hs, test_pairing ν p q P g s hs] at htest'
    have hif : (∫ x, s.indicator f x ∂ν) = ∫ x, s.indicator f' x ∂ν := by
      apply integral_congr_ae
      filter_upwards [heqf] with x hx
      by_cases hx' : x ∈ s <;> simp [hx',hx]
    have hig : (∫ x, s.indicator g x ∂ν) = ∫ x, s.indicator g' x ∂ν := by
      apply integral_congr_ae
      filter_upwards [heqg] with x hx
      by_cases hx' : x ∈ s <;> simp [hx',hx]
    rw [hif,hig] at htest'
    have hpos : 0 < (ν.real s)⁻¹ * (∫ x, s.indicator f' x ∂ν) :=
      mul_pos (inv_pos.mpr hμr) hposf
    have hsm : (ν.real s)⁻¹ * (∫ x, s.indicator g' x ∂ν) <
        (ν.real s)⁻¹ * (∫ x, s.indicator f' x ∂ν) :=
      mul_lt_mul_of_pos_left (sub_pos.mp hdiff) (inv_pos.mpr hμr)
    rw [max_eq_left hpos.le] at htest'
    exact (not_le_of_gt (max_lt hsm hpos)) htest'

def part (z : Lp ℝ q ν) : Lp ℝ q ν := z ⊔ 0

theorem part_ae (z : Lp ℝ q ν) :
    ⇑(part ν q z) =ᵐ[ν] fun x => max (z x) 0 := by
  filter_upwards [Lp.coeFn_sup z (0 : Lp ℝ q ν), Lp.coeFn_zero ℝ q ν] with x hx hz
  change (part ν q z) x = max (z x) 0
  change (part ν q z) x = _ at hx
  rw [hx]
  change max (z x) ((0 : Lp ℝ q ν) x) = max (z x) 0
  rw [hz]; rfl

theorem part_order (P : Duality ν p q) (f g : Lp ℝ q ν)
    (htest : ∀ x ∈ Densities ν p, max (P.iso f x) 0 ≤ max (P.iso g x) 0) :
    part ν q f ≤ part ν q g := by
  apply (Lp.coeFn_le _ _).1
  filter_upwards [ae_part_order ν p q P f g htest, part_ae ν q f, part_ae ν q g] with x hx hf hg
  rw [hf,hg]
  exact hx

namespace Family
variable (D : Family (Lp ℝ p ν)) (P : Duality ν p q) (m aplus : Lp ℝ p ν)
variable (hB : D.B = Densities ν p)
variable (hm : m ∈ D.B) (hp : aplus ∈ D.B)
variable (hlo : ∀ r ∈ D.J, D.G m < r) (hhi : ∀ r ∈ D.J, r < D.G aplus)

def k (r : ℝ) : Lp ℝ q ν := P.iso.symm (D.K m r)
def ell (r : ℝ) : Lp ℝ q ν := P.iso.symm (D.L aplus r)

def Pos (r : ℝ) := part ν q (k ν p q D P m r)
def Neg (r : ℝ) := part ν q (-ell ν p q D P aplus r)

include hB hm hlo in
theorem Pos_anti : AntitoneOn (Pos ν p q D P m) D.J := by
  intro r hr s hs hrs
  unfold Pos
  apply part_order ν p q P
  intro x hx
  rw [← hB] at hx
  simpa [k] using (D.K_part m hm hlo x hx).2 hr hs hrs

include hB hp hhi in
theorem Neg_mono : MonotoneOn (Neg ν p q D P aplus) D.J := by
  intro r hr s hs hrs
  unfold Neg
  apply part_order ν p q P
  intro x hx
  rw [← hB] at hx
  simpa [ell] using (D.L_part aplus hp hhi x hx).2 hr hs hrs

include hm hp hlo hhi in
theorem k_split (r : ℝ) (hr : r ∈ D.J) :
    k ν p q D P m r =
      Pos ν p q D P m r - D.gamma m aplus r • Neg ν p q D P aplus r := by
  have hk : D.K m r = D.gamma m aplus r • D.L aplus r := by
    ext x; exact D.K_eq m aplus hm hp hlo hhi r hr x
  have hk' : k ν p q D P m r = D.gamma m aplus r • ell ν p q D P aplus r := by
    unfold k ell
    rw [hk,map_smul]
  apply Lp.ext
  filter_upwards [part_ae ν q (k ν p q D P m r),
    part_ae ν q (-ell ν p q D P aplus r), Lp.coeFn_neg (ell ν p q D P aplus r),
    Lp.coeFn_sub (Pos ν p q D P m r) (D.gamma m aplus r • Neg ν p q D P aplus r),
    Lp.coeFn_smul (D.gamma m aplus r) (Neg ν p q D P aplus r),
    Lp.coeFn_smul (D.gamma m aplus r) (ell ν p q D P aplus r)] with x hkpos hln hneg hsub hsm hsml
  have hval : k ν p q D P m r x = D.gamma m aplus r * ell ν p q D P aplus r x := by
    conv_lhs => rw [hk']
    exact hsml
  have hg := D.gamma_pos m aplus hm hp hlo hhi r hr
  rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,smul_eq_mul]
  change Pos ν p q D P m r x = _ at hkpos
  change Neg ν p q D P aplus r x = _ at hln
  rw [hkpos,hln,hneg]
  change _ = max (k ν p q D P m r x) 0 - D.gamma m aplus r * max (-ell ν p q D P aplus r x) 0
  by_cases hx : 0 ≤ ell ν p q D P aplus r x
  · rw [hval,max_eq_left (mul_nonneg hg.le hx),max_eq_right (neg_nonpos.mpr hx)]
    ring
  · have hh := le_of_not_ge hx
    rw [hval,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hg.le hh),max_eq_left (neg_nonneg.mpr hh)]
    ring

end Family
end
end Steinwart
