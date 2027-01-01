import Compare
import Moments
open MeasureTheory Set
noncomputable section
namespace Maxima

theorem down_diff {m : ℕ} (hm : 1 ≤ m) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {l u A : ℝ} (hl : 0 ≤ l)
    (h : ∀ t ∈ Icc (0:ℝ) A, l ≤ g t ∧ g t ≤ f t ∧ f t ≤ u)
    (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hb : ((m+r:ℕ):ℝ)*z ≤ A) :
    l^(m+r-1)*sumCoord m (fun t => f t-g t) r z ≤ down m f r z-down m g r z ∧
    down m f r z-down m g r z ≤ u^(m+r-1)*sumCoord m (fun t => f t-g t) r z := by
  induction r generalizing z with
  | zero =>
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    simp only [Nat.add_zero] at hb ⊢
    exact cube_diff hf hg hm hl h hz (by nlinarith)
  | succ r ih =>
    let d := m+r+1
    have e : m+(r+1)-1=m+r := by omega
    have e' : m+r-1+1=m+r := by omega
    have c_f : Continuous (fun v : ℝ => f ((d:ℝ)*z*v)*down m f r (z*(1-v))) :=
      (hf.comp ((continuous_const.mul continuous_const).mul continuous_id)).mul
      ((down_cont m r hf).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have c_g : Continuous (fun v : ℝ => g ((d:ℝ)*z*v)*down m g r (z*(1-v))) :=
      (hg.comp ((continuous_const.mul continuous_const).mul continuous_id)).mul
      ((down_cont m r hg).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have c_S : Continuous (fun v : ℝ => (f ((d:ℝ)*z*v)-g ((d:ℝ)*z*v))+
          sumCoord m (fun t => f t-g t) r (z*(1-v))) :=
      ((hf.sub hg).comp ((continuous_const.mul continuous_const).mul continuous_id)).add
        ((sum_cont m r (hf.sub hg)).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    simp only [e, down, sumCoord]
    rw [← mix_sub d (f := fun v => f ((d:ℝ)*z*v)*down m f r (z*(1-v)))
        (g := fun v => g ((d:ℝ)*z*v)*down m g r (z*(1-v))) c_f c_g,
        ← mix_mul, ← mix_mul]
    have hpoint (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
        l^(m+r)*((f ((d:ℝ)*z*v)-g ((d:ℝ)*z*v))+
            sumCoord m (fun t=>f t-g t) r (z*(1-v))) ≤
          f ((d:ℝ)*z*v)*down m f r (z*(1-v)) -
            g ((d:ℝ)*z*v)*down m g r (z*(1-v)) ∧
        f ((d:ℝ)*z*v)*down m f r (z*(1-v)) -
            g ((d:ℝ)*z*v)*down m g r (z*(1-v)) ≤
          u^(m+r)*((f ((d:ℝ)*z*v)-g ((d:ℝ)*z*v))+
            sumCoord m (fun t=>f t-g t) r (z*(1-v))) := by
      have ha := h _ (new_arg (m:=m) (r:=r) hz hb hv)
      have hp := prev_arg (m:=m) (r:=r) hz hb hv
      have hh := ih hp.1 hp.2
      have bf := down_box hf hm hl (fun t ht => ⟨(h t ht).1.trans (h t ht).2.1, (h t ht).2.2⟩) r hp.1 hp.2
      have sn := sum_nonneg hm (hf.sub hg) (fun t ht => sub_nonneg.mpr (h t ht).2.1) r hp.1 hp.2
      let F := f ((d:ℝ)*z*v)
      let G := g ((d:ℝ)*z*v)
      let P := down m f r (z*(1-v))
      let Q := down m g r (z*(1-v))
      let S := sumCoord m (fun t=>f t-g t) r (z*(1-v))
      change l ≤ G ∧ G ≤ F ∧ F ≤ u at ha
      change l^(m+r) ≤ P ∧ P ≤ u^(m+r) at bf
      change l^(m+r-1)*S ≤ P-Q ∧ P-Q ≤ u^(m+r-1)*S at hh
      change 0 ≤ S at sn
      change l^(m+r)*((F-G)+S) ≤ F*P-G*Q ∧ F*P-G*Q ≤ u^(m+r)*((F-G)+S)
      have hdif : 0 ≤ F-G := sub_nonneg.mpr ha.2.1
      have ha1 := mul_le_mul_of_nonneg_left bf.1 hdif
      have ha2 := mul_le_mul_of_nonneg_left bf.2 hdif
      have hG : 0 ≤ G := hl.trans ha.1
      have hU : 0 ≤ u := hG.trans (ha.2.1.trans ha.2.2)
      have hnn : 0 ≤ l^(m+r-1)*S := mul_nonneg (pow_nonneg hl _) sn
      have hb1 := mul_le_mul ha.1 hh.1 hnn hG
      have hb2 := mul_le_mul (ha.2.1.trans ha.2.2) hh.2 (hnn.trans hh.1) hU
      rw [show l * (l^(m+r-1)*S) = l^(m+r)*S by
        (conv_rhs => rw [← e', pow_succ])
        ring] at hb1
      rw [show u * (u^(m+r-1)*S) = u^(m+r)*S by
        (conv_rhs => rw [← e', pow_succ])
        ring] at hb2
      constructor <;> nlinarith
    constructor
    · exact mix_mono (continuous_const.mul c_S) (c_f.sub c_g) (fun v hv => (hpoint v hv).1)
    · exact mix_mono (c_f.sub c_g) (continuous_const.mul c_S) (fun v hv => (hpoint v hv).2)

end Maxima
