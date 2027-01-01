import Beta
import Locality
open MeasureTheory Set
noncomputable section
namespace Maxima

theorem avg_box {f : ℝ → ℝ} (hf : Continuous f) {l u z A : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) A, l ≤ f t ∧ f t ≤ u)
    (hz : 0 ≤ z) (hza : z ≤ A) :
    l ≤ avg (fun v => f (z*v)) ∧ avg (fun v => f (z*v)) ≤ u := by
  have hc : Continuous (fun v => f (z*v)) := hf.comp (continuous_const.mul continuous_id)
  have he (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : z*v ∈ Icc 0 A :=
    ⟨mul_nonneg hz hv.1, (mul_le_of_le_one_right hz hv.2).trans hza⟩
  constructor
  · rw [← avg_const l]
    exact avg_mono continuous_const hc (fun v hv => (h _ (he v hv)).1)
  · rw [← avg_const u]
    exact avg_mono hc continuous_const (fun v hv => (h _ (he v hv)).2)

theorem down_box {f : ℝ → ℝ} (hf : Continuous f) {m : ℕ} (hm : 1 ≤ m)
    {l u A : ℝ} (hl : 0 ≤ l)
    (h : ∀ t ∈ Icc (0:ℝ) A, l ≤ f t ∧ f t ≤ u) (r : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hb : ((m+r:ℕ):ℝ)*z ≤ A) :
    l^(m+r) ≤ down m f r z ∧ down m f r z ≤ u^(m+r) := by
  induction r generalizing z with
  | zero =>
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    simp only [Nat.add_zero] at hb ⊢
    have hh' := avg_box hf h hz (by nlinarith : z ≤ A)
    exact ⟨pow_le_pow_left₀ hl hh'.1 _, pow_le_pow_left₀ (hl.trans hh'.1) hh'.2 _⟩
  | succ r ih =>
    let d := m+r+1
    have hd : 0 < d := by omega
    have hc : Continuous (fun v : ℝ => f ((d:ℝ)*z*v)*down m f r (z*(1-v))) := by
      exact (hf.comp ((continuous_const.mul continuous_const).mul continuous_id)).mul
        ((down_cont m r hf).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    rw [down, show m+(r+1)=m+r+1 by omega, pow_succ, pow_succ]
    constructor
    · rw [← mix_const d hd (l^(m+r)*l)]
      apply mix_mono continuous_const hc
      intro v hv
      have ha := h _ (new_arg (m:=m) (r:=r) hz hb hv)
      have hp := prev_arg (m:=m) (r:=r) hz hb hv
      have hh := (ih hp.1 hp.2).1
      simpa [d,mul_comm] using mul_le_mul ha.1 hh (pow_nonneg hl _) (hl.trans ha.1)
    · rw [← mix_const d hd (u^(m+r)*u)]
      apply mix_mono hc continuous_const
      intro v hv
      have ha := h _ (new_arg (m:=m) (r:=r) hz hb hv)
      have hp := prev_arg (m:=m) (r:=r) hz hb hv
      have hh := ih hp.1 hp.2
      simpa [d,mul_comm] using mul_le_mul ha.2 hh.2 ((pow_nonneg hl _).trans hh.1)
        (hl.trans (ha.1.trans ha.2))

theorem pow_diff_box {l u x y : ℝ} (hl : 0 ≤ l)
    (hy : l ≤ y) (hxy : y ≤ x) (hx : x ≤ u) (q : ℕ) :
    ((q+1:ℕ):ℝ)*l^q*(x-y) ≤ x^(q+1)-y^(q+1) ∧
    x^(q+1)-y^(q+1) ≤ ((q+1:ℕ):ℝ)*u^q*(x-y) := by
  have hn : 0 ≤ y := hl.trans hy
  have hp : 0 ≤ x := hn.trans hxy
  have hu : 0 ≤ u := hp.trans hx
  induction q with
  | zero => simp
  | succ q ih =>
    have e : x^(q+1+1)-y^(q+1+1) =
        (x-y)*x^(q+1)+y*(x^(q+1)-y^(q+1)) := by rw [pow_succ x, pow_succ y]; ring
    rw [e]
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (hy.trans hxy) (q+1)) (sub_nonneg.mpr hxy)
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hx (q+1)) (sub_nonneg.mpr hxy)
    have c := mul_le_mul hy ih.1
      (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) hn
    have d := mul_le_mul (hxy.trans hx) ih.2
      (sub_nonneg.mpr (pow_le_pow_left₀ hn hxy (q+1)))
      hu
    push_cast at *
    rw [pow_succ l, pow_succ u]
    constructor
    · rw [pow_succ l] at a
      nlinarith
    · rw [pow_succ u] at b
      nlinarith

theorem cube_diff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {m : ℕ} (hm : 1 ≤ m) {l u A z : ℝ} (hl : 0 ≤ l)
    (h : ∀ t ∈ Icc (0:ℝ) A, l ≤ g t ∧ g t ≤ f t ∧ f t ≤ u)
    (hz : 0 ≤ z) (hza : z ≤ A) :
    l^(m-1)*(m*avg (fun v => f (z*v)-g (z*v))) ≤ cube m f z-cube m g z ∧
    cube m f z-cube m g z ≤ u^(m-1)*(m*avg (fun v => f (z*v)-g (z*v))) := by
  have hfg : avg (fun v => g (z*v)) ≤ avg (fun v => f (z*v)) := avg_mono (hg.comp (continuous_const.mul continuous_id))
      (hf.comp (continuous_const.mul continuous_id))
      (fun v hv => (h _ ⟨mul_nonneg hz hv.1,
        (mul_le_of_le_one_right hz hv.2).trans hza⟩).2.1)
  have hy := (avg_box hg (fun t ht => ⟨(h t ht).1, (h t ht).2.1.trans (h t ht).2.2⟩) hz hza).1
  have hx := (avg_box hf (fun t ht => ⟨(h t ht).1.trans (h t ht).2.1, (h t ht).2.2⟩) hz hza).2
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  simp only [cube, Nat.succ_sub_one]
  rw [avg_sub (f:=fun v => f (z*v)) (g:=fun v => g (z*v)) (hf.comp (continuous_const.mul continuous_id)) (hg.comp (continuous_const.mul continuous_id))]
  have hh := pow_diff_box hl hy hfg hx q
  simpa only [Nat.succ_eq_add_one,mul_assoc,mul_left_comm,mul_comm] using hh

end Maxima
