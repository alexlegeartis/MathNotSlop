import PoissonPair

noncomputable section
open Complex Real Polynomial Set Metric InnerProductSpace
namespace ErdosGap

def f (p : Polynomial ℝ) (M : ℝ) (z : ℂ) : ℂ := t p z / (M:ℂ)

def h (p : Polynomial ℝ) (n : ℕ) (M : ℝ) (z : ℂ) : ℝ :=
    Real.log ‖f p M z‖ / (n:ℝ)

def H (r : ℝ) (p : Polynomial ℝ) (n : ℕ) (M : ℝ) (z : ℂ) : ℝ :=
    R r - h p n M z

def u (p : Polynomial ℝ) (n : ℕ) (M : ℝ) (z : ℂ) : ℝ :=
    z.im - h p n M z

lemma f_analytic (p : Polynomial ℝ) (M : ℝ) (z : ℂ) : AnalyticAt ℂ (f p M) z := by
  unfold f
  exact (analytic_t p z).div_const

lemma f_growth (growth : GrowthInput) {p : Polynomial ℝ} {n : ℕ} {M : ℝ}
    (hM : 0<M) (hp : p.natDegree≤n) (hb : Bound p M) (z : ℂ) :
    ‖f p M z‖ ≤ Real.exp ((n:ℝ)*|z.im|) := by
  rw [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM,div_le_iff₀ hM,mul_comm]
  exact growth p n M hp hM.le hb z

lemma f_nonzero {p : Polynomial ℝ} {M r : ℝ} (hM : 0<M) (hr:0<r) (hr1:r<1)
    (ha : Avoids p r) {z : ℂ} (hz : z∈closedBall center (R r)) : f p M z≠0 := by
  rw [f,t]
  apply div_ne_zero (ha _ (cos_small hr hr1 (mem_closedBall_iff_norm.1 hz)))
  exact_mod_cast hM.ne'

lemma h_le (growth : GrowthInput) {p : Polynomial ℝ} {n : ℕ} {M : ℝ}
    (hn : 0<n) (hM : 0<M) (hp : p.natDegree≤n) (hb : Bound p M) (z : ℂ) :
    h p n M z ≤ |z.im| := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  unfold h
  rw [div_le_iff₀ hn']
  by_cases hz : f p M z = 0
  · simp [hz]; positivity
  · have hh := Real.log_le_log (norm_pos_iff.mpr hz) (f_growth growth hM hp hb z)
    rw [Real.log_exp] at hh
    exact hh.trans_eq (by ring)

lemma h_harm {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hM : 0<M) (hr:0<r) (hr1:r<1)
    (ha : Avoids p r) : HarmonicOnNhd (h p n M) (closedBall center (R r)) := by
  intro z hz
  have hx := (f_analytic p M z).harmonicAt_log_norm (f_nonzero hM hr hr1 ha hz)
  unfold h
  have he : (fun z => Real.log ‖f p M z‖ / (n:ℝ)) = (n:ℝ)⁻¹ • (fun z => Real.log ‖f p M z‖) := by
    ext z; simp [div_eq_mul_inv,mul_comm]
  rw [he]
  exact hx.const_smul

lemma h_conj (p : Polynomial ℝ) (n : ℕ) (M : ℝ) (z : ℂ) : h p n M (star z)=h p n M z := by
  simp only [h,f,norm_div,t_norm_conj]

lemma center_im : center.im=0 := by simp [center]
lemma z0_im (r:ℝ) : (z0 r).im=eta r := by simp [z0,center]
lemma z0_re (r:ℝ) : (z0 r).re=Real.pi/2 := by simp [z0,center]
lemma eta_pos {r:ℝ} (hr:0<r) : 0<eta r := by unfold eta; linarith
lemma R_pos {r:ℝ} (hr:0<r) : 0<R r := by unfold R; linarith
lemma R_eq_eta (r:ℝ) : R r=4*eta r := by unfold R eta; ring
lemma z0_dist {r:ℝ} (hr:0<r) : ‖z0 r-center‖=eta r := by
  rw [z0,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eta_pos hr),Complex.norm_I,mul_one]

lemma center_disk_sub {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈closedBall (z0 r) (eta r)) :
    z∈closedBall center (R r) := by
  rw [mem_closedBall_iff_norm] at hz ⊢
  have he := norm_add_le (z-z0 r) (z0 r-center)
  rw [show z-z0 r+(z0 r-center)=z-center by ring,z0_dist hr] at he
  rw [R_eq_eta]
  linarith [eta_pos hr]

lemma im_nonneg_disk {r:ℝ} (hr:0<r) {z:ℂ} (hz:z∈closedBall (z0 r) (eta r)) : 0≤z.im := by
  have hh := Complex.abs_im_le_norm (z-z0 r)
  rw [Complex.sub_im,z0_im] at hh
  have H := (abs_le.mp (hh.trans (mem_closedBall_iff_norm.1 hz))).1
  linarith

lemma center_H {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (growth : GrowthInput)
    (hn:0<n) (hM:0<M) (hp:p.natDegree≤n) (hb:Bound p M) : R r≤H r p n M center := by
  have hh := h_le growth hn hM hp hb center
  rw [center_im,abs_zero] at hh
  unfold H; linarith

lemma central_deficit (growth : GrowthInput) (poisson : PoissonInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r) :
    u p n M (z0 r) ≥ eta r/2 := by
  have hH : HarmonicOnNhd (H r p n M) (closedBall center (R r)) := by
    unfold H
    exact (harmonicOnNhd_const _).sub (h_harm hM hr hr1 ha)
  have hpos : ∀ z∈sphere center (R r), 0≤H r p n M z := by
    intro z hz
    have hi := Complex.abs_im_le_norm (z-center)
    rw [Complex.sub_im,center_im,sub_zero] at hi
    have hn' : ‖z-center‖=R r := by simpa [mem_sphere_iff_norm] using hz
    have hh := h_le growth hn hM hp hb z
    unfold H; linarith
  have he : H r p n M (center+((R r/4:ℝ):ℂ)*I) = H r p n M (center-((R r/4:ℝ):ℂ)*I) := by
    unfold H
    congr 1
    have heq : star (center+((R r/4:ℝ):ℂ)*I) = center-((R r/4:ℝ):ℂ)*I := by simp [center,sub_eq_add_neg]
    rw [← heq,h_conj]
  have hlow := paired_Harnack poisson (R_pos hr) hH hpos he
  have hr4 : R r/4=eta r := by unfold R eta; ring
  rw [hr4,← z0] at hlow
  have Hc := center_H (r:=r) growth hn hM hp hb
  have Hbound : (15/17:ℝ)*R r ≤ H r p n M (z0 r) :=
    (mul_le_mul_of_nonneg_left Hc (by norm_num)).trans hlow
  unfold H at Hbound
  unfold u
  rw [R_eq_eta] at Hbound
  rw [z0_im]
  linarith [eta_pos hr]

lemma local_deficit (growth : GrowthInput) (poisson : PoissonInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r)
    {z:ℂ} (hz:‖z-z0 r‖≤eta r/2) :
    ‖f p M z‖ ≤ Real.exp ((n:ℝ)*(z.im-eta r/6)) := by
  have hu : HarmonicOnNhd (u p n M) (closedBall (z0 r) (eta r)) := by
    intro w hw
    unfold u
    exact (analyticAt_id.harmonicAt_im).sub (h_harm hM hr hr1 ha w (center_disk_sub hr hw))
  have hpos : ∀ z∈sphere (z0 r) (eta r), 0≤u p n M z := by
    intro w hw
    have hi := im_nonneg_disk hr (sphere_subset_closedBall hw)
    have hh := h_le growth hn hM hp hb w
    rw [abs_of_nonneg hi] at hh
    unfold u; linarith
  have hd := Harnack_third poisson (eta_pos hr) hu hpos hz
  have hc := central_deficit growth poisson hn hM hr hr1 hp hb ha
  have hbound : eta r/6 ≤ u p n M z := by linarith
  have hlog : Real.log ‖f p M z‖ ≤ (n:ℝ)*(z.im-eta r/6) := by
    unfold u h at hbound
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have H : Real.log ‖f p M z‖/(n:ℝ) ≤ z.im-eta r/6 := by linarith
    exact ((div_le_iff₀ hn').mp H).trans_eq (by ring)
  have hz' : z∈closedBall (z0 r) (eta r) := mem_closedBall_iff_norm.2 (hz.trans (by linarith [eta_pos hr]))
  have hfne := f_nonzero hM hr hr1 ha (center_disk_sub hr hz')
  rwa [← Real.exp_le_exp,Real.exp_log (norm_pos_iff.mpr hfne)] at hlog
end ErdosGap
