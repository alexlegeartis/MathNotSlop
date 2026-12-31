import Final

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Set Filter Real Finset
open scoped Topology BigOperators
namespace Pickands

lemma h_scale_any {c x y:ℝ} (hc:0<c) (hx:0<x) (hy:0<y) (hxy:x≠y):
    h (c*x) (c*y)=h x y:=by
  rcases lt_or_gt_of_ne hxy with hxy' | hyx
  · exact h_scale hc hx hxy'
  · rw [h_symm (c*x) (c*y),h_symm x y]
    exact h_scale hc hy hyx

lemma K_scale_ord {c a b d:ℝ} (hc:0<c) (hab:a<b) (hbd:b<d):
    K (c*a) (c*b) (c*d)=K a b d:=by
  have hab':c*a<c*b:=mul_lt_mul_of_pos_left hab hc
  have hbd':c*b<c*d:=mul_lt_mul_of_pos_left hbd hc
  rw [K_ord hab'.le hbd'.le,K_ord hab.le hbd.le,Kord_eq_h hab' hbd',Kord_eq_h hab hbd,
    ←mul_sub,←mul_sub]
  exact h_scale hc (sub_pos.mpr hab) (sub_lt_sub_right hbd a)

lemma K_scale_any {c a b d:ℝ} (hc:0<c) (hab:a≠b) (had:a≠d) (hbd:b≠d):
    K (c*a) (c*b) (c*d)=K a b d:=by
  rcases lt_or_gt_of_ne hab with hab' | hba
  · rcases lt_or_gt_of_ne hbd with hbd' | hdb
    · exact K_scale_ord hc hab' hbd'
    · rcases lt_or_gt_of_ne had with had' | hda
      · rw [K_swap23 (c*a) (c*b) (c*d),K_swap23 a b d]
        exact K_scale_ord hc had' hdb
      · rw [K_swap23 (c*a) (c*b) (c*d),K_swap12 (c*a) (c*d) (c*b),
          K_swap23 a b d,K_swap12 a d b]
        exact K_scale_ord hc hda hab'
  · rcases lt_or_gt_of_ne had with had' | hda
    · rw [K_swap12 (c*a) (c*b) (c*d),K_swap12 a b d]
      exact K_scale_ord hc hba had'
    · rcases lt_or_gt_of_ne hbd with hbd' | hdb
      · rw [K_swap12 (c*a) (c*b) (c*d),K_swap23 (c*b) (c*a) (c*d),
          K_swap12 a b d,K_swap23 b a d]
        exact K_scale_ord hc hbd' hda
      · rw [K_swap12 (c*a) (c*b) (c*d),K_swap23 (c*b) (c*a) (c*d),K_swap12 (c*b) (c*d) (c*a),
          K_swap12 a b d,K_swap23 b a d,K_swap12 b d a]
        exact K_scale_ord hc hdb hba

def scale {n:ℕ} (c:ℝ) (x:Sample n):Sample n:=fun i=>c*x i
lemma measurable_scale (n:ℕ) (c:ℝ):Measurable (@scale n c):=
  measurable_pi_lambda _ (fun i=>measurable_const.mul (measurable_pi_apply i))

theorem V_scale {n:ℕ} {c:ℝ} (hc:0<c) (x:Sample n)
    (hx:∀ i,0<x i) (hd:∀ i j,i≠j→x i≠x j):V n (scale c x)=V n x:=by
  unfold V pairSum
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  by_cases h:i<j
  · simp only [h,if_true,scale]; exact h_scale_any hc (hx i) (hx j) (hd i j h.ne)
  · simp [h]

theorem U_scale {n:ℕ} {c:ℝ} (hc:0<c) (x:Sample n)
    (hd:∀ i j,i≠j→x i≠x j):U n (scale c x)=U n x:=by
  unfold U tripleSum
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  by_cases h:i<j ∧ j<k
  · simp only [h,if_true,scale]
    exact K_scale_any hc (hd i j h.1.ne) (hd i k (h.1.trans h.2).ne) (hd j k h.2.ne)
  · simp [h]

/-- Unknown common positive scale, but still zero lower endpoint. -/
def scaledSample (n:ℕ) (γ c:ℝ):Measure (Sample n):=Measure.map (scale c) (gpSample n γ)

lemma variance_congr' {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} {f g₀:Ω→ℝ}
    (h:f=ᵐ[μ] g₀):variance μ f=variance μ g₀:=by
  unfold variance
  rw [mean_congr h]
  congr 1
  exact mean_congr (h.fun_comp (fun t:ℝ=>t^2))

lemma scale_coupling (E:KnownExp) (n:ℕ) (γ c:ℝ):
    Measure.map (scale c∘@couple n γ) (expSample n)=scaledSample n γ c:=by
  rw [←Measure.map_map (measurable_scale n c) (measurable_couple n γ),
    gp_coupling E n γ,scaledSample]

theorem scale_statistics (E:KnownExp) {n:ℕ} (hn:3≤n) (γ:ℝ) {c:ℝ} (hc:0<c):
    L2 (scaledSample n γ c) (V n) ∧ L2 (scaledSample n γ c) (U n) ∧
    mean (scaledSample n γ c) (V n)=γ ∧ mean (scaledSample n γ c) (U n)=γ ∧
    variance (scaledSample n γ c) (V n)=variance (gpSample n γ) (V n) ∧
    variance (scaledSample n γ c) (U n)=variance (gpSample n γ) (U n):=by
  have hm:Measurable (scale c∘@couple n γ):=(measurable_scale n c).comp (measurable_couple n γ)
  have hv : V n∘(scale c∘couple γ) =ᵐ[expSample n] V n∘couple γ :=by
    filter_upwards [E.pos_distinct n] with x hx
    exact V_scale hc (couple γ x) (fun i=>g_pos γ (hx.1 i))
      (fun i j hij=>(g_strictMono γ).injective.ne (hx.2 i j hij))
  have hu : U n∘(scale c∘couple γ) =ᵐ[expSample n] U n∘couple γ :=by
    filter_upwards [E.pos_distinct n] with x hx
    exact U_scale hc (couple γ x) (fun i j hij=>(g_strictMono γ).injective.ne (hx.2 i j hij))
  refine ⟨(L2.map_iff hm (V_meas n) (scale_coupling E n γ c)).mp ((V_coupled_L2 E n γ).congr hv.symm),
    (L2.map_iff hm (U_meas n) (scale_coupling E n γ c)).mp ((U_coupled_L2 E n γ).congr hu.symm),?_,?_,?_,?_⟩
  · rw [←mean_map hm (V_meas n) (scale_coupling E n γ c),mean_congr hv,
      mean_map (measurable_couple n γ) (V_meas n) (gp_coupling E n γ)]
    exact ((V_unbiased E hn).2 γ).2
  · rw [←mean_map hm (U_meas n) (scale_coupling E n γ c),mean_congr hu,
      mean_map (measurable_couple n γ) (U_meas n) (gp_coupling E n γ)]
    exact ((U_unbiased E hn).2 γ).2
  · rw [←variance_map hm (V_meas n) (scale_coupling E n γ c),variance_congr' hv,
      variance_map (measurable_couple n γ) (V_meas n) (gp_coupling E n γ)]
  · rw [←variance_map hm (U_meas n) (scale_coupling E n γ c),variance_congr' hu,
      variance_map (measurable_couple n γ) (U_meas n) (gp_coupling E n γ)]

/-- In the common-scale model, the competing unbiased pair average has
strictly smaller variance for every positive common scale at sufficiently
large positive shape. -/
theorem scale_eventual_better (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    ∀ᶠ γ:ℝ in atTop,∀ c:ℝ,0<c→
      variance (scaledSample n γ c) (V n)<variance (scaledSample n γ c) (U n):=by
  filter_upwards [eventual_V_better E C hn] with γ hγ c hc
  have hs:=scale_statistics E hn γ hc
  rw [hs.2.2.2.2.1,hs.2.2.2.2.2]
  exact hγ

#print axioms scale_statistics
#print axioms scale_eventual_better
end Pickands
