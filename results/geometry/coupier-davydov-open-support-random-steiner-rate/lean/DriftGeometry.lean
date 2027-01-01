import DeficitContinuous
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

/-- All directions sufficiently close to one cap direction have a large reflection displacement. -/
theorem good_ball {d} (hd : 0<d) (prior : CDSupport d) {R} (hR : 1≤R)
    {K : Body d} (hK : Good R K) (a : Sphere d) {θ : ℝ} (hθ : θ≤Real.pi)
    {m : ℕ} (hm : 0<m) (hmθ : Real.pi≤2*(m:ℝ)*θ) (hδ : 0<dist K (B d)) :
    ∃ u∈cap a θ, ∀ v∈ball u (dist K (B d)/(64*R*(m:ℝ))),
      dist K (B d)/(16*(m:ℝ)) ≤ dist K (reflectBody v K) := by
  obtain ⟨u,hu,hgood⟩ := cap_good hd prior hR hK a hθ hm hmθ hδ
  refine ⟨u,hu,fun v hv=>?_⟩
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have ht := dist_triangle K (reflectBody v K) (reflectBody u K)
  have hc := reflectBody_variation hR hK v u
  have hv' : dist v u < dist K (B d)/(64*R*(m:ℝ)) := hv
  have hb := mul_lt_mul_of_pos_left hv' (show 0<4*R by linarith)
  have he : 4*R*(dist K (B d)/(64*R*(m:ℝ)))=dist K (B d)/(16*(m:ℝ)) := by
    field_simp; ring
  rw [he] at hb
  have he2 : dist K (B d)/(8*(m:ℝ)) = 2*(dist K (B d)/(16*(m:ℝ))) := by ring
  rw [he2] at hgood
  linarith

def geomLossConst (d : ℕ) (R : ℝ) : ℝ := (cvol d R)^3/(32*(crossMass d R)^2)
lemma geomLossConst_pos (d : ℕ) {R : ℝ} (hR : 1≤R) : 0<geomLossConst d R :=
  div_pos (pow_pos (cvol_pos d hR) _) (mul_pos (by norm_num) (pow_pos (crossMass_pos (by linarith)) _))

lemma lower_Loss_ball {d} {R} {hd : 0<d} (hR : 1≤R) (S : SteinerOp hd R)
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (mPrior : CDVolumeLipschitz d) (K : State d R)
    (u : Sphere d) (r b : ℝ) (hb : 0≤b)
    (h : ∀ v∈ball u r, b≤loss S v K) :
    b*ν.real (ball u r) ≤ ∫ v, loss S v K ∂ν := by
  have hi := loss_integrable mPrior hR S ν K
  have he := setIntegral_mono_on (integrableOn_const (C:=b) (measure_ne_top ν _))
    hi.integrableOn isOpen_ball.measurableSet h
  rw [setIntegral_const,smul_eq_mul,mul_comm] at he
  exact he.trans (setIntegral_le_integral hi (Eventually.of_forall (fun v=>loss_nonneg hR S v K)))

/-- The uniform expectation estimate is proved directly for every threshold.
No measurability hypothesis on the infimal cap mass as a function of the body is needed. -/
theorem quantitative_drift {d} (hd : 0<d) (sPrior : CDSupport d) (mPrior : CDVolumeLipschitz d)
    {R} (hR : 1≤R) {θ : ℝ} (hθ : 0<θ) (hθπ : θ≤Real.pi/4) :
    ∃ c : ℝ, 0<c ∧ ∀ (S : SteinerOp hd R) (ν : Measure (Sphere d)) [IsProbabilityMeasure ν] (a : Sphere d)
      (K : State d R) (ε : ℝ), 0<ε → ε≤deficit K.val →
      c*ε^(3*d)*q ν a θ (c*ε) ≤ ∫ v, loss S v K ∂ν := by
  obtain ⟨C,hC,hupper⟩ := deficit_upper mPrior hR
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.pi/(2*θ))
  have hm' : 0<(m:ℝ) := (div_pos Real.pi_pos (by positivity)).trans hm
  have hm0 : 0<m := by exact_mod_cast hm'
  have hmθ : Real.pi≤2*(m:ℝ)*θ := by
    have hh := (div_lt_iff₀ (show 0<2*θ by positivity)).1 hm
    nlinarith
  let k := geomLossConst d R
  let c₁ := k/(16*(m:ℝ)*C)^(3*d)
  let c₂ := 1/(64*R*(m:ℝ)*C)
  let c := min c₁ c₂
  have hk : 0<k := geomLossConst_pos d hR
  have hcp : 0<c := by
    apply lt_min
    · dsimp [c₁]; positivity
    · dsimp [c₂]; positivity
  have hcc₁ : c≤c₁ := min_le_left _ _
  have hcc₂ : c≤c₂ := min_le_right _ _
  refine ⟨c,hcp,?_⟩
  intro S ν hν a K ε hε hE
  let δ := dist K.val (B d)
  have hδ : 0<δ := by
    have hh := hupper _ K.property
    change deficit K.val ≤ C*δ at hh
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hC.le h]
  have hδε : ε/C≤δ := (div_le_iff₀ hC).2 (by linarith [hupper _ K.property])
  obtain ⟨u,hu,hball⟩ := good_ball hd sPrior hR K.property a (by linarith [Real.pi_pos]) hm0 hmθ hδ
  let r := δ/(64*R*(m:ℝ))
  let b := k*(δ/(16*(m:ℝ)))^(3*d)
  have hb : 0≤b := by dsimp [b]; positivity
  have hbloss : ∀ v∈ball u r, b≤loss S v K := by
    intro v hv
    have hh := hball v hv
    have hp := pow_le_pow_left₀ (show 0≤δ/(16*(m:ℝ)) by positivity) hh (3*d)
    exact (mul_le_mul_of_nonneg_left hp hk.le).trans (loss_dist hd hR S v K).2
  have hmean := lower_Loss_ball hR S ν mPrior K u r b hb hbloss
  have hrad : c*ε≤r := calc
    _ ≤ c₂*ε := mul_le_mul_of_nonneg_right hcc₂ hε.le
    _ = (ε/C)/(64*R*(m:ℝ)) := by dsimp [c₂]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hδε (by positivity)
  have hq : q ν a θ (c*ε) ≤ ν.real (ball u r) :=
    ((q_mono ν a θ) hrad).trans (q_le_mass ν a θ r hu)
  have hbε : c*ε^(3*d)≤b := calc
    _ ≤ c₁*ε^(3*d) := mul_le_mul_of_nonneg_right hcc₁ (pow_nonneg hε.le _)
    _ = k*((ε/C)/(16*(m:ℝ)))^(3*d) := by
      dsimp [c₁]
      rw [div_mul_eq_mul_div,mul_div_assoc,← div_pow]
      congr 2
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hδε (by positivity)) _) hk.le
  exact (mul_le_mul hbε hq (q_nonneg ν a θ _) hb).trans hmean

end
end Steiner
