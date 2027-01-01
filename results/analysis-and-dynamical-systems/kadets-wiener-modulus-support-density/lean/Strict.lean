import Scale
open Filter Set Topology MeasureTheory
namespace KMW
noncomputable section

lemma cayley_disk_strict {x p : ℂ} (hx : ‖1-x‖<1) (hp : 0≤p.re) (hn : 2+p*x≠0) :
    ‖1-2*x/(2+p*x)‖<1 := by
  conv_lhs => arg 1; lhs; rw [←div_self hn]
  rw [←sub_div,norm_div,div_lt_one (norm_pos_iff.mpr hn)]
  have hs : ‖1-x‖^2<1 := by nlinarith [norm_nonneg (1-x)]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) -- check exact lemma
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im] at hs ⊢
  nlinarith [mul_nonneg hp (sq_nonneg x.re),mul_nonneg hp (sq_nonneg x.im)]

lemma mob_disk_strict {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖<1) : ‖mob t u‖<1 := by
  unfold mob
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (mob_ne ht ht' hu.le))]
  have H : 0<(1-t^2)*(1-‖u‖^2) := mul_pos (by nlinarith) (by nlinarith [norm_nonneg u])
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [←Complex.normSq_eq_norm_sq] at H
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at H ⊢
  nlinarith

lemma G_odisk {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ) (hδ1 : δ≤1) {z : ℂ} (hz : z∈odisk) :
    G D z∈odisk := by
  have he : z∉D.E := by intro h; have H:=D.sphere z h; change ‖z‖<1 at hz; linarith
  have h : ‖g D z‖<1 := by
    classical
    unfold g v
    rw [if_neg he]
    exact cayley_disk_strict (by unfold xarg; simpa using (show ‖z‖<1 from hz)) ((mul_nonneg κpos.le (norm_nonneg _)).trans (A_sector D hδ (odisk_to_disk hz) he)) (den_nonzero D hδ (odisk_to_disk hz) he)
  exact mob_disk_strict (tnonneg hδ) (thalf hδ hδ1) h

theorem near_identity_strict (priorC : RealCantorInput) (priorA : CauchyAnalyticInput) (priorB : BernsteinInput)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (b : Coeff) (μ : Measure Circ) (hμ : IsProbabilityMeasure μ),
      ‖b-lp.single 1 0 1‖<ε ∧ Rajchman μ ∧ (∀ z∈disk,‖value b z‖≤1) ∧
      (∀ z∈odisk,‖value b z‖<1) ∧
      (∃ E : Set ℂ, IsCompact E ∧ E.Nonempty ∧ (∀ z∈E,‖z‖=1) ∧
        (∀ z∈E,value b z=1) ∧ (∀ᵐ u : Circ ∂μ,(u:ℂ)∈E)) := by
  obtain ⟨L,hL,hCantor⟩ := canton_scale priorC
  obtain ⟨J,hJ,hBern⟩ := priorB
  have hp : 0<J*C1 L := mul_pos hJ (C1_pos hL)
  let δ := min (1/10) ((ε/(2*(J*C1 L)))^(1/α))
  have hdpos : 0<δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hd10 : δ≤1/10 := min_le_left _ _
  have hd1 : δ≤1 := hd10.trans (by norm_num)
  have hsmall : J*(C1 L*c δ)<ε := by
    have H := Real.rpow_le_rpow hdpos.le (min_le_right (1/10) ((ε/(2*(J*C1 L)))^(1/α))) αpos.le
    rw [←Real.rpow_mul (by positivity : 0≤ε/(2*(J*C1 L))),show (1/α)*α=1 by norm_num [α],Real.rpow_one] at H
    have HH := mul_le_mul_of_nonneg_left H hp.le
    have he : J*C1 L*(ε/(2*(J*C1 L)))=ε/2 := by field_simp [hp.ne',hJ.ne',(C1_pos hL).ne']
    rw [he] at HH
    unfold c
    nlinarith
  obtain ⟨D⟩ := hCantor δ hdpos hd10
  obtain ⟨b,hb,hbn⟩ := G_coeff D hdpos hd1 hL priorA hBern
  refine ⟨b,D.μ,D.prob,hbn.trans_lt hsmall,D.raj,?_,?_,?_⟩
  · intro z hz; rw [hb z hz]; exact G_disk D hdpos hd1 hz
  · intro z hz; rw [hb z (odisk_to_disk hz)]; exact G_odisk D hdpos hd1 hz
  · refine ⟨D.E,D.compact,D.nonempty,D.sphere,?_,D.support⟩
    intro z hz
    rw [hb z (by change ‖z‖≤1; rw [D.sphere z hz]),G_peak D hdpos hd1 hz]
end
end KMW
#print axioms KMW.near_identity_strict
