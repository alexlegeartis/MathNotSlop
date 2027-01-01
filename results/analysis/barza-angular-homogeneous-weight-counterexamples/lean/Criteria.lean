import MassBound
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

abbrev Positive := {x:ℝ // 0<x}
abbrev Domain := {D:Set Point // BoundedDomain D}

def rectangle (a b:ℝ) : Set Point := Ioo 0 a ×ˢ Ioo 0 b
lemma rectangle_domain {a b:ℝ} (ha:0<a) (hb:0<b) : BoundedDomain (rectangle a b) := by
  refine ⟨measurableSet_Ioo.prod measurableSet_Ioo,?_,?_,?_,?_⟩
  · intro z hz; exact ⟨hz.1.1,hz.2.1⟩
  · intro z hz w hw h1 h2
    exact ⟨⟨hw.1,h1.trans_lt hz.1.2⟩,⟨hw.2,h2.trans_lt hz.2.2⟩⟩
  · refine ⟨max a b+1,by linarith [le_max_left a b],?_⟩
    intro z hz
    exact ⟨⟨hz.1.1,by linarith [hz.1.2,le_max_left a b]⟩,⟨hz.2.1,by linarith [hz.2.2,le_max_right a b]⟩⟩
  · unfold rectangle
    rw [volume_rect,sub_zero,sub_zero]
    exact mul_ne_zero ((ENNReal.ofReal_pos.mpr ha).ne') ((ENNReal.ofReal_pos.mpr hb).ne')

def domainRatio (u v:Point→ℝ) (p q:ℝ) (D:Set Point) : ℝ :=
  (mass u D).toReal^(1/q)/(mass v D).toReal^(1/p)

/-- The source C₂ and A₂, taken over bounded nonnull sets and rectangles.
The original closed rectangles have the same Lebesgue integrals. -/
def C2 (u v:Point→ℝ) (p q:ℝ) : ℝ≥0∞ := ⨆ D:Domain,ENNReal.ofReal (domainRatio u v p q D.val)
def A2 (u v:Point→ℝ) (p q:ℝ) : ℝ≥0∞ :=
  ⨆ a:Positive,⨆ b:Positive, ENNReal.ofReal (domainRatio u v p q (rectangle a.val b.val))
lemma A2_le_C2 (u v:Point→ℝ) (p q:ℝ) : A2 u v p q≤C2 u v p q := by
  unfold A2 C2
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  exact le_iSup (fun D:Domain=>ENNReal.ofReal (domainRatio u v p q D.val)) ⟨_,rectangle_domain a.property b.property⟩

lemma ratio_bound_of_power {a b K p q:ℝ} (ha:0≤a) (hb:0<b) (hK:0≤K)
    (hp:0<p) (hq:0<q) (h:a≤K*b^(q/p)) : a^(1/q)/b^(1/p)≤K^(1/q) := by
  have he:=Real.rpow_le_rpow ha h (one_div_nonneg.mpr hq.le)
  rw [Real.mul_rpow hK (Real.rpow_nonneg hb.le _),←Real.rpow_mul hb.le,
    show q/p*(1/q)=1/p by field_simp [hp.ne',hq.ne']] at he
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).mpr he
lemma C2_uM_bound {p q M:ℝ} (hp:0<p) (hpq:p≤q) (hM:0≤M) :
    C2 (uM (q/p) M) (vM M) p q≤ENNReal.ofReal ((K (q/p))^(1/q)) := by
  have hq:0<q:=hp.trans_le hpq
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  unfold C2
  apply iSup_le
  intro D
  obtain ⟨hu,hv,hvpos,hbound⟩:=massBound hr hM D.property
  apply ENNReal.ofReal_le_ofReal
  unfold domainRatio
  exact ratio_bound_of_power ENNReal.toReal_nonneg hvpos ((K_ge_one hr).trans' zero_le_one) hp hq hbound

lemma C2_phi_bound {φ:ℝ→ℝ} (hm:Measurable φ) (hφ:∀ s,1≤φ s)
    (hfin:∀ D:Domain,mass (vPhi φ) D.val≠∞) : C2 (uPhi φ) (vPhi φ) 1 1≤2 := by
  unfold C2
  apply iSup_le
  intro D
  have H:=phi_mass_comparison hm D.property.1 D.property.2.1 D.property.2.2.1
  have hd:volume D.val ≠ 0:=D.property.2.2.2.2
  have hv:=hfin D
  have hvlower:volume D.val≤mass (vPhi φ) D.val:=by
    simpa using mass_ge_const (w:=vPhi φ) D.property.1 (c:=1) (fun z hz=>vPhi_ge_one hφ z)
  have hvpos:0<(mass (vPhi φ) D.val).toReal := ENNReal.toReal_pos (fun h=>hd (le_antisymm (h ▸ hvlower) bot_le)) hv
  have hfin2:2*mass (vPhi φ) D.val≠∞:=ENNReal.mul_ne_top (by norm_num) hv
  have Hr:=ENNReal.toReal_mono hfin2 H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at Hr
  unfold domainRatio
  simp only [div_one,Real.rpow_one]
  rw [←ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hvpos).mpr Hr)

/-- Finiteness of masses on positive squares, including integrability all the
way to the quadrant axes. This implies local integrability on the quadrant. -/
def SquareFinite (w:Point→ℝ) : Prop := ∀ R:ℝ,0<R → mass w (rectangle R R)≠∞
lemma uM_squareFinite {r M:ℝ} (hr:1≤r) (hM:0≤M) : SquareFinite (uM r M) :=
  fun R hR=>(massBound hr hM (rectangle_domain hR hR)).1
lemma vM_squareFinite {M:ℝ} (hM:0≤M) : SquareFinite (vM M) :=
  fun R hR=>(massBound (r:=1) le_rfl hM (rectangle_domain hR hR)).2.1
lemma mass_finite_of_square {w:Point→ℝ} (hw:SquareFinite w) {D:Set Point} (hD:BoundedDomain D) : mass w D≠∞ := by
  obtain ⟨R,hR,hsub⟩:=hD.2.2.2.1
  exact ne_top_of_le_ne_top (hw R hR) (mass_mono_set w hsub)

end
end Barza
