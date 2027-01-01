import Exhaustion
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory Set
open scoped ENNReal NNReal Pointwise
namespace Barza
noncomputable section

/-- The union of strictly lower open rectangles, a Borel representative of
any coordinatewise decreasing subset of Q up to a Lebesgue null set. -/
def openCore (D:Set Point) : Set Point := ⋃ z∈D,rectangle z.1 z.2
lemma core_open (D:Set Point) : IsOpen (openCore D) :=
  isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>isOpen_Ioo.prod isOpen_Ioo))
lemma core_sub {D:Set Point} (hd:Down D) : openCore D⊆D := by
  intro z hz
  obtain ⟨x,hx⟩:=mem_iUnion.mp hz
  obtain ⟨hxd,h⟩:=mem_iUnion.mp hx
  exact hd x hxd z ⟨h.1.1,h.2.1⟩ h.1.2.le h.2.2.le
lemma core_down (D:Set Point) : Down (openCore D) := by
  intro z hz w hw h1 h2
  obtain ⟨x,hx⟩:=mem_iUnion.mp hz
  obtain ⟨hxd,h⟩:=mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxd,⟨⟨hw.1,h1.trans_lt h.1.2⟩,⟨hw.2,h2.trans_lt h.2.2⟩⟩⟩⟩

lemma subset_scaled_core {D:Set Point} (hQ:D⊆Q) {c:ℝ} (hc:1<c) : D⊆c • openCore D := by
  intro z hz
  have hcp:0<c:=zero_lt_one.trans hc
  have hp:=hQ hz
  have hx:0<z.1:=hp.1
  have hy:0<z.2:=hp.2
  let w:Point:=(z.1/c,z.2/c)
  have hw:w∈openCore D:=by
    apply mem_iUnion.mpr
    refine ⟨z,mem_iUnion.mpr ⟨hz,?_⟩⟩
    exact ⟨⟨div_pos hx hcp,(div_lt_iff₀ hcp).mpr (by nlinarith)⟩,
      ⟨div_pos hy hcp,(div_lt_iff₀ hcp).mpr (by nlinarith)⟩⟩
  exact ⟨w,hw,by ext <;> simp [w,smul_eq_mul] <;> field_simp [hcp.ne']⟩

lemma core_volume_eq {D:Set Point} (hQ:D⊆Q) (hd:Down D) (hfin:volume D≠∞) : volume (openCore D)=volume D := by
  have hcf:volume (openCore D)≠∞:=ne_top_of_le_ne_top hfin (measure_mono (core_sub hd))
  let C:ℝ:=(volume (openCore D)).toReal
  let A:ℝ:=(volume D).toReal
  have hC:0≤C:=ENNReal.toReal_nonneg
  have H:∀ r:ℝ,1<r → A≤r^2*C:=by
    intro r hr
    have H1:=measure_mono (μ:=(volume:Measure Point)) (subset_scaled_core hQ hr)
    have hdim:Module.finrank ℝ Point=2:=by simp [Point,Module.finrank_prod]
    letI : (volume:Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [Measure.addHaar_smul_of_nonneg volume (zero_le_one.trans hr.le),hdim] at H1
    have h2:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcf) H1
    simpa only [A,C,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg r)] using h2
  have hCA:C≤A:=ENNReal.toReal_mono hfin (measure_mono (core_sub hd))
  have he:C=A:=by
    apply le_antisymm hCA
    by_contra hn
    have hlt:C<A:=lt_of_not_ge hn
    have hCpos:0<C:=by
      by_contra h
      have e:C=0:=le_antisymm (le_of_not_gt h) hC
      have HH:=H 2 (by norm_num)
      rw [e] at HH hlt
      linarith
    let r:=Real.sqrt ((A+C)/(2*C))
    have hrat:1<(A+C)/(2*C):=(lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hr:1<r:=by
      dsimp [r]
      exact (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr (by nlinarith)
    have hr2:r^2=(A+C)/(2*C):=Real.sq_sqrt (zero_le_one.trans hrat.le)
    have HH:=H r hr
    rw [hr2,show (A+C)/(2*C)*C=(A+C)/2 by field_simp [hCpos.ne']] at HH
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' hcf hfin).mp he

lemma core_ae_eq_finite {D:Set Point} (hQ:D⊆Q) (hd:Down D) (hfin:volume D≠∞) : D=ᵐ[(volume:Measure Point)] openCore D := by
  have hsub:=core_sub hd
  have hvol:=core_volume_eq hQ hd hfin
  have H:=measure_inter_add_sdiff (μ:=(volume:Measure Point)) D (core_open D).measurableSet
  rw [inter_eq_right.mpr hsub,←hvol] at H
  have hnull:volume (D\openCore D)=0 := by
    have hf:volume (openCore D)≠∞:=ne_top_of_le_ne_top hfin (measure_mono hsub)
    exact (ENNReal.add_right_inj hf).mp (H.trans (add_zero _).symm)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
  exact propext ⟨fun h=>by by_contra hn; exact hz ⟨h,hn⟩,fun h=>hsub h⟩

/-- Any decreasing subset of the open quadrant, even if its null boundary
selection is not Borel, agrees a.e. with a Borel decreasing set. -/
theorem completed_domain_representative {D:Set Point} (hQ:D⊆Q) (hd:Down D) :
    ∃ E:Set Point,MeasurableSet E ∧ E⊆Q ∧ Down E ∧ D=ᵐ[(volume:Measure Point)] E := by
  let E: Set Point:=⋃ n:ℕ,openCore (exhaustion D n)
  have hdown:∀ n,Down (exhaustion D n) := by
    intro n x hx y hy h1 h2
    exact ⟨hd x hx.1 y hy h1 h2,⟨⟨hy.1,h1.trans_lt hx.2.1.2⟩,⟨hy.2,h2.trans_lt hx.2.2.2⟩⟩⟩
  have hae:∀ n:ℕ,exhaustion D n =ᵐ[(volume:Measure Point)] openCore (exhaustion D n) := by
    intro n
    have hfin:volume (exhaustion D n)≠∞:=ne_top_of_le_ne_top (domain_volume_finite (rectangle_domain (by positivity : 0<(n:ℝ)+1) (by positivity))) (measure_mono inter_subset_right)
    exact core_ae_eq_finite (fun _ hz=>hQ hz.1) (hdown n) hfin
  refine ⟨E,MeasurableSet.iUnion (fun _=>(core_open _).measurableSet),?_,?_,?_⟩
  · intro z hz
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    exact hQ (core_sub (hdown n) hn).1
  · intro z hz w hw h1 h2
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨n,core_down _ z hn w hw h1 h2⟩
  · rw [←exhaustion_union hQ]
    filter_upwards [ae_all_iff.mpr hae] with z hz
    exact propext ⟨fun h=>by obtain ⟨n,hn⟩:=mem_iUnion.mp h; exact mem_iUnion.mpr ⟨n, (Iff.of_eq (hz n)).mp hn⟩,
      fun h=>by obtain ⟨n,hn⟩:=mem_iUnion.mp h; exact mem_iUnion.mpr ⟨n,(Iff.of_eq (hz n)).mpr hn⟩⟩

/-- No Borel-boundary restriction is needed in the all-domain conclusion. -/
theorem all_completed_domain_bound {u v:Point→ℝ} {p q:ℝ} (hu:Weight u) (hv:Weight v) (hp:0<p) (hq:0<q)
    {C:ℝ≥0∞} (hc:C2 u v p q≤C) {D:Set Point} (hQ:D⊆Q) (hd:Down D) :
    (mass u D)^(1/q)≤C*(mass v D)^(1/p) := by
  obtain ⟨E,hE,hEQ,hEd,hae⟩:=completed_domain_representative hQ hd
  have H:mass u D=mass u E:=setLIntegral_congr hae
  have H':mass v D=mass v E:=setLIntegral_congr hae
  rw [H,H']
  exact (bounded_all_equiv hu hv hp hq C).mp hc E hE hEQ hEd


/-- The all-domain criterion without a Borel restriction. Every decreasing
set is Lebesgue measurable by completed_domain_representative. -/
def CompletedDomainBound (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞) : Prop :=
  ∀ D:Set Point,D⊆Q → Down D → (mass u D)^(1/q)≤C*(mass v D)^(1/p)

def BarzaCompletedDomainPrior : Prop :=
  ∀ (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞),Weight u → Weight v → 0<p → p≤q → C≠∞ →
    (CompletedDomainBound u v p q C ↔ Embedding u v p q C)

lemma completed_domain_equiv (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞) :
    AllDomainBound u v p q C ↔ CompletedDomainBound u v p q C := by
  constructor
  · intro H D hQ hd
    obtain ⟨E,hE,hEQ,hEd,hae⟩:=completed_domain_representative hQ hd
    have H1:mass u D=mass u E:=setLIntegral_congr hae
    have H2:mass v D=mass v E:=setLIntegral_congr hae
    rw [H1,H2]
    exact H E hE hEQ hEd
  · intro H D _ hQ hd
    exact H D hQ hd

lemma eq2_from_completed (prior:BarzaCompletedDomainPrior) : BarzaAllDomainPrior := by
  intro u v p q C hu hv hp hpq hC
  exact (completed_domain_equiv u v p q C).trans (prior u v p q C hu hv hp hpq hC)


/-- The actual supremum is unchanged even if all null-boundary selections
of bounded decreasing sets are included. -/
def AnyBoundedDomain (D:Set Point) : Prop := D⊆Q ∧ Down D ∧
  (∃ R:ℝ,0<R ∧ D⊆rectangle R R) ∧ volume D≠0

theorem completed_C2_sup (u v:Point→ℝ) (p q:ℝ) :
    (⨆ D:{D:Set Point//AnyBoundedDomain D},ENNReal.ofReal (domainRatio u v p q D.val))=C2 u v p q := by
  unfold C2
  apply le_antisymm
  · apply iSup_le
    intro D
    obtain ⟨hQ,hd,hb,hn⟩:=D.property
    obtain ⟨R,hR,hs⟩:=hb
    have hfin:volume D.val≠∞:=ne_top_of_le_ne_top (domain_volume_finite (rectangle_domain hR hR)) (measure_mono hs)
    have he: D.val=ᵐ[(volume:Measure Point)]openCore D.val:=core_ae_eq_finite hQ hd hfin
    have hcore:BoundedDomain (openCore D.val):=⟨(core_open _).measurableSet,(core_sub hd).trans hQ,core_down _,
      ⟨R,hR,(core_sub hd).trans hs⟩,by rw [core_volume_eq hQ hd hfin]; exact hn⟩
    have hratio:domainRatio u v p q D.val=domainRatio u v p q (openCore D.val):=by
      unfold domainRatio
      rw [show mass u D.val=mass u (openCore D.val) from setLIntegral_congr he,
        show mass v D.val=mass v (openCore D.val) from setLIntegral_congr he]
    rw [hratio]
    exact le_iSup (fun d:Domain=>ENNReal.ofReal (domainRatio u v p q d.val)) ⟨_,hcore⟩
  · apply iSup_le
    intro D
    exact le_iSup (fun d:{D:Set Point//AnyBoundedDomain D}=>ENNReal.ofReal (domainRatio u v p q d.val)) ⟨D.val,D.property.2⟩

end
end Barza
