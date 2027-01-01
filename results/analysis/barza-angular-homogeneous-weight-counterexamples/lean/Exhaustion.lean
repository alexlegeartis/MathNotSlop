import SourceAngular
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

def AllDomainBound (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞) : Prop :=
  ∀ D:Set Point,MeasurableSet D → D⊆Q → Down D → (mass u D)^(1/q)≤C*(mass v D)^(1/p)

/-- The source Eq. (2) in its all-domain, division-free version, including
unbounded decreasing domains and extended integrals. -/
def BarzaAllDomainPrior : Prop :=
  ∀ (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞),Weight u → Weight v → 0<p → p≤q → C≠∞ →
    (AllDomainBound u v p q C ↔ Embedding u v p q C)

def exhaustion (D:Set Point) (n:ℕ) : Set Point := D ∩ rectangle ((n:ℝ)+1) ((n:ℝ)+1)
lemma exhaustion_mono (D:Set Point) : Monotone (exhaustion D) := by
  intro m n hmn z hz
  have hz1: z.1<(m:ℝ)+1:=hz.2.1.2
  have hz2: z.2<(m:ℝ)+1:=hz.2.2.2
  have H:(m:ℝ)+1≤(n:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hmn 1
  exact ⟨hz.1,⟨hz.2.1.1,hz1.trans_le H⟩,⟨hz.2.2.1,hz2.trans_le H⟩⟩
lemma exhaustion_meas {D:Set Point} (hD:MeasurableSet D) (n:ℕ) : MeasurableSet (exhaustion D n) :=
  hD.inter (measurableSet_Ioo.prod measurableSet_Ioo)
lemma exhaustion_union {D:Set Point} (hD:D⊆Q) : (⋃ n,exhaustion D n)=D := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    exact hn.1
  · intro hz
    have H:=hD hz
    obtain ⟨n,hn⟩:=exists_nat_gt (max z.1 z.2)
    exact mem_iUnion.mpr ⟨n,⟨hz,⟨H.1,by linarith [le_max_left z.1 z.2]⟩,⟨H.2,by linarith [le_max_right z.1 z.2]⟩⟩⟩

lemma mass_exhaustion {w:Point→ℝ} (hw:Measurable w) {D:Set Point} (hD:MeasurableSet D) (hQ:D⊆Q) :
    mass w D=⨆ n, mass w (exhaustion D n) := by
  classical
  let F:=fun z:Point=>ENNReal.ofReal (w z)
  have hm:∀ n,Measurable ((exhaustion D n).indicator F):=fun n=>hw.ennreal_ofReal.indicator (exhaustion_meas hD n)
  have hmo:Monotone (fun n=>(exhaustion D n).indicator F):=by
    intro i j hij z
    change (exhaustion D i).indicator F z≤(exhaustion D j).indicator F z
    by_cases hz:z∈exhaustion D i
    · rw [indicator_of_mem hz,indicator_of_mem (exhaustion_mono D hij hz)]
    · rw [indicator_of_notMem hz]; exact bot_le
  have he: D.indicator F = fun z=>⨆ n,(exhaustion D n).indicator F z := by
    funext z
    by_cases hz:z∈D
    · obtain ⟨n,hn⟩:=mem_iUnion.mp ((exhaustion_union hQ).symm ▸ hz)
      rw [indicator_of_mem hz]
      apply le_antisymm
      · exact le_iSup_of_le n (by rw [indicator_of_mem hn])
      · apply iSup_le
        intro n
        by_cases h:z∈exhaustion D n <;> simp [h]
    · rw [indicator_of_notMem hz]
      apply le_antisymm bot_le
      apply iSup_le
      intro n
      rw [indicator_of_notMem (fun hn=>hz hn.1)]
      exact le_rfl
  unfold mass
  change (∫⁻ z in D,F z)=⨆ n,∫⁻ z in exhaustion D n,F z
  rw [←lintegral_indicator hD,he,lintegral_iSup hm hmo]
  simp_rw [lintegral_indicator (exhaustion_meas hD _)]

lemma ennreal_rpow_iSup {f:ℕ→ℝ≥0∞} {r:ℝ} (hr:0<r) : (⨆ n,f n)^r=⨆ n,(f n)^r := by
  apply le_antisymm
  · apply (ENNReal.rpow_le_rpow_iff (inv_pos.mpr hr)).mp
    rw [ENNReal.rpow_rpow_inv hr.ne']
    apply iSup_le
    intro n
    apply (ENNReal.rpow_le_rpow_iff hr).mp
    rw [ENNReal.rpow_inv_rpow hr.ne']
    exact le_iSup (fun n=>(f n)^r) n
  · exact iSup_le fun n=>ENNReal.rpow_le_rpow (le_iSup f n) hr.le

lemma exhaustion_domain {D:Set Point} (hD:MeasurableSet D) (hQ:D⊆Q) (hd:Down D) (n:ℕ)
    (hn:volume (exhaustion D n)≠0) : BoundedDomain (exhaustion D n) := by
  have hR:0<(n:ℝ)+1:=by positivity
  have hr:=rectangle_domain hR hR
  refine ⟨exhaustion_meas hD n,fun _ hz=>hQ hz.1,?_,⟨(n:ℝ)+1,hR,inter_subset_right⟩,hn⟩
  intro x hx y hy h1 h2
  exact ⟨hd x hx.1 y hy h1 h2,hr.2.2.1 x hx.2 y hy h1 h2⟩

/-- The exhaustion from bounded to all decreasing domains is checked here,
not hidden inside the prior. -/
theorem bounded_all_equiv {u v:Point→ℝ} (hu:Weight u) (hv:Weight v) {p q:ℝ} (hp:0<p) (hq:0<q) (C:ℝ≥0∞) :
    C2 u v p q≤C ↔ AllDomainBound u v p q C := by
  constructor
  · intro hc D hD hQ hd
    have H:∀ n:ℕ,(mass u (exhaustion D n))^(1/q)≤C*(mass v (exhaustion D n))^(1/p) := by
      intro n
      by_cases hz:volume (exhaustion D n)=0
      · have he:(volume:Measure Point).restrict (exhaustion D n)=0:=Measure.restrict_eq_zero.mpr hz
        simp [mass,he,ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]
      · have hdb:=exhaustion_domain hD hQ hd n hz
        have he:ENNReal.ofReal (domainRatio u v p q (exhaustion D n))≤C :=
          (le_iSup (fun d:Domain=>ENNReal.ofReal (domainRatio u v p q d.val)) ⟨_,hdb⟩).trans hc
        rw [ratio_ennreal hu hv hp hq hdb] at he
        exact (ENNReal.div_le_iff (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hv.mass_nonzero hdb)) (one_div_nonneg.mpr hp.le)).ne' (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) (mass_finite_of_square hv.2.2 hdb))).mp he
    rw [mass_exhaustion hu.1 hD hQ,mass_exhaustion hv.1 hD hQ,ennreal_rpow_iSup (one_div_pos.mpr hq),ennreal_rpow_iSup (one_div_pos.mpr hp),ENNReal.mul_iSup]
    exact iSup_mono H
  · intro H
    unfold C2
    apply iSup_le
    intro D
    rw [ratio_ennreal hu hv hp hq D.property]
    exact (ENNReal.div_le_iff (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hv.mass_nonzero D.property)) (one_div_nonneg.mpr hp.le)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) (mass_finite_of_square hv.2.2 D.property))).mpr (H D.val D.property.1 D.property.2.1 D.property.2.2.1)

lemma eq2_from_all (prior:BarzaAllDomainPrior) : BarzaEq2Prior := by
  intro u v p q C hu hv hp hpq hC
  exact (bounded_all_equiv hu hv hp (hp.trans_le hpq) C).trans (prior u v p q C hu hv hp hpq hC)
end
end Barza
