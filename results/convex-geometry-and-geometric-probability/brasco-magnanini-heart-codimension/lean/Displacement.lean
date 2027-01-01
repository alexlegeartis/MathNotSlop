import FoldMeasure
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def CompactCarrier (μ:Measure V) : Prop := ∃K:Set V,IsCompact K ∧ ∀ᵐx∂μ,x∈K

theorem integrable_cont {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    {f:V→ℝ} (hf:Continuous f) : Integrable f μ := by
  obtain ⟨K,hK,hae⟩:=hc
  have hi:IntegrableOn f K μ:=hf.continuousOn.integrableOn_compact hK
  unfold IntegrableOn at hi
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hi

theorem restrict_carrier (K:Set V) (hK:IsCompact K) : CompactCarrier ((volume:Measure V).restrict K) :=
  ⟨K,hK,ae_restrict_mem hK.isClosed.measurableSet⟩

abbrev Test (V:Type) [PseudoEMetricSpace V] := {f:V→ℝ // LipschitzWith 1 f}

def test0 : Test V := ⟨fun _=>0,LipschitzWith.of_dist_le_mul (by intro x y; simp)⟩

def observable (μ:Measure V) (A B:End V) (f:Test V) : ℝ :=
  ∫ x, f.val (A x)-f.val (B x)∂μ

def delta (μ:Measure V) (A B:End V) : ℝ :=
  sSup (Set.range fun f:Test V=>|observable μ A B f|)

def p (μ:Measure V) (A:End V) : ℝ := delta μ A 1
def moment (μ:Measure V) : ℝ := ∫ x,‖x‖∂μ

theorem moment_nonneg (μ:Measure V) : 0≤moment μ:=integral_nonneg (fun _=>norm_nonneg _)

theorem obs_integrable {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) (f:Test V) : Integrable (fun x=>f.val (A x)-f.val (B x)) μ :=
  integrable_cont hc ((f.property.continuous.comp A.continuous).sub (f.property.continuous.comp B.continuous))

theorem observable_bound {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) (f:Test V) : |observable μ A B f|≤‖A-B‖*moment μ := by
  have hpt(x:V):‖f.val (A x)-f.val (B x)‖≤‖A-B‖*‖x‖:=by
    have hh:=f.property.dist_le_mul (A x) (B x)
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans ((A-B).le_opNorm x)
  rw [observable,←Real.norm_eq_abs]
  calc
    ‖∫ x,f.val (A x)-f.val (B x)∂μ‖≤∫ x,‖f.val (A x)-f.val (B x)‖∂μ:=
      norm_integral_le_integral_norm _
    _ ≤∫ x,‖A-B‖*‖x‖∂μ:=integral_mono (obs_integrable hc A B f).norm
      ((integrable_cont hc continuous_norm).const_mul _) hpt
    _ = _ := by rw [integral_const_mul,moment]

theorem delta_bdd {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) : BddAbove (Set.range fun f:Test V=>|observable μ A B f|) :=
  ⟨‖A-B‖*moment μ,by rintro _ ⟨f,rfl⟩; exact observable_bound hc A B f⟩

theorem obs_le_delta {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) (f:Test V) : |observable μ A B f|≤delta μ A B :=
  le_csSup (delta_bdd hc A B) (Set.mem_range_self f)

theorem delta_upper {μ:Measure V} (A B:End V) (c:ℝ)
    (h:∀f:Test V,|observable μ A B f|≤c) : delta μ A B≤c :=
  csSup_le ⟨_,Set.mem_range_self (test0:Test V)⟩ (by rintro _ ⟨f,rfl⟩; exact h f)

theorem delta_nonneg {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) : 0≤delta μ A B := (abs_nonneg _).trans (obs_le_delta hc A B test0)

theorem delta_le_norm {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) : delta μ A B≤‖A-B‖*moment μ :=
  delta_upper A B _ (observable_bound hc A B)

theorem delta_symm (μ:Measure V) (A B:End V) : delta μ A B=delta μ B A := by
  unfold delta
  congr 1
  congr 1
  funext f
  have he:observable μ A B f=-(observable μ B A f):=by
    unfold observable
    rw [←integral_neg]
    congr 1
    funext x; ring
  rw [he,abs_neg]

theorem delta_triangle {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B C:End V) : delta μ A C≤delta μ A B+delta μ B C := by
  apply delta_upper A C
  intro f
  have h:observable μ A C f=observable μ A B f+observable μ B C f:=by
    unfold observable
    rw [←integral_add (obs_integrable hc A B f) (obs_integrable hc B C f)]
    congr 1
    funext x; ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (obs_le_delta hc A B f) (obs_le_delta hc B C f))

theorem delta_self (μ:Measure V) (A:End V) : delta μ A A=0 := by
  haveI : Nonempty (Test V):=⟨test0⟩
  simp [delta,observable,Set.range_const]

theorem p_one (μ:Measure V) : p μ (1:End V)=0:=delta_self μ 1
theorem p_nonneg {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) (A:End V):0≤p μ A:=
  delta_nonneg hc A 1

theorem p_abs_le {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) : |p μ A-p μ B|≤‖A-B‖*moment μ := by
  apply abs_le.mpr
  have ha:=delta_triangle hc A B (1:End V)
  have hb:=delta_triangle hc B A (1:End V)
  rw [delta_symm μ B A] at hb
  have h:=delta_le_norm hc A B
  unfold p
  constructor <;> linarith

theorem p_cont {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    Continuous (p μ) := by
  apply (show LipschitzWith (Real.toNNReal (moment μ)) (p μ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (moment_nonneg μ),mul_comm]
  exact p_abs_le hc A B

def Orth : Set (End V) := {A|∀x:V,‖A x‖=‖x‖}

theorem orth_lip {A:End V} (hA:A∈(Orth:Set (End V))) : LipschitzWith 1 A := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,←map_sub,hA]

theorem one_orth : (1:End V)∈Orth:=by intro x; rfl

theorem orth_mul {A B:End V} (hA:A∈Orth) (hB:B∈Orth) : A*B∈Orth:=by
  intro x; change ‖A (B x)‖=‖x‖; rw [hA,hB]

theorem R_orth (u:V) : R u∈Orth:=R_isometry u

def testComp (A:End V) (hA:A∈Orth) (f:Test V) : Test V :=
  ⟨f.val ∘ A,by simpa using f.property.comp (orth_lip hA)⟩

theorem p_mul_le {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A B:End V) (hA:A∈Orth) : p μ (A*B)≤p μ A+p μ B := by
  have h:delta μ (A*B) A≤p μ B:=by
    apply delta_upper
    intro f
    exact obs_le_delta hc B 1 (testComp A hA f)
  have ht:=delta_triangle hc (A*B) A 1
  unfold p at *
  linarith

theorem p_zero_tests {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) (A:End V)
    (hp:p μ A=0) (f:Test V) : (∫x,f.val (A x)∂μ)=∫x,f.val x∂μ := by
  have hb:=obs_le_delta hc A 1 f
  change |observable μ A 1 f|≤p μ A at hb
  rw [hp] at hb
  have hb':observable μ A 1 f=0:=abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  clear hb
  unfold observable at hb'
  have h₁:Integrable (fun x=>f.val (A x)) μ:=integrable_cont hc (f.property.continuous.comp A.continuous)
  have h₂:=integrable_cont hc f.property.continuous
  change (∫x,f.val (A x)-f.val x∂μ)=0 at hb'
  rw [integral_sub h₁ h₂,sub_eq_zero] at hb'
  exact hb'

theorem p_of_preserving {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ)
    (A:End V) (hA:Measure.map A μ=μ) : p μ A=0 := by
  apply le_antisymm _ (p_nonneg hc A)
  apply delta_upper
  intro f
  unfold observable
  have hi:Integrable (fun x=>f.val (A x)) μ:=integrable_cont hc (f.property.continuous.comp A.continuous)
  have hj:=integrable_cont hc f.property.continuous
  have he:=integral_map (μ:=μ) A.continuous.aemeasurable f.property.continuous.aestronglyMeasurable
  rw [hA] at he
  change |(∫x,f.val (A x)-f.val x∂μ)|≤0
  rw [integral_sub hi hj,←he,sub_self,abs_zero]

theorem p_reflection_bound (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (u:V) (a:ℝ) (hu:‖u‖=1) (hf:folds K u a) (hmean:(∫x in K,x∂volume)=0) :
    p ((volume:Measure V).restrict K) (R u) ≤ 4*(a*vol K) := by
  apply delta_upper
  intro f
  exact reflection_difference K hK hi u a hu hf hmean f.val f.property

end
end BM
