import KernelSplit
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace MaximalNorm

open Topology Set
attribute [local fun_prop] isoVal_continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a closed invariant subspace as an actual unit-group action. -/
def restrictOp (U : Submodule ℝ E) (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U)
    (g : G E) : Op U :=
  ((isoVal referenceNorm g).comp U.subtypeL).codRestrict U (fun x => hU g x x.property)

@[simp] lemma restrictOp_apply (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U)
    (g : G E) (x : U) : ((restrictOp U hU g x : U):E) = isoVal referenceNorm g x := rfl

lemma restrictOp_mul (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U) (g h : G E) :
    restrictOp U hU (g*h) = restrictOp U hU g * restrictOp U hU h := by
  ext x
  exact iso_action_mul g h x

lemma restrictOp_one (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U) :
    restrictOp U hU 1 = 1 := by ext x; rfl

def restrictUnit (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U)
    (g : G E) : (Op U)ˣ where
  val := restrictOp U hU g
  inv := restrictOp U hU g⁻¹
  val_inv := by rw [← restrictOp_mul,mul_inv_cancel,restrictOp_one]
  inv_val := by rw [← restrictOp_mul,inv_mul_cancel,restrictOp_one]

def restrictHom (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U) : G E →* G U where
  toFun g := ⟨restrictUnit U hU g, by
    intro x
    change ‖isoVal referenceNorm g (x:E)‖ = ‖(x:E)‖
    exact isoVal_preserves referenceNorm g x⟩
  map_one' := Subtype.ext (Units.ext (restrictOp_one U hU))
  map_mul' g h := Subtype.ext (Units.ext (restrictOp_mul U hU g h))

lemma restrictHom_continuous (U : Submodule ℝ E)
    (hU : ∀ g : G E, ∀ x ∈ U, isoVal referenceNorm g x ∈ U) :
    Continuous (restrictHom U hU) := by
  apply continuous_induced_rng.2
  let f : G E →* (Op U)ˣ := (IsoSubgroup referenceNorm).subtype.comp (restrictHom U hU)
  change Continuous f
  apply Continuous.of_coeHom_comp
  have hc : Continuous (isoVal (referenceNorm : EqNorm E)) := isoVal_continuous _
  apply continuous_iff_continuousAt.2
  intro g
  apply Metric.continuousAt_iff'.2
  intro ε hε
  filter_upwards [Metric.continuousAt_iff'.1 (hc.continuousAt (x:=g)) ε hε] with h hh
  have hn : ‖restrictOp U hU h - restrictOp U hU g‖ ≤
      ‖isoVal referenceNorm h - isoVal referenceNorm g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(isoVal referenceNorm h - isoVal referenceNorm g) (x:E)‖ ≤
      ‖isoVal referenceNorm h - isoVal referenceNorm g‖ * ‖(x:E)‖
    exact (isoVal referenceNorm h - isoVal referenceNorm g).le_opNorm x
  change dist (restrictOp U hU h) (restrictOp U hU g) < ε
  rw [dist_eq_norm] at hh ⊢
  exact hn.trans_lt hh

/-- Bounded block reconstruction along an actual topological direct sum. -/
def glueOp {N : Subgroup (G E)} (s : CanonicalSplit N) (a : Op s.F) (b : Op s.H) : Op E :=
  s.F.subtypeL.comp (a.comp s.pF) + s.H.subtypeL.comp (b.comp s.pH)

@[simp] lemma glueOp_apply {N : Subgroup (G E)} (s : CanonicalSplit N)
    (a : Op s.F) (b : Op s.H) (x : E) :
    glueOp s a b x = (a (s.pF x):E)+(b (s.pH x):E) := rfl

lemma glueOp_pF {N : Subgroup (G E)} (s : CanonicalSplit N)
    (a : Op s.F) (b : Op s.H) (x : E) :
    s.pF (glueOp s a b x)=a (s.pF x) := by
  rw [glueOp_apply,map_add,s.FF,s.FH,add_zero]

lemma glueOp_pH {N : Subgroup (G E)} (s : CanonicalSplit N)
    (a : Op s.F) (b : Op s.H) (x : E) :
    s.pH (glueOp s a b x)=b (s.pH x) := by
  rw [glueOp_apply,map_add,s.HF,s.HH,zero_add]

lemma glueOp_mul {N : Subgroup (G E)} (s : CanonicalSplit N)
    (a a' : Op s.F) (b b' : Op s.H) :
    glueOp s (a*a') (b*b') = glueOp s a b * glueOp s a' b' := by
  ext x
  change _ = glueOp s a b (glueOp s a' b' x)
  rw [glueOp_apply,glueOp_apply,glueOp_pF,glueOp_pH]
  rfl

lemma glueOp_one {N : Subgroup (G E)} (s : CanonicalSplit N) :
    glueOp s 1 1 = 1 := by
  ext x
  simpa using s.sum x

def glueUnit {N : Subgroup (G E)} (s : CanonicalSplit N)
    (a : G s.F) (b : G s.H) : (Op E)ˣ where
  val := glueOp s (isoVal referenceNorm a) (isoVal referenceNorm b)
  inv := glueOp s (isoVal referenceNorm a⁻¹) (isoVal referenceNorm b⁻¹)
  val_inv := by rw [← glueOp_mul,← map_mul,← map_mul,mul_inv_cancel,mul_inv_cancel,map_one,map_one,glueOp_one]
  inv_val := by rw [← glueOp_mul,← map_mul,← map_mul,inv_mul_cancel,inv_mul_cancel,map_one,map_one,glueOp_one]

def GoodPairs {N : Subgroup (G E)} (s : CanonicalSplit N) : Set (G s.F × G s.H) :=
  {z | ∀ x : E, ‖(glueUnit s z.1 z.2 : Op E) x‖=‖x‖}

lemma glueUnit_continuous {N : Subgroup (G E)} (s : CanonicalSplit N) :
    Continuous (fun z : G s.F × G s.H => glueUnit s z.1 z.2) := by
  apply Units.continuous_iff.2
  constructor
  · -- operator composition by fixed bounded maps is norm continuous
    change Continuous (fun z : G s.F × G s.H => glueOp s (isoVal referenceNorm z.1) (isoVal referenceNorm z.2))
    unfold glueOp
    fun_prop
  · change Continuous (fun z : G s.F × G s.H =>
      glueOp s (isoVal referenceNorm z.1⁻¹) (isoVal referenceNorm z.2⁻¹))
    unfold glueOp
    fun_prop

lemma goodPairs_closed {N : Subgroup (G E)} (s : CanonicalSplit N) :
    IsClosed (GoodPairs s) := by
  have h : GoodPairs s = ⋂ x : E, {z : G s.F × G s.H | ‖(glueUnit s z.1 z.2 : Op E) x‖=‖x‖} := by
    ext z; simp [GoodPairs]
  rw [h]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((continuous_evalOp x).comp (Units.continuous_val.comp (glueUnit_continuous s))).norm continuous_const

def glueIso {N : Subgroup (G E)} (s : CanonicalSplit N) (z : GoodPairs s) : G E :=
  ⟨glueUnit s z.val.1 z.val.2,z.property⟩

lemma glueIso_continuous {N : Subgroup (G E)} (s : CanonicalSplit N) : Continuous (glueIso s) := by
  apply continuous_induced_rng.2
  exact (glueUnit_continuous s).comp continuous_subtype_val

lemma glue_restrictions {N : Subgroup (G E)} (s : CanonicalSplit N)
    (hF : ∀ g : G E, ∀ x∈s.F, isoVal referenceNorm g x ∈ s.F)
    (hH : ∀ g : G E, ∀ x∈s.H, isoVal referenceNorm g x ∈ s.H) (g : G E) :
    glueUnit s (restrictHom s.F hF g) (restrictHom s.H hH g) = g.val := by
  apply Units.ext
  ext x
  change isoVal referenceNorm g (s.pF x:E) + isoVal referenceNorm g (s.pH x:E) = isoVal referenceNorm g x
  rw [← map_add,s.sum]

lemma good_pair_restrictions {N : Subgroup (G E)} (s : CanonicalSplit N)
    (hF : ∀ g : G E, ∀ x∈s.F, isoVal referenceNorm g x ∈ s.F)
    (hH : ∀ g : G E, ∀ x∈s.H, isoVal referenceNorm g x ∈ s.H) (z : GoodPairs s) :
    restrictHom s.F hF (glueIso s z) = z.val.1 ∧ restrictHom s.H hH (glueIso s z) = z.val.2 := by
  constructor
  · apply Subtype.ext; apply Units.ext
    ext x
    change (isoVal referenceNorm z.val.1 (s.pF x):E) + (isoVal referenceNorm z.val.2 (s.pH x):E) =
      (isoVal referenceNorm z.val.1 x:E)
    rw [s.FF,s.HF,map_zero,ZeroMemClass.coe_zero,add_zero]
  · apply Subtype.ext; apply Units.ext
    ext x
    change (isoVal referenceNorm z.val.1 (s.pF x):E) + (isoVal referenceNorm z.val.2 (s.pH x):E) =
      (isoVal referenceNorm z.val.2 x:E)
    rw [s.FH,s.HH,map_zero,ZeroMemClass.coe_zero,zero_add]

lemma finiteSpace_iso_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : CompactSpace (G V) := by
  apply isCompact_univ_iff.1
  let K := Metric.closedBall (0:Op V) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact (K ×ˢ (MulOpposite.op '' K)) := hK.prod (hK.image MulOpposite.continuous_op)
  apply ((isoPair_closed_embedding referenceNorm).isCompact_preimage hS).of_isClosed_subset isClosed_univ
  intro g _
  change isoVal referenceNorm g ∈ K ∧ MulOpposite.op (isoVal referenceNorm g⁻¹) ∈ MulOpposite.op '' K
  exact ⟨by simpa [K,Metric.mem_closedBall,dist_eq_norm] using reference_iso_bound g,
    ⟨isoVal referenceNorm g⁻¹,by simpa [K,Metric.mem_closedBall,dist_eq_norm] using reference_iso_bound g⁻¹,rfl⟩⟩

lemma restriction_range_closed {N : Subgroup (G E)} (s : CanonicalSplit N)
    (hF : ∀ g : G E, ∀ x∈s.F, isoVal referenceNorm g x ∈ s.F)
    (hH : ∀ g : G E, ∀ x∈s.H, isoVal referenceNorm g x ∈ s.H) :
    IsClosed (Set.range (restrictHom s.H hH)) := by
  letI : FiniteDimensional ℝ s.F := s.finF
  letI : CompactSpace (G s.F) := finiteSpace_iso_compact
  have heq : Set.range (restrictHom s.H hH) = Prod.snd '' GoodPairs s := by
    ext b; constructor
    · rintro ⟨g,rfl⟩
      refine ⟨(restrictHom s.F hF g,restrictHom s.H hH g), ?_, rfl⟩
      intro x
      rw [glue_restrictions s hF hH g]
      exact isoVal_preserves referenceNorm g x
    · rintro ⟨z,hz,rfl⟩
      exact ⟨glueIso s ⟨z,hz⟩,(good_pair_restrictions s hF hH ⟨z,hz⟩).2⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (goodPairs_closed s)

theorem compact_from_restriction {N : Subgroup (G E)} (s : CanonicalSplit N)
    (hF : ∀ g : G E, ∀ x∈s.F, isoVal referenceNorm g x ∈ s.F)
    (hH : ∀ g : G E, ∀ x∈s.H, isoVal referenceNorm g x ∈ s.H)
    (hc : IsCompact (Set.range (restrictHom s.H hH))) :
    IsCompact (Set.univ : Set (G E)) := by
  letI : FiniteDimensional ℝ s.F := s.finF
  letI : CompactSpace (G s.F) := finiteSpace_iso_compact
  have hP : IsCompact ((univ : Set (G s.F)) ×ˢ Set.range (restrictHom s.H hH)) :=
    isCompact_univ.prod hc
  have hsub : GoodPairs s ⊆ (univ : Set (G s.F)) ×ˢ Set.range (restrictHom s.H hH) := by
    intro z hz
    exact ⟨trivial,⟨glueIso s ⟨z,hz⟩,(good_pair_restrictions s hF hH ⟨z,hz⟩).2⟩⟩
  have hg : IsCompact (GoodPairs s) := hP.of_isClosed_subset (goodPairs_closed s) hsub
  haveI : CompactSpace (GoodPairs s) := isCompact_iff_compactSpace.mp hg
  have heq : Set.range (glueIso s) = univ := by
    apply Set.eq_univ_of_forall
    intro g
    have hh : (restrictHom s.F hF g,restrictHom s.H hH g) ∈ GoodPairs s := by
      intro x
      rw [glue_restrictions s hF hH g]
      exact isoVal_preserves referenceNorm g x
    refine ⟨⟨_,hh⟩,Subtype.ext ?_⟩
    exact glue_restrictions s hF hH g
  rw [← heq]
  exact isCompact_range (glueIso_continuous s)

end MaximalNorm

