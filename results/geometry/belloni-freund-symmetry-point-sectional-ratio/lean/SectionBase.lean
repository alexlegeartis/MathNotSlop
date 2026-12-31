import Core
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- Coordinate products have the actual product Lebesgue measure. The chosen
-- hyperplane is orthogonal to the last coordinate in the Euclidean coordinates.
instance xHaar (m : ℕ) : IsAddHaarMeasure (volume : Measure (X m)) :=
  isAddHaarMeasure_volume_pi (Fin m)
instance hHaar (m d : ℕ) : IsAddHaarMeasure (volume : Measure (H m d)) := by
  change IsAddHaarMeasure ((volume : Measure (X m)).prod (volume : Measure (X d)))
  infer_instance

def slice {E : Type*} (K : Set (E×ℝ)) (s : ℝ) : Set E := {x | (x,s)∈K}

def vol {E : Type*} [MeasureSpace E] (S : Set E) : ℝ := volume.real S

theorem vol_nonneg {E : Type*} [MeasureSpace E] (S : Set E) : 0≤vol S := ENNReal.toReal_nonneg

theorem vol_mono {E : Type*} [TopologicalSpace E] [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S T : Set E} (h : S⊆T) (ht : IsCompact T) : vol S≤vol T :=
  measureReal_mono h ht.measure_ne_top

theorem vol_pos_of_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {S : Set E} (h : Body S) : 0<vol S :=
  ENNReal.toReal_pos (ne_of_gt (measure_pos_of_nonempty_interior volume h.2.2)) h.1.measure_ne_top

theorem section_compact {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set (E×ℝ)} (hK : IsCompact K) (s : ℝ) : IsCompact (slice K s) := by
  have he : slice K s=Prod.fst '' (K∩{p | p.2=s}) := by
    ext x
    constructor
    · intro hx; exact ⟨(x,s),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨p,⟨hp,he⟩,rfl⟩
      change (p.1,s)∈K
      change p.2=s at he
      rw [←he]
      exact hp
  rw [he]
  exact (hK.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem section_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set (E×ℝ)}
    (hK : Convex ℝ K) (s : ℝ) : Convex ℝ (slice K s) := by
  intro x hx y hy a b ha hb hab
  have h := hK hx hy ha hb hab
  change (a • x+b • y,a*s+b*s)∈K at h
  have hs : a*s+b*s=s := by nlinarith [congrArg (·*s) hab]
  rw [hs] at h
  exact h

theorem section_interior {E : Type*} [TopologicalSpace E] {K : Set (E×ℝ)} {p : E×ℝ}
    (hp : p∈interior K) : p.1∈interior (slice K p.2) := by
  let f : E→E×ℝ := fun x=>(x,p.2)
  have hc : Continuous f := continuous_id.prodMk continuous_const
  have hs : f ⁻¹' interior K⊆slice K p.2 := by
    intro x h
    change (x,p.2)∈K
    exact interior_subset (show (x,p.2)∈interior K from h)
  have ho : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hc
  exact interior_mono hs (by rw [ho.interior_eq]; exact hp)

def rootSection (m d : ℕ) (K : Set (Space m d)) (s : ℝ) : ℝ :=
  (vol (slice K s))^(1/((m+d:ℕ):ℝ))

def rootMax (m d : ℕ) (K : Set (Space m d)) : ℝ :=
  sSup (Set.range (rootSection m d K))

def ratio (m d : ℕ) (K : Set (Space m d)) (p : Space m d) : ℝ :=
  rootSection m d K p.2/rootMax m d K

def lower (α : ℝ) : ℝ := 2*α/(1+α)

theorem root_nonneg (m d : ℕ) (K : Set (Space m d)) (s : ℝ) :
    0≤rootSection m d K s := Real.rpow_nonneg (vol_nonneg _) _

theorem root_mono {m d : ℕ} {S T : Set (H m d)} (h : S⊆T) (ht : IsCompact T) :
    (vol S)^(1/((m+d:ℕ):ℝ))≤(vol T)^(1/((m+d:ℕ):ℝ)) :=
  Real.rpow_le_rpow (vol_nonneg _) (vol_mono h ht) (by positivity)

theorem root_range_bdd {m d : ℕ} {K : Set (Space m d)} (hK : IsCompact K) :
    BddAbove (range (rootSection m d K)) := by
  refine ⟨(vol (Prod.fst '' K))^(1/((m+d:ℕ):ℝ)),?_⟩
  rintro r ⟨s,rfl⟩
  exact root_mono (fun x hx=>⟨(x,s),hx,rfl⟩) (hK.image continuous_fst)

theorem root_le_max {m d : ℕ} {K : Set (Space m d)} (hK : IsCompact K) (s : ℝ) :
    rootSection m d K s≤rootMax m d K :=
  le_csSup (root_range_bdd hK) (mem_range_self s)

theorem rootMax_pos {m d : ℕ} {K : Set (Space m d)} (hK : Body K) :
    0<rootMax m d K := by
  obtain ⟨p,hp⟩ := hK.2.2
  have hb : Body (slice K p.2) :=
    ⟨section_compact hK.1 p.2,section_convex hK.2.1 p.2,⟨p.1,section_interior hp⟩⟩
  have hpos : 0<rootSection m d K p.2 := Real.rpow_pos_of_pos (vol_pos_of_body hb) _
  exact hpos.trans_le (root_le_max hK.1 p.2)

theorem ratio_nonneg {m d : ℕ} {K : Set (Space m d)} (hK : Body K) (p : Space m d) :
    0≤ratio m d K p := div_nonneg (root_nonneg _ _ _ _) (rootMax_pos hK).le

theorem ratio_le_one {m d : ℕ} {K : Set (Space m d)} (hK : Body K) (p : Space m d) :
    ratio m d K p≤1 := (div_le_one (rootMax_pos hK)).mpr (root_le_max hK.1 p.2)

theorem root_empty {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)} {s : ℝ}
    (h : ¬∃ p∈K,p.2=s) : rootSection m d K s=0 := by
  have he : slice K s=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h ⟨(x,s),hx,rfl⟩
  have hp : 0<1/((m+d:ℕ):ℝ) := one_div_pos.mpr (by exact_mod_cast hD)
  unfold rootSection
  rw [he]
  change (vol (∅ : Set (H m d)))^(1/((m+d:ℕ):ℝ))=0
  have he0 : vol (∅ : Set (H m d))=0 := by simp [vol,Measure.real]
  rw [he0,Real.zero_rpow hp.ne']

-- When a maximal slice among heights of points in K is given, it is exactly
-- the all-real-height supremum, because every other slice is empty.
theorem rootMax_eq_of_max {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)}
    (hK : Body K) {y : Space m d} (hy : y∈K)
    (hmax : ∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2) :
    rootMax m d K=rootSection m d K y.2 := by
  apply le_antisymm _ (root_le_max hK.1 y.2)
  apply csSup_le (range_nonempty _)
  rintro r ⟨s,rfl⟩
  by_cases h : ∃ p∈K,p.2=s
  · obtain ⟨p,hp,he⟩ := h
    rw [←he]
    exact hmax p hp
  · rw [root_empty hD h]
    exact root_nonneg m d K y.2

-- Published Belloni--Freund Theorem 3, p.66: every point's rooted slice
-- divided by the maximal parallel slice is at least 2 sym(x,K)/(1+sym(x,K)).
-- Its maximum is expressed by an attained maximizing parallel slice.
def BelloniFreundThm3 : Prop :=
  ∀ (m d : ℕ) (K : Set (Space m d)) (p : Space m d),0<m+d → Body K → p∈K →
    ∃ y∈K,(∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2) ∧
      lower (symAt K p)≤rootSection m d K p.2/rootSection m d K y.2

theorem lower_bound (prior : BelloniFreundThm3) {m d : ℕ} (hD : 0<m+d)
    {K : Set (Space m d)} (hK : Body K) {p : Space m d} (hp : p∈K) :
    lower (symAt K p)≤ratio m d K p := by
  obtain ⟨y,hy,hmax,hbound⟩ := prior m d K p hD hK hp
  unfold ratio
  rw [rootMax_eq_of_max hD hK hy hmax]
  exact hbound

theorem section_finrank (m d : ℕ) : Module.finrank ℝ (H m d)=m+d := by
  simp [H,X,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]

theorem ambient_finrank (m d : ℕ) : Module.finrank ℝ (Space m d)=m+d+1 := by
  simp [Space,Module.finrank_prod,section_finrank]

def cube (d : ℕ) (w : ℝ) : Set (X d) := Icc (fun _=>-w) (fun _=>w)

theorem cube_compact (d : ℕ) (w : ℝ) : IsCompact (cube d w) := isCompact_Icc

theorem cube_vol {w : ℝ} (hw : 0≤w) (d : ℕ) : vol (cube d w)=(2*w)^d := by
  unfold vol Measure.real cube
  rw [Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (show 0≤w-(-w) from by linarith),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  ring

theorem vol_prod_cube {m d : ℕ} {A : Set (X m)} {w : ℝ} (hw : 0≤w) :
    vol (A ×ˢ cube d w)=vol A*(2*w)^d := by
  change ((volume : Measure (X m)).prod (volume : Measure (X d))).real (A ×ˢ cube d w)=_
  rw [measureReal_prod_prod]
  change vol A*vol (cube d w)=_
  rw [cube_vol hw d]

theorem scale_vol {m d : ℕ} {c : ℝ} (hc : 0≤c) (S : Set (H m d)) :
    vol (c • S)=c^(m+d)*vol S := by
  unfold vol Measure.real
  rw [addHaar_smul_of_nonneg volume hc,section_finrank,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hc _)]

#print axioms rootMax_pos
#print axioms lower_bound
#print axioms cube_vol
#print axioms scale_vol
end
end BF
