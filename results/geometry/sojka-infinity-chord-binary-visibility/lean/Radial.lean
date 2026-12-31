import Data
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scalar radial reach along the indicated direction. At an interior site
the nonnegative ray suffices even if the radius is defined by a supremum
over all real parameters. -/
def reach (K : Set E) (p u : E) : Set ℝ := {t | 0 ≤ t ∧ p+t • u ∈ K}

noncomputable def rho (K : Set E) (p u : E) : ℝ := sSup (reach K p u)
noncomputable def rhoPlus (K : Set E) (p u : E) : ℝ := max (rho K p u) (rho K p (-u))
noncomputable def rhoMinus (K : Set E) (p u : E) : ℝ := min (rho K p u) (rho K p (-u))

theorem reach_compact {K : Set E} (hK : IsCompact K) (p u : E) (hu : ‖u‖=1) :
    IsCompact (reach K p u) := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hcl : IsClosed (reach K p u) :=
    (isClosed_le continuous_const continuous_id).inter
      (hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  refine (isCompact_Icc : IsCompact (Icc (0:ℝ) (R+‖p‖))).of_isClosed_subset hcl ?_
  intro t ht
  change 0 ≤ t ∧ p+t • u ∈ K at ht
  refine ⟨ht.1,?_⟩
  have hn : ‖t • u‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hu,mul_one]
  have hpt := hR _ ht.2
  have htri := norm_sub_le (p+t • u) p
  rw [show p+t • u-p=t • u by abel,hn] at htri
  linarith

theorem reach_zero {K : Set E} {p : E} (hp : p ∈ K) (u : E) : (0:ℝ) ∈ reach K p u := by
  simp [reach,hp]

theorem rho_mem {K : Set E} (hb : IsCompact K) {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) :
    rho K p u ∈ reach K p u :=
  (reach_compact hb p u hu).sSup_mem ⟨0,reach_zero hp u⟩

theorem reach_interval {K : Set E} (hb : IsCompact K) (hc : Convex ℝ K)
    {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) :
    reach K p u = Icc 0 (rho K p u) := by
  have hr := rho_mem hb hp hu
  apply Subset.antisymm
  · intro t ht
    exact ⟨ht.1,le_csSup ((reach_compact hb p u hu).bddAbove) ht⟩
  · intro t ht
    refine ⟨ht.1,?_⟩
    by_cases hz : rho K p u = 0
    · have htz : t=0 := by linarith [ht.1,ht.2]
      simpa [htz] using hp
    · have hrp : 0 < rho K p u := lt_of_le_of_ne hr.1 (Ne.symm hz)
      let b := t / rho K p u
      have hb0 : 0≤b := div_nonneg ht.1 hr.1
      have hb1 : b≤1 := (div_le_one hrp).2 ht.2
      have hm := hc hp hr.2 (sub_nonneg.mpr hb1) hb0 (show (1-b)+b=1 by ring)
      have hbr : b * rho K p u = t := by dsimp [b]; field_simp
      have he : (1-b) • p + b • (p+rho K p u • u)=p+t • u := by
        rw [smul_add,smul_smul,hbr]
        module
      rwa [he] at hm

theorem rho_all {K : Set E} (hb : IsCompact K) {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) :
    sSup {t : ℝ | p+t • u ∈ K} = rho K p u := by
  have hr := rho_mem hb hp hu
  have hmax : ∀ t : ℝ, p+t • u ∈ K → t≤rho K p u := by
    intro t ht
    by_cases h : 0≤t
    · exact le_csSup ((reach_compact hb p u hu).bddAbove) ⟨h,ht⟩
    · exact (le_of_not_ge h).trans hr.1
  apply le_antisymm
  · exact csSup_le ⟨0,by simpa using hp⟩ (fun t ht=>hmax t ht)
  · exact le_csSup ⟨rho K p u,fun t ht=>hmax t ht⟩ hr.2

theorem reflect_ray (p u : E) (t : ℝ) : p+p-(p+t • u)=p+t • (-u) := by
  module

theorem plus_membership {K : Set E} (hb : IsCompact K) (hc : Convex ℝ K)
    {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : 0≤t) :
    p+t • u ∈ K ∪ reflect p K ↔ t ≤ rhoPlus K p u := by
  have hn : ‖-u‖=1 := by simpa using hu
  have h1 := reach_interval hb hc hp hu
  have h2 := reach_interval hb hc hp hn
  change (p+t • u ∈ K ∨ p+p-(p+t • u) ∈ K) ↔ _
  rw [reflect_ray]
  have h1' : p+t • u ∈ K ↔ t≤rho K p u := by
    have hh := Set.ext_iff.mp h1 t
    simpa [reach,ht] using hh
  have h2' : p+t • (-u) ∈ K ↔ t≤rho K p (-u) := by
    have hh := Set.ext_iff.mp h2 t
    simpa [reach,ht] using hh
  rw [h1',h2',rhoPlus,le_max_iff]

theorem minus_membership {K : Set E} (hb : IsCompact K) (hc : Convex ℝ K)
    {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : 0≤t) :
    p+t • u ∈ K ∩ reflect p K ↔ t ≤ rhoMinus K p u := by
  have hn : ‖-u‖=1 := by simpa using hu
  have h1 := reach_interval hb hc hp hu
  have h2 := reach_interval hb hc hp hn
  change (p+t • u ∈ K ∧ p+p-(p+t • u) ∈ K) ↔ _
  rw [reflect_ray]
  have h1' : p+t • u ∈ K ↔ t≤rho K p u := by
    have hh := Set.ext_iff.mp h1 t
    simpa [reach,ht] using hh
  have h2' : p+t • (-u) ∈ K ↔ t≤rho K p (-u) := by
    have hh := Set.ext_iff.mp h2 t
    simpa [reach,ht] using hh
  rw [h1',h2',rhoMinus,le_min_iff]

theorem rhoPlus_nonneg {K : Set E} (hb : IsCompact K) {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) :
    0 ≤ rhoPlus K p u :=
  (rho_mem hb hp hu).1.trans (le_max_left _ _)
theorem rhoMinus_nonneg {K : Set E} (hb : IsCompact K) {p : E} (hp : p ∈ K) {u : E} (hu : ‖u‖=1) :
    0 ≤ rhoMinus K p u :=
  le_min (rho_mem hb hp hu).1 (rho_mem hb hp (show ‖-u‖=1 by simpa using hu)).1

theorem repr_ray {x p : E} (h : x≠p) :
    ∃ (u : E) (t : ℝ), ‖u‖=1 ∧ 0≤t ∧ x=p+t • u := by
  have hsub : x-p≠0 := sub_ne_zero.mpr h
  refine ⟨(‖x-p‖⁻¹ : ℝ) • (x-p),‖x-p‖,norm_smul_inv_norm hsub,norm_nonneg _,?_⟩
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsub),one_smul]
  abel

/-- Literal equivalence between the union observation and all positive
infinity-chord values on unit directions. -/
theorem plus_data_iff {K M : Set E} (hK : Body K) (hM : Body M)
    {p : E} (hpK : p∈K) (hpM : p∈M) :
    K∪reflect p K = M∪reflect p M ↔
      ∀ u:E, ‖u‖=1 → rhoPlus K p u = rhoPlus M p u := by
  constructor
  · intro h u hu
    have hk0 := rhoPlus_nonneg hK.compact hpK hu
    have hm0 := rhoPlus_nonneg hM.compact hpM hu
    have hk := (plus_membership hK.compact hK.convex hpK hu hk0).2 le_rfl
    have hm := (plus_membership hM.compact hM.convex hpM hu hm0).2 le_rfl
    rw [h] at hk
    rw [← h] at hm
    exact le_antisymm ((plus_membership hM.compact hM.convex hpM hu hk0).mp hk)
      ((plus_membership hK.compact hK.convex hpK hu hm0).mp hm)
  · intro h
    ext x
    by_cases hx : x=p
    · subst x
      exact iff_of_true (Or.inl hpK) (Or.inl hpM)
    · obtain ⟨u,t,hu,ht,rfl⟩ := repr_ray hx
      rw [plus_membership hK.compact hK.convex hpK hu ht,
        plus_membership hM.compact hM.convex hpM hu ht,h u hu]

theorem minus_data_iff {K M : Set E} (hK : Body K) (hM : Body M)
    {p : E} (hpK : p∈K) (hpM : p∈M) :
    K∩reflect p K = M∩reflect p M ↔
      ∀ u:E, ‖u‖=1 → rhoMinus K p u = rhoMinus M p u := by
  constructor
  · intro h u hu
    have hk0 := rhoMinus_nonneg hK.compact hpK hu
    have hm0 := rhoMinus_nonneg hM.compact hpM hu
    have hk := (minus_membership hK.compact hK.convex hpK hu hk0).2 le_rfl
    have hm := (minus_membership hM.compact hM.convex hpM hu hm0).2 le_rfl
    rw [h] at hk
    rw [← h] at hm
    exact le_antisymm ((minus_membership hM.compact hM.convex hpM hu hk0).mp hk)
      ((minus_membership hK.compact hK.convex hpK hu hm0).mp hm)
  · intro h
    ext x
    by_cases hx : x=p
    · subst x
      exact iff_of_true ⟨hpK,by simpa [reflect] using hpK⟩ ⟨hpM,by simpa [reflect] using hpM⟩
    · obtain ⟨u,t,hu,ht,rfl⟩ := repr_ray hx
      rw [minus_membership hK.compact hK.convex hpK hu ht,
        minus_membership hM.compact hM.convex hpM hu ht,h u hu]

variable {P Q : Type*} [Finite P] [Finite Q]

/-- Source's literal family: actual radial maxima/minima at the finite
specified sites of the competitors. -/
def RadialRealizes (p : P→E) (q : Q→E) (K M : Set E) : Prop :=
  Body M ∧ (∀ i, p i ∈ interior M ∧ ∀ u:E, ‖u‖=1 → rhoPlus K (p i) u = rhoPlus M (p i) u) ∧
  (∀ j, q j ∈ interior M ∧ ∀ u:E, ‖u‖=1 → rhoMinus K (q j) u = rhoMinus M (q j) u)

theorem source_bridge (p : P→E) (q : Q→E) {K M : Set E} (hK : Body K)
    (hp : ∀ i, p i ∈ interior K) (hq : ∀ j, q j ∈ interior K) :
    Realizes (measured p q K) M ↔ RadialRealizes p q K M := by
  constructor
  · rintro ⟨hM,hMp,hMq⟩
    exact ⟨hM,
      fun i=>⟨(hMp i).1,(plus_data_iff hK hM (interior_subset (hp i)) (interior_subset (hMp i).1)).mp (hMp i).2.symm⟩,
      fun j=>⟨(hMq j).1,(minus_data_iff hK hM (interior_subset (hq j)) (interior_subset (hMq j).1)).mp (hMq j).2.symm⟩⟩
  · rintro ⟨hM,hMp,hMq⟩
    exact ⟨hM,
      fun i=>⟨(hMp i).1,((plus_data_iff hK hM (interior_subset (hp i)) (interior_subset (hMp i).1)).mpr (hMp i).2).symm⟩,
      fun j=>⟨(hMq j).1,((minus_data_iff hK hM (interior_subset (hq j)) (interior_subset (hMq j).1)).mpr (hMq j).2).symm⟩⟩

end SOJ
