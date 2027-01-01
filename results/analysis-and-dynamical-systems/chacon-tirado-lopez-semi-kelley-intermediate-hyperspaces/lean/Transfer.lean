import Hyperspace
namespace Spiral
open Set TopologicalSpace Filter
open scoped Topology
noncomputable section

def ncHomeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) : NonemptyCompacts A ≃ₜ NonemptyCompacts B :=
  (e.isEmbedding.nonemptyCompacts_map).toHomeomorphOfSurjective (by
    intro K
    refine ⟨K.map e.symm e.symm.continuous,?_⟩
    apply NonemptyCompacts.ext
    simp only [NonemptyCompacts.coe_map,Set.image_image]
    simp)

theorem ncHomeo_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (K : NonemptyCompacts A) : ncHomeo e K=K.map e e.continuous := rfl

theorem ncHomeo_order {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (K L : NonemptyCompacts A) :
    ncHomeo e K ≤ ncHomeo e L ↔ K≤L := by
  rw [ncHomeo_map,ncHomeo_map]
  change (e '' (K:Set A) ⊆ e '' (L:Set A)) ↔ (K:Set A)⊆L
  exact Set.image_subset_image_iff e.injective

theorem ncHomeo_connected {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (K : NonemptyCompacts A) :
    IsConnected (ncHomeo e K:Set B) ↔ IsConnected (K:Set A) := by
  rw [ncHomeo_map,NonemptyCompacts.coe_map]
  constructor
  · intro h
    have H := e.isInducing.isPreconnected_image (s:=(K:Set A))
    exact ⟨K.nonempty,H.mp h.isPreconnected⟩
  · intro h
    exact h.image _ e.continuous.continuousOn

def ccHomeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) : ConnectedCompacts A ≃ₜ ConnectedCompacts B :=
  (ncHomeo e).subtype (fun K => (ncHomeo_connected e K).symm)

theorem ccHomeo_order {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (K L : ConnectedCompacts A) :
    (ccHomeo e K).val≤(ccHomeo e L).val ↔ K.val≤L.val :=
  ncHomeo_order e _ _

theorem semikelley_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) : SemiKelleySpace A↔SemiKelleySpace B :=
  relSemi_iff (ccHomeo e) _ _ (ccHomeo_order e)

/-- All actual hyperspaces of the compact subspace X, not just the ambient
representation, inherit the proved obstruction. -/
def connectedMembers (Z : Type*) [TopologicalSpace Z] : Set (NonemptyCompacts Z) :=
  {K | IsConnected (K:Set Z)}

theorem no_intermediate_actual (Y : Set (NonemptyCompacts X)) (hCY : connectedMembers X⊆Y) :
    ¬ SemiKelleySpace Y := by
  let Y' := includeComp X '' Y
  have hC : Cset⊆Y' := by
    intro K hK
    have hR : K∈range (connectedImage X) := by rw [connectedImage_range]; exact hK
    obtain ⟨A,rfl⟩ := hR
    exact ⟨A.val,hCY A.property,rfl⟩
  have hF : Y'⊆Fullset := by
    rintro K ⟨A,hA,rfl⟩
    rintro p ⟨x,hx,rfl⟩
    exact x.property
  have e : Y≃ₜY' := (includeComp_embedding X).homeomorphImage Y
  exact fun h => no_intermediate_semikelley_space Y' hC hF ((semikelley_homeo e).mp h)

theorem full_actual_not_semikelley : ¬ SemiKelleySpace (NonemptyCompacts X) := by
  intro h
  exact no_intermediate_semikelley_space Fullset
    (fun _ h => h.2) subset_rfl ((semikelley_homeo fullHomeo).mp h)

/-- Exact sequence definition in Castañeda-Alvarado–Vidal-Escobar (2017). -/
def KelleySeqSpace (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ (p : Z) (A : ConnectedCompacts Z), p∈A.val →
    ∀ f : ℕ→Z, Tendsto f atTop (𝓝 p) →
      ∃ g : ℕ→ConnectedCompacts Z,
        (∀ n, f n∈(g n).val) ∧ Tendsto g atTop (𝓝 A)

/-- Exact neighborhood definition 3.4 in the 2021 source. -/
def KelleyOpenSpace (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ (p : Z) (A : ConnectedCompacts Z), p∈A.val →
    ∀ U : Set (ConnectedCompacts Z), IsOpen U → A∈U →
      ∃ W : Set Z, IsOpen W ∧ p∈W ∧ ∀ q∈W, ∃ B∈U, q∈B.val

theorem KelleySeq_to_open {Z : Type*} [MetricSpace Z] (h : KelleySeqSpace Z) :
    KelleyOpenSpace Z := by
  intro p A hp U hU hAU
  by_contra hW
  have H (n : ℕ) : ∃ q∈Metric.ball p (1/((n:ℝ)+1)), ¬∃ B∈U, q∈B.val := by
    by_contra hn
    apply hW
    refine ⟨Metric.ball p (1/((n:ℝ)+1)),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),?_⟩
    intro q hq
    by_contra hb
    exact hn ⟨q,hq,hb⟩
  let f (n : ℕ) := Classical.choose (H n)
  have hf (n : ℕ) := Classical.choose_spec (H n)
  have ht : Tendsto f atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N,?_⟩
    intro n hn
    have hfn : dist (f n) p<1/((n:ℝ)+1) := Metric.mem_ball.mp (hf n).1
    have hh : (N:ℝ)≤n := by exact_mod_cast hn
    apply hfn.trans
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    have hN' := (div_lt_iff₀ hε).mp hN
    nlinarith
  obtain ⟨g,hg,hgt⟩ := h p A hp f ht
  have He : ∀ᶠ n in atTop, g n∈U := hgt.eventually (hU.mem_nhds hAU)
  obtain ⟨N,hN⟩ := eventually_atTop.mp He
  exact (hf N).2 ⟨g N,hN N le_rfl,hg N⟩

theorem KelleySeq_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A≃ₜB) (h : KelleySeqSpace B) : KelleySeqSpace A := by
  intro p K hp f hf
  have hpk : e p∈(ccHomeo e K).val := by
    change e p∈K.val.map e e.continuous
    exact ⟨p,hp,rfl⟩
  obtain ⟨g,hg,hgt⟩ := h (e p) (ccHomeo e K) hpk (e ∘ f) ((show Tendsto e (𝓝 p) (𝓝 (e p)) from e.continuous.continuousAt).comp hf)
  refine ⟨(ccHomeo e).symm ∘ g,?_,?_⟩
  · intro n
    have H : e (f n)∈(ccHomeo e ((ccHomeo e).symm (g n))).val := by rw [Homeomorph.apply_symm_apply]; exact hg n
    change e (f n)∈((ccHomeo e).symm (g n)).val.map e e.continuous at H
    obtain ⟨x,hx,he⟩ := H
    have h' := e.injective he
    simpa [h'] using hx
  · simpa using ((show Tendsto (ccHomeo e).symm (𝓝 (ccHomeo e K)) (𝓝 ((ccHomeo e).symm (ccHomeo e K))) from (ccHomeo e).symm.continuous.continuousAt).comp hgt)

/-- The negative conclusion transfers to any homeomorphic realization of
the original continuum, with the connected subfamily mapped exactly. -/
theorem no_intermediate_homeomorphic {Z : Type*} [TopologicalSpace Z]
    (e : X≃ₜZ) (Y : Set (NonemptyCompacts Z)) (hCY : connectedMembers Z⊆Y) :
    ¬ SemiKelleySpace Y := by
  let Y' := (ncHomeo e) ⁻¹' Y
  have hC : connectedMembers X⊆Y' := by
    intro A hA
    exact hCY ((ncHomeo_connected e A).mpr hA)
  have ee : Y'≃ₜY := (ncHomeo e).subtype (fun _ => Iff.rfl)
  intro h
  exact no_intermediate_actual Y' hC ((semikelley_homeo ee).mpr h)

#print axioms no_intermediate_homeomorphic
#print axioms KelleySeq_to_open
end
end Spiral
