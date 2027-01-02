import Collapse
import Base
open Set Topology TopologicalSpace
namespace FGP.Collapse
noncomputable section
variable {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K]
  {B : Set Y} (p : B → K) (hp : Function.Surjective p)
lemma thin (hb : interior B=∅) : interior (range (i p hp)) = ∅ := by
  apply interior_eq_empty_iff_dense_compl.mpr
  have d := (onto p).denseRange.dense_image (cq p) (interior_eq_empty_iff_dense_compl.mp hb)
  exact d.mono (by rintro _ ⟨x,hx,rfl⟩; exact fun h => hx ((mem p hp x).mp h))
include hp in
lemma perfect [PerfectSpace Y] (hb : interior B=∅) : PerfectSpace (Space p) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro a
  obtain ⟨x,rfl⟩ := onto p a
  apply mem_closure_iff_nhdsWithin_neBot.mp
  by_cases hx : x∈B
  · have d := (onto p).denseRange.dense_image (cq p) (interior_eq_empty_iff_dense_compl.mp hb)
    apply Dense.mono _ d (q p x)
    rintro _ ⟨y,hy,rfl⟩ h
    exact hy ((single p hy h).symm ▸ hx)
  · have d := (onto p).denseRange.dense_image (cq p) (dense_compl_singleton x)
    apply Dense.mono _ d (q p x)
    rintro _ ⟨y,hy,rfl⟩ h
    exact hy (single p hx (Eq.symm h)).symm
variable (S : Y ≃ₜ Y) (hB : ∀ y, S y ∈ B ↔ y ∈ B) (f : K → K)
  (hs : ∀ b : B, p ⟨S b,(hB b).mpr b.property⟩ = f (p b))
lemma invmem (z : Space p) : F p S hB f hs z ∈ range (i p hp) ↔ z∈range (i p hp) := by
  obtain ⟨y,rfl⟩ := onto p z
  rw [comm,mem,mem,hB]
lemma surj : Function.Surjective (F p S hB f hs) := by
  intro z
  obtain ⟨y,rfl⟩ := onto p z
  exact ⟨q p (S.symm y),by rw [comm,S.apply_symm_apply]⟩
include hp in
lemma injF (hf : Function.Injective f) : Function.Injective (F p S hB f hs) := by
  intro a b e
  by_cases ha : a∈range (i p hp)
  · have hb := (invmem p hp S hB f hs b).mp (e ▸ (invmem p hp S hB f hs a).mpr ha)
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    rw [restrict,restrict] at e
    exact congrArg (i p hp) (hf (inj p hp e))
  · obtain ⟨x,rfl⟩ := onto p a
    obtain ⟨y,rfl⟩ := onto p b
    rw [comm,comm] at e
    exact congrArg (q p) (S.injective (single p (fun h => ha ((mem p hp x).mpr ((hB x).mp h))) e))
lemma powers (hd : DensePowers B S) : DensePowers (range (i p hp)) (F p S hB f hs) := by
  intro u hu h0 m hm
  choose v hv using fun j => onto p (u j)
  have he (j : ℤ) : v (j+1)∈B ↔ v j∈B := by
    rw [← mem p hp,← mem p hp,hv,hv,← hu j,invmem]
  have outside (j : ℤ) : v j∉B := by
    induction j using Int.induction_on with
    | zero => exact fun h => h0 (hv 0 ▸ (mem p hp _).mpr h)
    | succ n ih => exact fun h => ih ((he _).mp h)
    | pred n ih =>
      intro h
      apply ih
      have hh := (he _).mpr h
      simpa using hh
  have orbit : FullOrbit S v := by
    intro j
    apply single p (fun h => outside j ((hB _).mp h))
    rw [← comm p S hB f hs,hv,hv,hu j]
  have d : DenseRange (fun k : ℤ => v ((m:ℤ)*k)) := hd v orbit (outside 0) m hm
  have dc := (onto p).denseRange.comp d (cq p)
  simpa only [DenseRange,Function.comp_def,hv] using dc
end
end FGP.Collapse
