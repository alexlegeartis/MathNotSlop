import Large
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Clopen
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def Branch (P : ℝ) (T : Set ℝ) : Set ℝ := {p | p∈Icc (1:ℝ) P ∧ ∃ q∈T, OptVolume Ω p q}
def Left (P : ℝ) := Branch P (Iic V0)
def Right (P : ℝ) := Branch P (Ici V1)

/-- II-2325 draft specialized to the exact CS optimal-volume compactness. -/
theorem branch_closed (priorJ : PolygonJordanInput) (priorD : DiskInput)
    (priorC : CSCompactInput) (P : ℝ) {T : Set ℝ} (hT : IsClosed T) : IsClosed (Branch P T) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u p hu hp
  have us : ∀ i, u i∈Icc (1:ℝ) P := fun i=>(hu i).1
  have ps : p∈Icc (1:ℝ) P := isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall us)
  choose v vt vo using (fun i=>(hu i).2)
  obtain ⟨q,φ,hφ,hq,hlim⟩ := priorC Ω (Ω_jordan priorJ) frontier_measure_zero no_necks (Ω_nonBall priorD)
    u v p (fun n=>(us n).1) ps.1 hp vo
  exact ⟨ps,q,hT.mem_of_tendsto hlim (Eventually.of_forall fun i=>vt (φ i)),hq⟩

/-- VI-2322 draft: a connected parameter interval cannot be covered by
    separated closed left and right branches. -/
theorem interval_cross {P : ℝ} (hP : 1 < P) {L R : Set ℝ}
    (cl : IsClosed L) (cr : IsClosed R) (cover : Icc 1 P ⊆ L ∪ R)
    (lo : (1:ℝ) ∉ R) (hi : P ∉ L) :
    ∃ p ∈ Ioo (1:ℝ) P, p ∈ L ∧ p ∈ R := by
  have a : (1:ℝ) ∈ Icc 1 P := ⟨le_rfl, hP.le⟩
  have b : P ∈ Icc 1 P := ⟨hP.le, le_rfl⟩
  obtain ⟨p, hp, hl, hr⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected (Icc (1:ℝ) P) from isPreconnected_Icc)
    L R cl cr cover ⟨1,a,(show (1:ℝ)∈L ∨ (1:ℝ)∈R from cover a).resolve_right lo⟩ ⟨P,b,(show P∈L ∨ P∈R from cover b).resolve_left hi⟩
  exact ⟨p, ⟨lt_of_le_of_ne hp.1 (fun e => lo (e.symm ▸ hr)),
    lt_of_le_of_ne hp.2 (fun e => hi (e ▸ hl))⟩, hl, hr⟩

theorem crossover (priorJ : PolygonJordanInput) (priorP : PolygonPerimInput)
    (priorD : DiskInput) (priorI : IsoInput) (priorE : CSExistInput)
    (priorC : CSCompactInput) (priorL : LSExtremesInput) (priorU : LSUniquenessInput) :
    ∃ p>1, ∃ E F, Cheeger Ω p E ∧ Cheeger Ω p F ∧ area E≤V0 ∧ V1≤area F := by
  have hΩ : Adm Ω Ω := Ω_adm priorJ priorP
  have hA : 0<area Ω := area_pos hΩ
  obtain ⟨H,hH⟩ := (priorE Ω Ω_open Ω_bounded hA 1 le_rfl).1
  have ⟨h0,h1⟩ := endpoints_min priorJ priorD priorL
  obtain ⟨P,hP,hLarge⟩ := large_volume priorI hΩ h1 hH
  have low {E : Set Point} (hE : Cheeger Ω 1 E) : area E<V0 := low_volume priorJ priorD priorI priorU h0 hE
  have hcover : Icc (1:ℝ) P ⊆ Left P ∪ Right P := by
    intro p hp
    obtain ⟨E,hE⟩ := (priorE Ω Ω_open Ω_bounded hA p hp.1).1
    by_cases h : p=1
    · subst p
      exact Or.inl ⟨hp,area E,(low hE).le,⟨E,hE,rfl⟩⟩
    · rcases no_intermediate priorI h0 h1 (lt_of_le_of_ne hp.1 (Ne.symm h)) hE with hl|hr
      · exact Or.inl ⟨hp,area E,hl,⟨E,hE,rfl⟩⟩
      · exact Or.inr ⟨hp,area E,hr,⟨E,hE,rfl⟩⟩
  have hlow : (1:ℝ)∉Right P := by
    rintro ⟨_,q,hq,E,hE,he⟩
    change V1≤q at hq
    have H := low hE
    linarith [V0_lt_V1]
  have hhigh : P∉Left P := by
    rintro ⟨_,q,hq,E,hE,he⟩
    change q≤V0 at hq
    have H := hLarge E hE
    linarith [V0_lt_V1]
  obtain ⟨p,hp,hl,hr⟩ := interval_cross hP
    (branch_closed priorJ priorD priorC P isClosed_Iic)
    (branch_closed priorJ priorD priorC P isClosed_Ici)
    hcover hlow hhigh
  obtain ⟨_,v,hv,E,hE,he⟩ := hl
  obtain ⟨_,w,hw,F,hF,hf⟩ := hr
  exact ⟨p,hp.1,E,F,hE,hF,(by rw [he]; exact hv),(by rw [hf]; exact hw)⟩

end
end CS
