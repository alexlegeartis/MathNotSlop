import Projective
import Segment
namespace CubeFacet
noncomputable section

lemma update_cube (u : V3) (hu : u∈StdCube) (j : Fin 3) {v : ℝ} (hv : -1≤v ∧ v≤1) :
    Function.update u j v∈StdCube := by
  intro i
  by_cases h : i=j
  · subst i
    simpa using hv
  · simpa [Function.update_of_ne h] using hu i

lemma vertex_preimage {A : Fin 7→V} {b : Fin 7→ℝ}
    (Q : PosProjectivity (FaceAt A b 0)) {p : V} (hp : Vertex A b p) {u : V3}
    (hu : u∈StdCube) {c : ℝ} (hc : 0<c) (he : Q.L (hom3 u)=c • hom4 p) :
    ∃ B : Bits, stdCorner B=u := by
  have ends (j : Fin 3) : u j= -1 ∨ u j=1 := by
    by_contra! h
    obtain ⟨hlo,hhi⟩ := hu j
    have hl : -1<u j := lt_of_le_of_ne hlo (Ne.symm h.1)
    have hh : u j<1 := lt_of_le_of_ne hhi h.2
    let s := (u j+1)/2
    have hs : 0<s := by dsimp [s]; linarith
    have ht : s<1 := by dsimp [s]; linarith
    let up := Function.update u j 1
    let um := Function.update u j (-1)
    have hup : up∈StdCube := update_cube u hu j (by norm_num)
    have hum : um∈StdCube := update_cube u hu j (by norm_num)
    have hcomb : u=s • up+(1-s) • um := by
      funext i
      by_cases hi : i=j
      · subst i
        simp [up,um,s]
        ring
      · simp [up,um,Function.update_of_ne hi]
        ring
    obtain ⟨p₁,hp₁,c₁,hc₁,he₁⟩ := Q.image up hup
    obtain ⟨p₂,hp₂,c₂,hc₂,he₂⟩ := Q.image um hum
    have hne : p₁≠p₂ := by
      intro hh
      subst p₂
      have huu := proj_same_output Q.inj hc₁.ne' hc₂.ne' he₁ he₂
      have hcoord := congrFun huu j
      norm_num [up,um] at hcoord
    have H : c • hom4 p=(s*c₁) • hom4 p₁+((1-s)*c₂) • hom4 p₂ := by
      rw [← he,hcomb,hom3_combo,map_add,map_smul,map_smul,he₁,he₂,smul_smul,smul_smul]
    obtain ⟨r,hr,hr',hpcomb⟩ := Pullback.segment hc₁ hc₂ hc hs ht H
    exact hne (vertex_convex_comb hp hp₁.1 hp₂.1 hr hr' hpcomb)
  classical
  refine ⟨fun j => decide (u j=1),?_⟩
  funext j
  rcases ends j with hh|hh
  · norm_num [stdCorner,hh]
  · norm_num [stdCorner,hh]

-- Marked vertex-facet incidences, with all seven facet labels identified.
abbrev VertSet (A : Fin 7→V) (b : Fin 7→ℝ) := {x : V // Vertex A b x}

def SameMarked (A : Fin 7→V) (b : Fin 7→ℝ) : Prop :=
  ∃ e : VertSet A₀ b₀ ≃ VertSet A b,
    ∀ x i, i∈active A₀ b₀ x.val ↔ i∈active A b (e x).val

structure MarkedData (A : Fin 7→V) (b : Fin 7→ℝ) where
  c : Bits→V
  c_inj : Function.Injective c
  c_vertex : ∀ u, Vertex A b (c u)
  c_active : ∀ u i, i∈active A b (c u) ↔ Mask u i
  q : V
  q_vertex : Vertex A b q
  q_active : ∀ i, i∈active A b q ↔ i=1 ∨ i=2 ∨ i=3 ∨ i=4

lemma transfer_data {A : Fin 7→V} {b : Fin 7→ℝ} (H : SameMarked A b) : Nonempty (MarkedData A b) := by
  obtain ⟨e,he⟩ := H
  refine ⟨⟨fun u => (e ⟨corner u,corner_vertex u⟩).val,?_,?_,?_,
    (e ⟨apex,apex_vertex⟩).val,?_,?_⟩⟩
  · intro u v huv
    exact corner_injective (congrArg Subtype.val (e.injective (Subtype.ext huv)))
  · intro u
    exact (e ⟨corner u,corner_vertex u⟩).property
  · intro u i
    exact (he ⟨corner u,corner_vertex u⟩ i).symm.trans (corner_active u i)
  · exact (e ⟨apex,apex_vertex⟩).property
  · intro i
    exact (he ⟨apex,apex_vertex⟩ i).symm.trans (apex_active i)

lemma marked_face_mem {A : Fin 7→V} {b : Fin 7→ℝ} (M : MarkedData A b) :
    ∀ u, M.c u∈FaceAt A b 0 := by
  intro u
  exact ⟨(M.c_vertex u).1,mem_active.mp ((M.c_active u 0).mpr (by unfold Mask; exact Or.inl rfl))⟩

end
end CubeFacet
