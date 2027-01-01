import Example
namespace CubeFacet
noncomputable section

abbrev Bits := Fin 3 → Bool

lemma fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide

def zBit (u : Bits) : ℝ := if u 2 then 1 else -1
def corner (u : Bits) : V :=
  mk4 (if u 0 then 1-zBit u/2 else -1) (if u 1 then 1 else -1) (zBit u) (-1)

def Mask (u : Bits) (i : Fin 7) : Prop :=
  i=0 ∨ (i=1 ∧ u 0=true) ∨ (i=2 ∧ u 1=true) ∨
    (i=3 ∧ u 0=false) ∨ (i=4 ∧ u 1=false) ∨
    (i=5 ∧ u 2=true) ∨ (i=6 ∧ u 2=false)

lemma corner_mem (u : Bits) : corner u∈FaceAt A₀ b₀ 0 := by
  rw [F_coord]
  cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
    norm_num [corner,zBit,h0,h1,h2]

lemma corner_active (u : Bits) (i : Fin 7) : i∈active A₀ b₀ (corner u) ↔ Mask u i := by
  rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
    norm_num [Mask,corner,zBit,h0,h1,h2,b₀] <;> decide

lemma corner_vertex (u : Bits) : Vertex A₀ b₀ (corner u) := by
  apply vertex_of_active_unique (corner_mem u).1
  intro p hp hact
  have H (i : Fin 7) (h : Mask u i) := hact i (mem_active.mp ((corner_active u i).mpr h))
  have ht := H 0 (by unfold Mask; exact Or.inl rfl)
  simp [b₀] at ht
  have hz : p 2=zBit u := by
    cases h : u 2
    · have he := H 6 (by simp [Mask,h])
      simp [b₀,zBit,h] at he ⊢
      linarith
    · have he := H 5 (by simp [Mask,h])
      simpa [b₀,zBit,h] using he
  have hx : p 0=corner u 0 := by
    cases h : u 0
    · have he := H 3 (by simp [Mask,h])
      simp [b₀,corner,h] at he ⊢
      linarith
    · have he := H 1 (by simp [Mask,h])
      simp [b₀,corner,h] at he ⊢
      linarith
  have hy : p 1=corner u 1 := by
    cases h : u 1
    · have he := H 4 (by simp [Mask,h])
      simp [b₀,corner,h] at he ⊢
      linarith
    · have he := H 2 (by simp [Mask,h])
      simp [b₀,corner,h] at he ⊢
      linarith
  funext j
  rcases fin4_cases j with rfl|rfl|rfl|rfl
  · exact hx
  · exact hy
  · simpa [corner] using hz
  · simp [corner]; linarith

lemma corner_injective : Function.Injective corner := by
  intro u v huv
  funext i
  have hh (j : Fin 7) : Mask u j ↔ Mask v j := by
    rw [← corner_active,← corner_active,huv]
  rcases fin3_cases i with rfl|rfl|rfl
  · have h := hh 1
    simp [Mask] at h
    cases hu : u 0 <;> cases hv : v 0 <;> simp [hu,hv] at h ⊢
  · have h := hh 2
    simp [Mask] at h
    cases hu : u 1 <;> cases hv : v 1 <;> simp [hu,hv] at h ⊢
  · have h := hh 5
    simp [Mask] at h
    cases hu : u 2 <;> cases hv : v 2 <;> simp [hu,hv] at h ⊢

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma card_pairs : ∀ s : Finset (Fin 7), 4≤s.card → 0∈s →
    ¬(1∈s ∧ 3∈s) → ¬(2∈s ∧ 4∈s) → ¬(5∈s ∧ 6∈s) →
    (1∈s ∨ 3∈s) ∧ (2∈s ∨ 4∈s) ∧ (5∈s ∨ 6∈s) := by decide

lemma F_all_corners {p : V} (hp : Vertex A₀ b₀ p) (hF : p∈FaceAt A₀ b₀ 0) :
    ∃ u : Bits, corner u=p := by
  classical
  obtain ⟨ht,hxl,hxu,hyl,hyu,hzl,hzu⟩ := (F_coord p).mp hF
  have hv : 0∈active A₀ b₀ p := mem_active.mpr hF.2
  have hnotX : ¬(1∈active A₀ b₀ p ∧ 3∈active A₀ b₀ p) := by
    rintro ⟨h1,h3⟩
    simp [b₀] at h1 h3
    linarith
  have hnotY : ¬(2∈active A₀ b₀ p ∧ 4∈active A₀ b₀ p) := by
    rintro ⟨h2,h4⟩
    simp [b₀] at h2 h4
    linarith
  have hnotZ : ¬(5∈active A₀ b₀ p ∧ 6∈active A₀ b₀ p) := by
    rintro ⟨h5,h6⟩
    simp [b₀] at h5 h6
    linarith
  obtain ⟨hx,hy,hz⟩ := card_pairs (active A₀ b₀ p) (active_ge hp) hv hnotX hnotY hnotZ
  let u : Bits := ![decide (1∈active A₀ b₀ p),decide (2∈active A₀ b₀ p),
    decide (5∈active A₀ b₀ p)]
  have hu0 : u 0 = decide (1∈active A₀ b₀ p) := rfl
  have hu1 : u 1 = decide (2∈active A₀ b₀ p) := rfl
  have hu2 : u 2 = decide (5∈active A₀ b₀ p) := rfl
  have hzc : zBit u=p 2 := by
    rcases hz with h5|h6
    · rw [zBit,hu2,if_pos (decide_eq_true h5)]
      simp [b₀] at h5
      linarith
    · have hn5 : 5∉active A₀ b₀ p := fun h => hnotZ ⟨h,h6⟩
      rw [zBit,hu2,if_neg (by simp [hn5])]
      simp [b₀] at h6
      linarith
  refine ⟨u,?_⟩
  funext j
  rcases fin4_cases j with rfl|rfl|rfl|rfl
  · simp only [corner,mk4_0,hu0,hzc]
    rcases hx with h1|h3
    · rw [if_pos (decide_eq_true h1)]
      simp [b₀] at h1
      linarith
    · have hn1 : 1∉active A₀ b₀ p := fun h => hnotX ⟨h,h3⟩
      rw [if_neg (by simp [hn1])]
      simp [b₀] at h3
      linarith
  · simp only [corner,mk4_1,hu1]
    rcases hy with h2|h4
    · rw [if_pos (decide_eq_true h2)]
      simp [b₀] at h2
      linarith
    · have hn2 : 2∉active A₀ b₀ p := fun h => hnotY ⟨h,h4⟩
      rw [if_neg (by simp [hn2])]
      simp [b₀] at h4
      linarith
  · simpa [corner] using hzc
  · simpa [corner] using ht.symm

-- Exact labeled vertex/facet incidence of a three-dimensional cube.
def CubicalFacet (A : Fin 7 → V) (b : Fin 7 → ℝ) : Prop :=
  ∃ c : Bits → V, Function.Injective c ∧
    (∀ u, Vertex A b (c u) ∧ c u∈FaceAt A b 0) ∧
    (∀ p, Vertex A b p → p∈FaceAt A b 0 → ∃ u, c u=p) ∧
    ∀ u i, i∈active A b (c u) ↔ Mask u i

lemma P_cube : CubicalFacet A₀ b₀ :=
  ⟨corner,corner_injective,fun u => ⟨corner_vertex u,corner_mem u⟩,
    fun _ h hF => F_all_corners h hF,corner_active⟩

end
end CubeFacet
