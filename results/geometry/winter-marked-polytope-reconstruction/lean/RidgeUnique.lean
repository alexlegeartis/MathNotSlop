import Visibility
open scoped BigOperators
namespace Winter
noncomputable section

theorem d2_symm {d : ℕ} (a b : Pt d) : d2 a b=d2 b a := by
  unfold d2
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem keep_same {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q) (vis : Finset V → Prop) :
    keep p vis=keep q vis := by
  classical
  ext i
  simp only [keep,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨H,hH,hv,hi⟩
  · exact ⟨H,(facet_iff h H).mp hH,hv,hi⟩
  · exact ⟨H,(facet_iff h H).mpr hH,hv,hi⟩

theorem sameFaces_symm {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q) : SameFaces q p :=
  fun H => (h H).symm

/-- All decisive comparison steps for separately positioned exterior apices,
    with the larger bisector length assigned to p. -/
theorem ordered_ridge (int : WinterInteriorInput) (vf : VertexFacetsInput)
    (ri : RelIntInput) (bb : BeneathBeyondInput)
    {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V) (G : Bool → Finset V)
    (hp : IsPoly p) (hq : IsPoly q) (hf : SameFaces p q)
    (hr : Ridge q F) (rp : RidgePair p F G) (rq : RidgePair q F G)
    (hrelp : RelIntZero p F) (hrelq : RelIntZero q F)
    (rad : ∀ i, r2 (p i)=r2 (q i))
    (hedge : ∀ i j, Edge q i j → d2 (p i) (p j)=d2 (q i) (q j))
    (hg : ∀ b i, i ∈ G b → ∀ j, j ∈ G b → ip (p i) (p j)=ip (q i) (q j))
    (fp : RidgeFrame p F G) (fq : RidgeFrame q F G)
    (horder : bisectorLength fq ≤ bisectorLength fp) :
    gram p=gram q := by
  classical
  obtain ⟨δp,hδp,hvp⟩ := visibility_small fp rp hrelp
  obtain ⟨δq,hδq,hvq⟩ := visibility_small fq rq hrelq
  let s := min δp δq/2
  have hs : 0 < s := div_pos (lt_min hδp hδq) (by norm_num)
  have hsp : s < δp := by
    have hh := min_le_left δp δq
    dsimp [s]
    linarith
  have hsq : s < δq := by
    have hh := min_le_right δp δq
    dsimp [s]
    linarith
  let vis : Finset V → Prop := fun H => F ⊆ H
  let S := keep p vis
  let P := @extendPts V d S p (apex fp s)
  let Q := @extendPts V e S q (apex fq s)
  have hvis : ∃ H, Facet p H ∧ vis H :=
    ⟨G false,(rp.2.1 false).1,(rp.2.1 false).2.le⟩
  have hh := bb p q (apex fp s) (apex fq s) vis hp hq hf ⟨F,(ridge_iff hf F).mpr hr⟩
    (apex_affine fp rp hrelp s) (apex_affine fq rq hrelq s)
    hvis (hvp s hs hsp) (hvq s hs hsq)
  change IsPoly P ∧ IsPoly Q ∧ SameFaces P Q ∧
    (∀ i j : ↥S, Edge Q (some i) (some j) → Edge q i.1 j.1) ∧
    (∀ i : ↥S, (Edge Q none (some i) ∨ Edge Q (some i) none) →
        ∃ H, Facet q H ∧ vis H ∧ i.1 ∈ H) at hh
  obtain ⟨hP,hQ,hPQ,hold,hnew⟩ := hh
  have hzP (i : V) (hi : i ∉ S) : p i=0 := removed_zero vf hp hr.2.1 hrelp hi
  have hzQ (i : V) (hi : i ∉ S) : q i=0 := by
    have hi' : i ∉ keep q vis := by
      rwa [← keep_same hf vis]
    exact removed_zero vf hq hr.2.1 hrelq hi'
  have horigin := augmented_origin_interior ri fq rq hrelq hs S hzQ hQ
  have hradius (i : Option ↥S) : r2 (P i)=r2 (Q i) := by
    cases i with
    | none => exact (apex_radius fp s).trans (apex_radius fq s).symm
    | some i => exact rad i.1
  have hlam (b : Bool) (i : V) (hi : i ∈ G b) : fp.lam b i=fq.lam b i :=
    equal_residual_scalar (rp.2.1 b).2.le (hg b) hi (fp.unit b) (fq.unit b)
      (fp.orth b) (fq.orth b) (fp.supp b i hi) (fq.supp b i hi)
      (fp.nonneg b i hi) (fq.nonneg b i hi) (fp.decomp b i hi) (fq.decomp b i hi)
  have hside (i : ↥S) (hi : Edge Q none (some i) ∨ Edge Q (some i) none) :
      d2 (q i.1) (apex fq s) ≤ d2 (p i.1) (apex fp s) := by
    obtain ⟨H,hH,hvisH,him⟩ := hnew i hi
    obtain ⟨b,hb⟩ := rq.2.2.1 H hH hvisH
    rw [hb] at him
    rw [apex_edge_square fq b _ him,apex_edge_square fp b _ him,rad,hlam b _ him]
    gcongr
    exact mul_nonneg hs.le (fq.nonneg b i.1 him)
  have hE (i j : Option ↥S) (h : Edge Q i j) :
      d2 (Q i) (Q j) ≤ d2 (P i) (P j) := by
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (h.1 rfl)
      | some j =>
        change d2 (apex fq s) (q j.1) ≤ d2 (apex fp s) (p j.1)
        rw [d2_symm (apex fq s),d2_symm (apex fp s)]
        exact hside j (Or.inl h)
    | some i =>
      cases j with
      | none => exact hside i (Or.inr h)
      | some j => exact (hedge i.1 j.1 (hold i j h)).ge
  have haug := int P Q Finset.univ hP hQ hPQ (face_univ Q) horigin
    (fun i _ j _ h => hE i j h) (fun i _ => (hradius i).le)
  funext i j
  change ip (p i) (p j)=ip (q i) (q j)
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · exact haug (some ⟨i,hi⟩) (Finset.mem_univ _) (some ⟨j,hj⟩) (Finset.mem_univ _)
    · rw [hzP j hj,hzQ j hj]
      simp [ip]
  · rw [hzP i hi,hzQ i hi]
    simp [ip]

theorem ridge_unique (int : WinterInteriorInput) (fac : WinterFacetInput)
    (rg : RidgeStructureInput) (vf : VertexFacetsInput) (ri : RelIntInput)
    (bb : BeneathBeyondInput)
    {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V)
    (hp : IsPoly p) (hq : IsPoly q) (hf : SameFaces p q)
    (hr : Ridge q F) (hrel : RelIntZero q F)
    (rad : ∀ i, r2 (p i)=r2 (q i))
    (hedge : ∀ i j, Edge q i j → d2 (p i) (p j)=d2 (q i) (q j)) :
    gram p=gram q := by
  have hridge := int p q F hp hq hf hr.1 hrel
    (fun i _ j _ h => (hedge i j h).ge) (fun i _ => (rad i).le)
  have hrelp := relint_transfer (fun i hi j hj => (hridge i hi j hj).symm) hrel
  obtain ⟨G,rq⟩ := rg.1 q F hq hr
  have rp := (ridgePair_iff hf F G).mpr rq
  have hrp := (ridge_iff hf F).mpr hr
  have hgram (b : Bool) := fac p q (G b) F hp hq hf (facet_of_ridge hr rq b) hrel
    (fun i _ j _ h => (hedge i j h).ge) (fun i _ => (rad i).le)
  obtain ⟨fp⟩ := rg.2 p F G hp hrp rp hrelp
  obtain ⟨fq⟩ := rg.2 q F G hq hr rq hrel
  rcases le_total (bisectorLength fq) (bisectorLength fp) with h | h
  · exact ordered_ridge int vf ri bb p q F G hp hq hf hr rp rq hrelp hrel rad hedge hgram fp fq h
  · symm
    exact ordered_ridge int vf ri bb q p F G hq hp (sameFaces_symm hf)
      hrp rq rp hrel hrelp (fun i => (rad i).symm)
      (fun i j he => (hedge i j ((edge_iff hf i j).mp he)).symm)
      (fun b i hi j hj => (hgram b i hi j hj).symm) fq fp h

/-- Complete original Winter Question 5.13 (including all low-dimensional
    cases and arbitrary ambient embedding dimensions). -/
theorem winter_uniqueness (int : WinterInteriorInput) (fac : WinterFacetInput)
    (rg : RidgeStructureInput) (vf : VertexFacetsInput) (ri : RelIntInput)
    (bb : BeneathBeyondInput)
    {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V)
    (hp : IsPoly p) (hq : IsPoly q) (hf : SameFaces p q)
    (hcodim : F=Finset.univ ∨ Facet q F ∨ Ridge q F) (hr : RelIntZero q F)
    (rad : ∀ i, r2 (p i)=r2 (q i))
    (hedge : ∀ i j, Edge q i j → d2 (p i) (p j)=d2 (q i) (q j)) :
    gram p=gram q := by
  rcases hcodim with rfl | hfac | hridge
  · have hh := int p q Finset.univ hp hq hf (face_univ q) hr
      (fun i _ j _ h => (hedge i j h).ge) (fun i _ => (rad i).le)
    funext i j
    exact hh i (Finset.mem_univ _) j (Finset.mem_univ _)
  · have hh := fac p q Finset.univ F hp hq hf (facetWithin_univ hfac) hr
      (fun i _ j _ h => (hedge i j h).ge) (fun i _ => (rad i).le)
    funext i j
    exact hh i (Finset.mem_univ _) j (Finset.mem_univ _)
  · exact ridge_unique int fac rg vf ri bb p q F hp hq hf hridge hr rad hedge

end
end Winter
