import FlankArea

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def unitSquare : Set XY := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def strip (K : Set XY) (f : XY → ℝ) : Set XY := K ∩ {p | 1 ≤ f p}
def openStrip (K : Set XY) (f : XY → ℝ) : Set XY := K ∩ {p | 1 < f p}

theorem strip_volume_eq (K : Set XY) (hm : MeasurableSet K) (a b : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0) :
    volume (strip K fun p => a*p.1+b*p.2) =
      volume (openStrip K fun p => a*p.1+b*p.2) := by
  let f := fun p : XY => a*p.1+b*p.2
  let Z := K ∩ {p | f p = 1}
  have fc : Continuous f := by dsimp [f]; fun_prop
  have hmZ : MeasurableSet Z := hm.inter (measurableSet_eq_fun fc.measurable measurable_const)
  have hz : volume Z = 0 := measure_mono_null inter_subset_right (volume_line_eq_zero hn)
  have eq : strip K f = openStrip K f ∪ Z := by
    ext x
    simp only [strip,openStrip,Z,mem_inter_iff,mem_setOf_eq,mem_union]
    constructor
    · rintro ⟨hx,h⟩
      rcases lt_or_eq_of_le h with hl | he
      · exact Or.inl ⟨hx,hl⟩
      · exact Or.inr ⟨hx,he.symm⟩
    · rintro (⟨hx,hl⟩|⟨hx,he⟩)
      · exact ⟨hx,hl.le⟩
      · exact ⟨hx,he.ge⟩
  have hi : volume (openStrip K f ∩ Z)=0 := measure_mono_null inter_subset_right hz
  change volume (strip K f) = volume (openStrip K f)
  rw [eq,volume_union_of_inter_null hmZ hi,hz,add_zero]

theorem cross_strips {K : Set XY} (hm : MeasurableSet K)
    (hbox : unitSquare ⊆ K) (hc : ∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1) :
    volume K = 4 + volume (strip K Prod.fst) + volume (strip K fun p => -p.1) +
      volume (strip K Prod.snd) + volume (strip K fun p => -p.2) := by
  let C := unitSquare
  let E := openStrip K Prod.fst
  let W := openStrip K fun p => -p.1
  let N := openStrip K Prod.snd
  let S := openStrip K fun p => -p.2
  have eq : K = (((C ∪ E) ∪ W) ∪ N) ∪ S := by
    ext p
    have form : p∈C ↔ (-1≤p.1 ∧ p.1≤1) ∧ (-1≤p.2 ∧ p.2≤1) := Iff.rfl
    simp only [mem_union,form,E,W,N,S,openStrip,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hk
      by_cases a : p.1 < -1
      · exact Or.inl (Or.inl (Or.inr ⟨hk,by linarith⟩))
      by_cases b : 1 < p.1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hk,b⟩)))
      by_cases c : p.2 < -1
      · exact Or.inr ⟨hk,by linarith⟩
      by_cases d : 1 < p.2
      · exact Or.inl (Or.inr ⟨hk,d⟩)
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨le_of_not_gt a,le_of_not_gt b⟩,⟨le_of_not_gt c,le_of_not_gt d⟩⟩)))
    · rintro ((((h|⟨h,_⟩)|⟨h,_⟩)|⟨h,_⟩)|⟨h,_⟩)
      · exact hbox (show p∈C from form.mpr h)
      all_goals exact h
  have ms {f : XY → ℝ} (hf : Measurable f) : MeasurableSet (openStrip K f) :=
    hm.inter (measurableSet_lt measurable_const hf)
  have dE : Disjoint C E := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hx
    exact (not_lt_of_ge hp.1.2) hx.2
  have dW : Disjoint (C ∪ E) W := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hx
    rcases hp with hp|hp
    · have h1 := hp.1.1
      have h2 := hx.2
      change 1 < -p.1 at h2
      linarith
    · have h1 := hp.2
      have h2 := hx.2
      change 1 < p.1 at h1
      change 1 < -p.1 at h2
      linarith
  have dN : Disjoint ((C ∪ E) ∪ W) N := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hx
    have ht : 1 < p.2 := hx.2
    have hX : |p.1|≤1 := (hc p hx.1).resolve_right (fun h => (not_lt_of_ge (abs_le.mp h).2) ht)
    rcases hp with (hp|hp)|hp
    · exact (not_lt_of_ge hp.2.2) ht
    · exact (not_lt_of_ge (abs_le.mp hX).2) hp.2
    · have h1 := (abs_le.mp hX).1
      have h2 : 1 < -p.1 := hp.2
      linarith
  have dS : Disjoint (((C ∪ E) ∪ W) ∪ N) S := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hx
    have ht : 1 < -p.2 := hx.2
    have hX : |p.1|≤1 := (hc p hx.1).resolve_right (fun h => by linarith [(abs_le.mp h).1])
    rcases hp with ((hp|hp)|hp)|hp
    · have h1 := hp.2.1
      linarith
    · exact (not_lt_of_ge (abs_le.mp hX).2) hp.2
    · have h1 := (abs_le.mp hX).1
      have h2 : 1 < -p.1 := hp.2
      linarith
    · have h1 : 1 < p.2 := hp.2
      linarith
  have vC : volume C = 4 := by
    dsimp [C,unitSquare]
    rw [volume_rect (by norm_num : (-1:ℝ)≤1)]
    norm_num
  have e : volume (strip K Prod.fst) = volume E := by
    simpa [E] using strip_volume_eq K hm 1 0 (Or.inl one_ne_zero)
  have w : volume (strip K fun p => -p.1) = volume W := by
    simpa [W] using strip_volume_eq K hm (-1) 0 (Or.inl (by norm_num))
  have n : volume (strip K Prod.snd) = volume N := by
    simpa [N] using strip_volume_eq K hm 0 1 (Or.inr one_ne_zero)
  have s : volume (strip K fun p => -p.2) = volume S := by
    simpa [S] using strip_volume_eq K hm 0 (-1) (Or.inr (by norm_num))
  rw [e,w,n,s]
  calc
    volume K = volume ((((C∪E)∪W)∪N)∪S) := congrArg volume eq
    _ = _ := by
      rw [measure_union dS (ms (measurable_snd.neg)),measure_union dN (ms measurable_snd),
        measure_union dW (ms (measurable_fst.neg)),measure_union dE (ms measurable_fst),vC]

#print axioms cross_strips
end OSP.Kuperberg
