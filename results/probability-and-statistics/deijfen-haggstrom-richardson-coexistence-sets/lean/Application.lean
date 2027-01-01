module
public import Concentration
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH
open ClockLaw

theorem band_ge {b : Band} {lam : ℝ} (h : b.mem lam) : 1≤lam := by
  unfold Band.mem at h
  split_ifs at h
  · rw [h]; exact alpha_ge b
  · have hh : 1≤b.α/(1+b.β) := by
      exact (le_div_iff₀ (by linarith [b.beta_nonneg])).mpr (by linarith [b.alpha_lower])
    exact hh.trans h.1.le

noncomputable def seedAt (L : Segment→ℕ) (N i : ℕ) : Vertex L→Option Bool
  | .inl t => if t.val.1=N then some (t.val.2==i) else none
  | .inr _ => none
theorem seedAt_finite (L : Segment→ℕ) (N i : ℕ) :
    {v | seedAt L N i v≠none}.Finite := by
  apply (finite_vertices_le L N).subset
  intro v hv
  rcases v with t|p
  · by_cases h : t.val.1=N
    · exact h.le
    · simp [seedAt,h] at hv
  · simp [seedAt] at hv
theorem seedAt_exists (L : Segment→ℕ) (N i : ℕ) :
    ∃ v,seedAt L N i v≠none := ⟨.inl (mainTerm N),by simp [seedAt,mainTerm,term]⟩
theorem seedAt_before {L lam N i} {hL : ∀ s,2≤L s} {mark}
    (R : ClockRun (graphData L hL) lam (seedAt L N i) mark) : (clockToRun R).SeedBefore N := by
  intro v hv
  rcases v with t|p
  · change N<t.val.1 at hv
    simp [clockToRun,seedAt,ne_of_gt hv]
  · rfl
theorem seedAt_pattern {B lam N i} {mark}
    (R : ClockRun (graphB B) lam (seedAt (BL B) N i) mark) : (clockToRun R).SeedPattern N i := by
  intro t ht
  simp [clockToRun,seedAt,ht]

theorem excluded_law {B : ℕ→Band} {lam : ℝ} {seed : Vertex (BL B)→Option Bool}
    (C : ClockLaw (graphB B) lam seed) (hout : ∀ i>0,¬(B i).mem lam) :
    C.μ C.coexEvent=0 := by
  have hh : ∀ᵐ ω ∂C.μ,ω∉C.coexEvent := by
    filter_upwards [C.ae_good_tail] with ω hω
    rintro ⟨R,hR,hInf⟩
    let D:=clockToRun R
    obtain ⟨N,hN⟩ := D.has_seed_bound
    obtain ⟨J,hJ⟩ := hω
    obtain ⟨K,hK⟩ := exists_nat_gt lam
    let M:=max N (max J K)
    have hNM : N≤M := le_max_left ..
    have hJM : J≤M := (le_max_left J K).trans (le_max_right N (max J K))
    have hKM : K≤M := (le_max_right J K).trans (le_max_right N (max J K))
    have hLam : lam≤(M:ℝ)+4 := by
      have hh : (K:ℝ)≤M := by exact_mod_cast hKM
      linarith
    have hg : ∀ n≥M,D.Good n := fun n hn=>C.good_of_not_bad R (hJ n (hJM.trans hn))
    have hN' : D.SeedBefore M := fun v hv=>hN _ (hNM.trans_lt hv)
    exact D.excluded (scales_cond B) hN' hLam hg hout hInf
  simpa using ae_iff.mp hh

theorem coex_bands (M : RichardsonConstruction) (B : ℕ→Band) (lam : ℝ) :
    lam∈Coex M (graphB B) ↔ ∃ i>0,(B i).mem lam := by
  constructor
  · intro h
    by_contra! hout
    obtain ⟨hl,seed,hf,he,hpos⟩ := h
    have hh := excluded_law (M (graphB B) lam seed hl hf he) hout
    rw [hh] at hpos
    exact (lt_irrefl _) hpos
  · rintro ⟨i,hi,hMem⟩
    have hlam := band_ge hMem
    obtain ⟨η,hη,hkeep⟩ := late_forward_keep hlam (B i) hMem
    obtain ⟨J,hJ⟩ := delta_small (scales_cond B) η hη
    obtain ⟨K,hK⟩ := exists_nat_gt lam
    let N := max (3*i) (max J K)
    have hia : i≤active N := by
      have hh : 3*i≤N := le_max_left ..
      unfold active
      omega
    have hJN : J≤N := (le_max_left J K).trans (le_max_right (3*i) (max J K))
    have hKN : K≤N := (le_max_right J K).trans (le_max_right (3*i) (max J K))
    have hLam : lam≤(N:ℝ)+4 := by
      have hh : (K:ℝ)≤N := by exact_mod_cast hKN
      linarith
    let seed:=seedAt (BL B) N i
    let C:=M (graphB B) lam seed hlam (seedAt_finite _ _ _) (seedAt_exists _ _ _)
    refine ⟨hlam,seed,seedAt_finite _ _ _,seedAt_exists _ _ _,?_⟩
    change 0<C.μ C.coexEvent
    have hpos := C.good_all_positive
    have hvalid : C.μ {ω | ¬ ∃ R,C.run ω=some R}=0 := ae_iff.mp C.valid
    have hsubset : {ω | ∀ n,ω∉C.bad n}⊆C.coexEvent∪{ω | ¬∃ R,C.run ω=some R} := by
      intro ω hω
      by_cases h : ∃ R,C.run ω=some R
      · left
        obtain ⟨R,hR⟩ := h
        refine ⟨R,hR,?_⟩
        let D := clockToRun R
        have hg : ∀ n≥N,D.Good n := fun n _=>C.good_of_not_bad R (hω n)
        exact D.included (scales_cond B) (seedAt_before R) hi hia hLam hg (seedAt_pattern R)
          η (fun r hr=>hJ r (hJN.trans hr)) hkeep
      · right
        exact h
    have hle := (measure_mono hsubset).trans (measure_union_le (μ:=C.μ) _ _)
    rw [hvalid,add_zero] at hle
    exact hpos.trans_le hle

#print axioms DH.coex_bands
end DH
