import ApexAlgebra
open scoped BigOperators
namespace Winter
noncomputable section

theorem finite_positive_bound {I : Type} [Fintype I] (δ : I → ℝ)
    (hδ : ∀ i, 0 < δ i) : ∃ s : ℝ, 0 < s ∧ ∀ i, s < δ i := by
  classical
  have h (S : Finset I) : ∃ s : ℝ, 0 < s ∧ ∀ i ∈ S, s < δ i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨s,hs,hh⟩ := ih
      refine ⟨min s (δ a/2),lt_min hs (by linarith [hδ a]),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hδ i])
      · exact lt_of_le_of_lt (min_le_left _ _) (hh i hi)
  obtain ⟨s,hs,hh⟩ := h Finset.univ
  exact ⟨s,hs,fun i => hh i (Finset.mem_univ _)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {p : V → Pt d} {F : Finset V} {G : Bool → Finset V}

theorem visibility_small (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    (hr : RelIntZero p F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ →
      StrictVisibility p (apex fr s) (fun H => F ⊆ H) := by
  classical
  have hδ (H : Finset V) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → Facet p H →
      ∃ (a : Pt d) (c : ℝ),
        (∀ i, ip a (p i) ≤ c ∧ (i ∈ H ↔ ip a (p i)=c)) ∧
        (F ⊆ H → c < ip a (apex fr s)) ∧
        (¬ F ⊆ H → ip a (apex fr s) < c) := by
    by_cases hH : Facet p H
    · obtain ⟨a,c,hc⟩ := hH.1
      by_cases hF : F ⊆ H
      · refine ⟨1,by norm_num,?_⟩
        intro s hs _ _
        refine ⟨a,c,hc,fun _ => ?_,fun hn => False.elim (hn hF)⟩
        obtain ⟨b,hb⟩ := rp.2.2.1 H hH hF
        subst H
        exact beyond_incident fr rp hr s hs b hc
      · have hpos : 0 < c := lt_of_le_of_ne (support_slack hr hc).1
          (Ne.symm (fun h => hF ((support_slack hr hc).2.mp h)))
        let D := |ip a (bisector fr)|+1
        have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (ip a (bisector fr))]
        refine ⟨c/D,div_pos hpos hD,?_⟩
        intro s hs hsd _
        refine ⟨a,c,hc,fun hf => False.elim (hF hf),fun _ => ?_⟩
        have hb := (lt_div_iff₀ hD).mp hsd
        rw [apex,ip_sm]
        have hab := neg_le_abs (ip a (bisector fr))
        have hm := mul_le_mul_of_nonneg_left hab hs.le
        dsimp [D] at hb
        nlinarith
    · exact ⟨1,by norm_num,fun _ _ _ h => False.elim (hH h)⟩
  let δ (H : Finset V) := Classical.choose (hδ H)
  have hδ' (H : Finset V) := Classical.choose_spec (hδ H)
  obtain ⟨t,ht,htlt⟩ := finite_positive_bound δ (fun H => (hδ' H).1)
  exact ⟨t,ht,fun s hs hst H hH => (hδ' H).2 s hs (hst.trans (htlt H)) hH⟩

theorem relint_single_vertex_zero (hr : RelIntZero p F) {i : V}
    (_hi : i ∈ F) (huniq : ∀ j ∈ F, j=i) : p i=0 := by
  obtain ⟨w,hpos,hzero,hone,hcomb⟩ := hr
  have hz (j : V) (hj : j ≠ i) : w j=0 :=
    hzero j (fun h => hj (huniq j h))
  have hwi : w i=1 := by
    rw [← hone,Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
  funext k
  have hh := hcomb k
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj,zero_mul]) (by simp),hwi,one_mul] at hh
  exact hh

/-- An old vertex omitted after adding an exterior point beyond exactly the
    ridge facets has to be the entire ridge and hence the zero marker. -/
theorem removed_zero (vf : VertexFacetsInput) (hp : IsPoly p)
    (hF : F.Nonempty) (hr : RelIntZero p F) {i : V}
    (hi : i ∉ keep p (fun H => F ⊆ H)) : p i=0 := by
  classical
  have hsub (H : Finset V) (hH : Facet p H) (hiH : i ∈ H) : F ⊆ H := by
    by_contra hn
    apply hi
    simp only [keep,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨H,hH,hn,hiH⟩
  have hun (j : V) (hj : j ∈ F) : j=i := (vf p hp i j
    (fun H hH hiH => hsub H hH hiH hj)).symm
  obtain ⟨j,hj⟩ := hF
  exact relint_single_vertex_zero hr ((hun j hj) ▸ hj) hun

theorem normal_vanishes_ridge {a : Pt d} (hr : RelIntZero p F)
    (ha : ∀ i, ip a (p i) ≤ 0) : ∀ i ∈ F, ip a (p i)=0 := by
  classical
  let H : Finset V := Finset.univ.filter (fun i => ip a (p i)=0)
  have hc : ∀ i, ip a (p i) ≤ 0 ∧ (i ∈ H ↔ ip a (p i)=0) := by
    intro i
    exact ⟨ha i,by simp [H]⟩
  have hsub := (support_slack hr hc).2.mp rfl
  exact fun i hi => (hc i).2.mp (hsub hi)

theorem normal_nonpos_ray (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    {a : Pt d} (ha : ∀ i, ip a (p i) ≤ 0)
    (hz : ∀ i ∈ F, ip a (p i)=0) (b : Bool) :
    ip a (fr.u b) ≤ 0 := by
  obtain ⟨i,hi,hnot⟩ := Finset.exists_of_ssubset (rp.2.1 b).2
  have hh := ha i
  have hzero : ip a (combo p (fr.w b i))=0 := by
    rw [ip_combo]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ F
    · simp [hz j hj]
    · simp [fr.supp b i hi j hj]
  rw [fr.decomp b i hi,ip_add,ip_sm,hzero,zero_add] at hh
  exact nonpos_of_mul_nonpos_right hh (fr.positive b i hi hnot)

theorem augmented_origin_interior (ri : RelIntInput) (fr : RidgeFrame p F G)
    (rp : RidgePair p F G) (hr : RelIntZero p F) {s : ℝ} (hs : 0 < s)
    (S : Finset V) (hzero : ∀ i, i ∉ S → p i=0)
    (hpoly : IsPoly (@extendPts V d S p (apex fr s))) :
    RelIntZero (@extendPts V d S p (apex fr s)) Finset.univ := by
  apply ri _ hpoly
  intro a ha
  have hp (i : V) : ip a (p i) ≤ 0 := by
    by_cases hi : i ∈ S
    · exact ha (some ⟨i,hi⟩)
    · rw [hzero i hi]
      simp [ip]
  have hA := ha none
  change ip a (apex fr s) ≤ 0 at hA
  have hF := normal_vanishes_ridge hr hp
  have h₀ := normal_nonpos_ray fr rp hp hF false
  have h₁ := normal_nonpos_ray fr rp hp hF true
  rw [apex,ip_sm,bisector,ip_sm,ip_add] at hA
  have hh : 0 ≤ ip a (fr.u false)+ip a (fr.u true) := by
    have hp := one_div_pos.mpr (bisectorLength_pos fr)
    by_contra hn
    push Not at hn
    have ht := mul_neg_of_pos_of_neg hp hn
    linarith [mul_pos_of_neg_of_neg (neg_neg_of_pos hs) ht]
  have hu₀ : ip a (fr.u false)=0 := by linarith
  have hu₁ : ip a (fr.u true)=0 := by linarith
  have hall (i : V) : ip a (p i)=0 := by
    obtain ⟨w,c,b,hw,hdecomp⟩ := fr.span i
    have hC : ip a (combo p w)=0 := by
      rw [ip_combo]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ F
      · simp [hF j hj]
      · simp [hw j hj]
    rw [hdecomp,ip_add,ip_add,ip_sm,ip_sm,hC,hu₀,hu₁]
    ring
  intro i
  cases i with
  | none => simp [extendPts,apex,bisector,ip_sm,ip_add,hu₀,hu₁]
  | some i => exact hall i.1

end
end Winter
