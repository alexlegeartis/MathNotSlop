import Covers
open Set
namespace Borsuk8

theorem revD_symm (a b : Spec) : revD a b = revD b a := by
  unfold revD revMass
  ring

theorem spec_ne_extreme {a : Spec} (ha : Sorted a) (hn : a ≠ 0) : a 2 < a 0 := by
  have hz := positive_z ha hn
  unfold z at hz
  linarith

theorem rev_bound (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S) {d : ℝ}
    (hd : sqBound S d) {a b : Spec} {U W : Mat} (hu : Frame U) (hw : Frame W)
    (hA : sp a U ∈ S) (hB : sp b W ∈ S) : revD a b ≤ d := by
  rw [← sp_revDist a b hu]
  exact hd _ hA _ (orbit_mem equiv hS hw (frame_rev hu) hB)

theorem dia_pair_info (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S) {d : ℝ}
    (hd : sqBound S d) (hdp : 0 < d) {a b : Spec} {U W : Mat}
    (ha : Sorted a) (hb : Sorted b) (hu : Frame U) (hw : Frame W)
    (hA : sp a U ∈ S) (hB : sp b W ∈ S) (h : sq (sp a U) (sp b W) = d) :
    wDist a b (weights U W) = revD a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
    revD a a ≤ d ∧ revD b b ≤ d := by
  have hr := rev_bound equiv hS hd hu hw hA hB
  have hra := rev_bound equiv hS hd hu hu hA hA
  have hrb := rev_bound equiv hS hd hw hw hB hB
  have hD : wDist a b (weights U W) = d := by rwa [sp_dist a b hu hw] at h
  have hle := wDist_le ha hb (weights_ds hu hw)
  have he : wDist a b (weights U W) = revD a b := by linarith
  have hzeroA : a ≠ 0 := by
    intro hz
    subst a
    rw [sp_zero, sq_symm 0, ← sqN, sp_norm b hw] at h
    have hn : b ≠ 0 := by
      intro h0
      subst b
      simp [energy] at h
      linarith
    linarith [energy_lt_internal hb hn]
  have hzeroB : b ≠ 0 := by
    intro hz
    subst b
    rw [sp_zero, ← sqN, sp_norm a hu] at h
    linarith [energy_lt_internal ha hzeroA]
  exact ⟨he,hzeroA,hzeroB,hra,hrb⟩

theorem repeated_dia (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S) {d : ℝ}
    (hd : sqBound S d) (hdp : 0 < d) {a b : Spec} {U W : Mat}
    (ha : Sorted a) (hb : Sorted b) (hu : Frame U) (hw : Frame W)
    (hA : sp a U ∈ S) (hB : sp b W ∈ S) (h : sq (sp a U) (sp b W) = d)
    (hrepeat : (a 0 = a 1 ∧ b 0 = b 1) ∨ (a 1 = a 2 ∧ b 1 = b 2)) :
    a = b ∧ revD a a = d := by
  obtain ⟨he,hna,hnb,hra,hrb⟩ := dia_pair_info equiv hS hd hdp ha hb hu hw hA hB h
  have hR : revD a b = d := by rw [← he, ← sp_dist a b hu hw, h]
  have hrep : (3*y a = -z a ∧ 3*y b = -z b) ∨ (3*y a = z a ∧ 3*y b = z b) := by
    rcases hrepeat with h | h
    · exact Or.inl ⟨top_repeated ha h.1,top_repeated hb h.2⟩
    · exact Or.inr ⟨bottom_repeated ha h.1,bottom_repeated hb h.2⟩
  have hzz : z a = z b := by
    rcases lt_trichotomy (z a) (z b) with hlt | heq | hgt
    · linarith [repeats_same_bound ha hb hrep hlt]
    · exact heq
    · have hrep' : (3*y b = -z b ∧ 3*y a = -z a) ∨ (3*y b = z b ∧ 3*y a = z a) := by
        rcases hrep with h | h
        · exact Or.inl ⟨h.2,h.1⟩
        · exact Or.inr ⟨h.2,h.1⟩
      have hh := repeats_same_bound hb ha hrep' hgt
      rw [revD_symm] at hh
      linarith
  have hyy : y a = y b := by
    rcases hrep with hh | hh <;> linarith [hh.1,hh.2]
  have hap := spec_param ha
  have hbp := spec_param hb
  have ee : a = b := by
    funext i
    fin_cases i <;> simp_all
  exact ⟨ee, by rwa [← ee] at hR⟩

-- The two types of problematic diameter pairs cannot both occur.
def BadTop (S : Set Mat) (d : ℝ) : Prop :=
  ∃ (a b : Spec) (U W : Mat), Sorted a ∧ Sorted b ∧ Frame U ∧ Frame W ∧
    sp a U ∈ S ∧ sp b W ∈ S ∧ sq (sp a U) (sp b W) = d ∧ a 0 = a 1 ∧ b 0 = b 1
def BadBottom (S : Set Mat) (d : ℝ) : Prop :=
  ∃ (a b : Spec) (U W : Mat), Sorted a ∧ Sorted b ∧ Frame U ∧ Frame W ∧
    sp a U ∈ S ∧ sp b W ∈ S ∧ sq (sp a U) (sp b W) = d ∧ a 1 = a 2 ∧ b 1 = b 2

theorem no_both_bad (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S)
    {d : ℝ} (hd : sqBound S d) (hdp : 0<d) (ht : BadTop S d) : ¬ BadBottom S d := by
  intro hbot
  obtain ⟨a,b,U,W,ha,hb,hU,hW,hA,hB,hAB,hAt,hBt⟩ := ht
  obtain ⟨c,e,V,Z,hc,he,hV,hZ,hC,hE,hCE,hCb,hEb⟩ := hbot
  have haD := (repeated_dia equiv hS hd hdp ha hb hU hW hA hB hAB (Or.inl ⟨hAt,hBt⟩)).2
  have hcD := (repeated_dia equiv hS hd hdp hc he hV hZ hC hE hCE (Or.inr ⟨hCb,hEb⟩)).2
  have hac := equal_internal_unique ha hc haD hcD (rev_bound equiv hS hd hU hV hA hC)
  have hAb : a 1 = a 2 := by rw [hac]; exact hCb
  have hn := (dia_pair_info equiv hS hd hdp ha hb hU hW hA hB hAB).2.1
  apply hn
  have hsum := ha.2.2
  have h0 : a 0 = 0 := by linarith
  have h1 : a 1 = 0 := by linarith
  have h2 : a 2 = 0 := by linarith
  funext i
  fin_cases i <;> assumption

theorem choose_end (equiv : UnitaryEquivalence) {S : Set Mat} (hS : Invariant S)
    {d : ℝ} (hd : sqBound S d) (hdp : 0 < d) :
    ∃ k : I, ∀ (a b : Spec) (U W : Mat), Sorted a → Sorted b → Frame U → Frame W →
      sp a U ∈ S → sp b W ∈ S → sq (sp a U) (sp b W) = d → ov (U k) (W k) = 0 := by
  by_cases ht : BadTop S d
  · have hb := no_both_bad equiv hS hd hdp ht
    refine ⟨2,fun a b U W ha hbs hu hw hA hB h => ?_⟩
    obtain ⟨he,hna,hnb,_,_⟩ := dia_pair_info equiv hS hd hdp ha hbs hu hw hA hB h
    by_cases hsa : a 2 < a 1
    · exact bottom_zero ha hbs (weights_ds hu hw) he hsa (spec_ne_extreme hbs hnb)
    · have hae : a 1 = a 2 := by linarith [ha.2.1]
      have hsb : b 2 < b 1 := by
        by_contra! h2
        exact hb ⟨a,b,U,W,ha,hbs,hu,hw,hA,hB,h,hae,by linarith [hbs.2.1]⟩
      have hs := dia_pair_info equiv hS hd hdp hbs ha hw hu hB hA ((sq_symm _ _).trans h)
      rw [ov_symm]
      exact bottom_zero hbs ha (weights_ds hw hu) hs.1 hsb (spec_ne_extreme ha hna)
  · refine ⟨0,fun a b U W ha hb hu hw hA hB h => ?_⟩
    obtain ⟨he,hna,hnb,_,_⟩ := dia_pair_info equiv hS hd hdp ha hb hu hw hA hB h
    by_cases hsa : a 1 < a 0
    · exact top_zero ha hb (weights_ds hu hw) he hsa (spec_ne_extreme hb hnb)
    · have hae : a 0 = a 1 := by linarith [ha.1]
      have hsb : b 1 < b 0 := by
        by_contra! h2
        exact ht ⟨a,b,U,W,ha,hb,hu,hw,hA,hB,h,hae,by linarith [hb.1]⟩
      have hs := dia_pair_info equiv hS hd hdp hb ha hw hu hB hA ((sq_symm _ _).trans h)
      rw [ov_symm]
      exact top_zero hb ha (weights_ds hw hu) hs.1 hsb (spec_ne_extreme ha hna)

theorem invariant_cover (spectral : SpectralTheorem) (equiv : UnitaryEquivalence)
    (caps : PriorCaps) (overlap : CapOverlap) (S : Set Mat) (hV : S ⊆ V) (hInv : Invariant S)
    (d : ℝ) (hd : SqDiameter S d) (hdp : 0 < d) : SmallCover S 9 d := by
  let T := closure S
  have hTV : T ⊆ V := closure_minimal hV V_closed
  have ht := closure_bound hd.1
  have hTc : IsCompact T := compact_of_closed_bound isClosed_closure ht
  obtain ⟨k,hk⟩ := choose_end equiv (invariant_closure hInv) ht hdp
  obtain ⟨c,hc,hcover⟩ := caps
  apply cover_subset (T := T) subset_closure
  refine ⟨fun i => Lift T (Cap (c i) (21/40)) k,
    cap_lift_covers spectral hTV hcover k, ?_⟩
  intro i
  apply compact_strict (Lift_compact hTc (Cap_closed _ _) k)
  rintro A ⟨⟨a,U⟩,⟨ha,hU,hA,hcapA⟩,rfl⟩ B ⟨⟨b,W⟩,⟨hb,hW,hB,hcapB⟩,rfl⟩
  have hle := ht _ hA _ hB
  refine lt_of_le_of_ne hle ?_
  intro h
  have hz := hk a b U W ha hb hU hW hA hB h
  have hov := overlap (U k) (W k) (c i) hcapA.1 hcapB.1 (hc i) hcapA.2 hcapB.2
  linarith

end Borsuk8
