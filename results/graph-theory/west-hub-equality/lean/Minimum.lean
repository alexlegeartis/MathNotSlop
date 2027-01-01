module
public import Deletion

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem hub_univ : Hub G (univ : Finset V) :=
  fun x hx => False.elim (hx (mem_univ _))

theorem exists_size (P : Finset V→Prop) (h : ∃ U,P U) :
    ∃ n : ℕ, ∃ U, P U ∧ U.card=n := by
  obtain ⟨U,hU⟩ := h
  exact ⟨U.card,U,hU,rfl⟩

noncomputable def minCard (P : Finset V→Prop) (h : ∃ U,P U) : ℕ := by
  classical
  exact Nat.find (exists_size P h)

theorem minCard_spec {P : Finset V→Prop} (h : ∃ U,P U) :
    ∃ U, P U ∧ U.card=minCard P h := by
  classical
  exact Nat.find_spec (exists_size P h)

theorem minCard_le {P : Finset V→Prop} (h : ∃ U,P U) {U : Finset V} (hU : P U) :
    minCard P h ≤ U.card := by
  classical
  exact Nat.find_min' (exists_size P h) ⟨U,hU,rfl⟩

/-- Literal minimum sizes, with the original empty connected-hub convention. -/
noncomputable def hNumber : ℕ := minCard (Hub G) ⟨univ,hub_univ G⟩
noncomputable def hcNumber (hG : G.Connected) : ℕ :=
  minCard (CHub G) ⟨univ,cd_chub (cd_univ hG)⟩
noncomputable def gammaNumber (hG : G.Connected) : ℕ :=
  minCard (CD G) ⟨univ,cd_univ hG⟩

variable {G}
theorem hNumber_spec : ∃ U, Hub G U ∧ U.card=hNumber G := minCard_spec _
theorem hcNumber_spec (hG : G.Connected) : ∃ U, CHub G U ∧ U.card=hcNumber G hG :=
  minCard_spec _
theorem gammaNumber_spec (hG : G.Connected) : ∃ U, CD G U ∧ U.card=gammaNumber G hG :=
  minCard_spec _
theorem hNumber_le {U : Finset V} (h : Hub G U) : hNumber G≤U.card := minCard_le _ h
theorem hcNumber_le (hG : G.Connected) {U : Finset V} (h : CHub G U) :
    hcNumber G hG≤U.card := minCard_le _ h
theorem gammaNumber_le (hG : G.Connected) {U : Finset V} (h : CD G U) :
    gammaNumber G hG≤U.card := minCard_le _ h

theorem h_le_hc (hG : G.Connected) : hNumber G≤hcNumber G hG := by
  obtain ⟨U,hU,hc⟩ := hcNumber_spec hG
  simpa [hc] using hNumber_le hU.1
theorem hc_le_gamma (hG : G.Connected) : hcNumber G hG≤gammaNumber G hG := by
  obtain ⟨U,hU,hc⟩ := gammaNumber_spec hG
  simpa [hc] using hcNumber_le hG (cd_chub hU)
theorem gamma_le_h_succ (hG : G.Connected) : gammaNumber G hG≤hNumber G+1 := by
  obtain ⟨U,hU,hu⟩ := hNumber_spec (G:=G)
  obtain ⟨D,hD,hd⟩ := hub_cd_add_one hG hU
  have := gammaNumber_le hG hD
  omega
theorem basic_chain (hG : G.Connected) :
    hNumber G≤hcNumber G hG ∧ hcNumber G hG≤gammaNumber G hG ∧
    gammaNumber G hG≤hNumber G+1 :=
  ⟨h_le_hc hG,hc_le_gamma hG,gamma_le_h_succ hG⟩

theorem complete_zero (hG : G.Connected) (hcomplete : ∀ x y : V, x≠y → G.Adj x y) :
    hNumber G=0 ∧ hcNumber G hG=0 := by
  have hH : Hub G ∅ := by
    intro x hx y hy
    by_cases h : x=y
    · exact Or.inl h
    · exact Or.inr (Or.inl (hcomplete x y h))
  have hh := hNumber_le hH
  have hhc := hcNumber_le hG ⟨hH,Or.inl rfl⟩
  simp at hh hhc
  omega

theorem hard_hNumber (hG : G.Connected) {U : Finset V} (h : Hard G U) :
    hNumber G=U.card := by
  obtain ⟨W,hW,hw⟩ := hNumber_spec (G:=G)
  have := hard_minimum hG h hW
  have := hNumber_le h.1
  omega

theorem gap_minimum_threads (hG : G.Connected) (hgap : hNumber G<hcNumber G hG)
    {U : Finset V} (hU : Hub G U) (hu : U.card=hNumber G) :
    ThreadComponents G U ∧ ¬FirstTest G U ∧ ¬SecondTest G U := by
  classical
  have hHard : Hard G U :=
    ⟨hU,fun D hD => by have := hcNumber_le hG (cd_chub hD); omega⟩
  have hnotCH : ¬ CHub G U := fun hCH => by
    have := hcNumber_le hG hCH
    omega
  have huNE : U≠∅ := fun he => hnotCH ⟨hU,Or.inl he⟩
  have huNconn : ¬Conn G U := fun he => hnotCH ⟨hU,Or.inr he⟩
  have hr := disconnected_components huNE huNconn
  have hT : ThreadComponents G U := ⟨hr,hard_at_most_three hG hHard hr,
    fun C hC => hard_component_thread hG hHard hr hC⟩
  refine ⟨hT,?_,?_⟩
  · intro ht
    obtain ⟨D,hD,hcard⟩ := (first_iff_cd hT).mp ht
    exact (not_lt_of_ge hcard) (hHard.2 D hD)
  · rintro ⟨W,hW,hWT,hw⟩
    have hhc := hcNumber_le hG ⟨hW,Or.inr (thread_conn hWT)⟩
    omega

/-- The two-failed-tests characterization, exactly for the original h and hc. -/
theorem characterize_strict_gap (hG : G.Connected) :
    hNumber G<hcNumber G hG ↔
      ∃ U : Finset V, Hub G U ∧ ThreadComponents G U ∧ ¬FirstTest G U ∧ ¬SecondTest G U := by
  constructor
  · intro hg
    obtain ⟨U,hU,hu⟩ := hNumber_spec (G:=G)
    exact ⟨U,hU,gap_minimum_threads hG hg hU hu⟩
  · rintro ⟨U,hU,hT,hnot1,hnot2⟩
    have hHard : Hard G U := ⟨hU,fun E hE => by
      by_contra! hle
      exact hnot1 ((first_iff_cd hT).mpr ⟨E,hE,hle⟩)⟩
    have hm := hard_hNumber hG hHard
    by_contra! hgap
    have hh := h_le_hc hG
    obtain ⟨W,hW,hw⟩ := hcNumber_spec hG
    have hWU : W.card=U.card := by omega
    have hWnon : W≠∅ := by
      intro he
      have hUC : U.card=0 := by rw [he,card_empty] at hWU; omega
      have hu0 : U=∅ := card_eq_zero.mp hUC
      have hc0 : components G U=∅ := by simp [components,hu0]
      have hhr := hT.1
      rw [hc0,card_empty] at hhr
      omega
    have hWconn := hW.2.resolve_left hWnon
    have hWhard : Hard G W := ⟨hW.1,fun D hD => by have := hHard.2 D hD; omega⟩
    exact hnot2 ⟨W,hW.1,hard_connected_thread hG hWhard hWconn,hWU⟩

theorem characterize_equality (hG : G.Connected) :
    hNumber G=hcNumber G hG ↔
      ¬∃ U : Finset V, Hub G U ∧ ThreadComponents G U ∧ ¬FirstTest G U ∧ ¬SecondTest G U := by
  rw [← characterize_strict_gap hG]
  have := h_le_hc hG
  omega

#print axioms HubEq.basic_chain
#print axioms HubEq.gap_minimum_threads
#print axioms HubEq.characterize_strict_gap
#print axioms HubEq.characterize_equality

end HubEq
