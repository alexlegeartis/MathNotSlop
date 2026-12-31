import Three
import Weighted

open Finset BigOperators
namespace Layered

variable (a b : ℕ)

abbrev Ω3 := Code (n3 a b)
abbrev Y3 := Finset (Fin (n3 a b 1))

noncomputable def mixY : Finset (Y3 a b) :=
  open Classical in (univ.erase ∅).erase univ

noncomputable def mixCode : Finset (Ω3 a b) :=
  open Classical in univ.filter (fun c => labels (n3 a b) c 1 ∈ mixY a b)

theorem mem_mixY (y : Y3 a b) :
    y ∈ mixY a b ↔ y ≠ ∅ ∧ y ≠ univ := by
  classical simp [mixY,and_comm]

theorem mem_mixCode (c : Ω3 a b) :
    c ∈ mixCode a b ↔ labels (n3 a b) c 1 ≠ ∅ ∧ labels (n3 a b) c 1 ≠ univ := by
  classical simp [mixCode,mem_mixY]

theorem mixY_card (hb : 0 < b) : (mixY a b).card = 2^b-2 := by
  classical
  haveI : Nonempty (Fin (n3 a b 1)) := ⟨⟨0,by simp [n3,hb]⟩⟩
  have hu : (univ : Y3 a b) ∈ (univ : Finset (Y3 a b)).erase ∅ := by
    exact mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_univ _⟩
  rw [mixY,card_erase_of_mem hu,card_erase_of_mem (mem_univ _),card_univ]
  simp [n3]
  omega

theorem mixY_compl_card (hb : 0 < b) : ((univ : Finset (Y3 a b)) \ mixY a b).card = 2 := by
  classical
  rw [card_sdiff_of_subset (subset_univ _),card_univ,mixY_card a b hb]
  simp [n3]
  have h := pow2_ge_two hb
  omega

theorem mixCode_eq (ha : 0 < a) (hb : 0 < b) :
    mixCode a b = block (n3 a b) S1 \ {boundary (n3 a b) (n3_pos a b ha hb) (some 1)} := by
  classical
  ext c
  rw [mem_mixCode,mem_sdiff,mem_singleton]
  cases c with
  | none => simp [labels_none,none_not_mem_block]
  | some p =>
    rcases p with ⟨i,u⟩
    rw [mem_block]
    rcases lt_trichotomy i (1:Fin 3) with h|h|h
    · rw [labels_after _ h]
      simp [S1,ne_of_lt h]
    · subst i
      rw [labels_same]
      simp only [S1,mem_singleton,true_and]
      constructor
      · intro hu hc
        have h' := congrArg (fun c => labels (n3 a b) c 1) hc
        rw [labels_same] at h'
        apply hu.2
        exact h'
      · intro h
        refine ⟨u.2,?_⟩
        intro hu
        apply h
        unfold boundary
        simp only [Option.some.injEq,Sigma.mk.injEq,true_and,heq_eq_eq]
        exact Subtype.ext hu
    · rw [labels_before _ h]
      simp [S1,ne_of_gt h]

theorem mixCode_card (ha : 0 < a) (hb : 0 < b) : (mixCode a b).card = 2^b-2 := by
  classical
  let d := boundary (n3 a b) (n3_pos a b ha hb) (some 1)
  have hd : d ∈ block (n3 a b) S1 := by
    unfold d boundary
    rw [mem_block]
    simp [S1]
  rw [mixCode_eq a b ha hb,card_sdiff_of_subset (singleton_subset_iff.mpr hd),card_singleton,
    card_block]
  simp [S1,n3]
  omega

theorem mixCode_compl_card (ha : 0 < a) (hb : 0 < b) :
    ((univ : Finset (Ω3 a b)) \ mixCode a b).card = 2*2^a := by
  classical
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_code,count_n3,mixCode_card a b ha hb,M3]
  have hD := pow2_ge_two hb
  omega

theorem mixCode_nonempty (ha : 0 < a) (hb : 2 ≤ b) : (mixCode a b).Nonempty := by
  rw [← card_pos,mixCode_card a b ha (by omega)]
  have hh : 4 ≤ (2:ℕ)^b := calc
    4 = 2^2 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hb
  omega

theorem mixCode_compl_nonempty (ha : 0 < a) (hb : 0 < b) :
    ((univ : Finset (Ω3 a b)) \ mixCode a b).Nonempty := by
  rw [← card_pos,mixCode_compl_card a b ha hb]
  positivity

theorem mixY_nonempty (hb : 2 ≤ b) : (mixY a b).Nonempty := by
  rw [← card_pos,mixY_card a b (by omega)]
  have hh : 4 ≤ (2:ℕ)^b := calc
    4 = 2^2 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hb
  omega

theorem mixY_compl_nonempty (hb : 0 < b) : ((univ : Finset (Y3 a b)) \ mixY a b).Nonempty := by
  rw [← card_pos,mixY_compl_card a b hb]; decide

noncomputable def xMass (p : Law (Ω3 a b)) : ℝ := mass p (mixCode a b)

noncomputable def F3 (b : ℕ) (x : ℝ) : ℝ := splitH ((2:ℝ)^b-2) 2 x

noncomputable def G3 (a b : ℕ) (x : ℝ) : ℝ := splitH ((2:ℝ)^b-2) (2*2^a) x

theorem G3_eq (a b : ℕ) (x : ℝ) : G3 a b x = F3 b x + a*(1-x)*Real.log 2 := by
  unfold G3 F3 splitH
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  ring

theorem upper_bounds (ha : 0 < a) (hb : 2 ≤ b) (hSh : ShannonSplitBound)
    (p : Law (Ω3 a b)) :
    entropy (n3 a b) p (whole (n3 a b) S1) ≤ F3 b (xMass a b p) ∧
    entropy (n3 a b) p univ ≤ G3 a b (xMass a b p) := by
  classical
  have hb' : 0 < b := by omega
  have hD : 2 ≤ (2:ℕ)^b := pow2_ge_two hb'
  have e : entropy (n3 a b) p (whole (n3 a b) S1) =
      shannon (pushLaw p (fun c => labels (n3 a b) c 1)) := by
    apply entropy_push
    intro c d
    rw [agrees_whole]
    simp [S1]
  have hx : mass (pushLaw p (fun c => labels (n3 a b) c 1)) (mixY a b) = xMass a b p := by
    rw [pushLaw_mass,xMass]
    congr 1
    ext c
    simp [mixCode]
  constructor
  · rw [e]
    have hcard : Fintype.card (Y3 a b) - (mixY a b).card = 2 := by
      rw [mixY_card a b hb']; simp [n3]; omega
    have hlt : (mixY a b).card < Fintype.card (Y3 a b) := by omega
    have h := hSh (Y3 a b) (pushLaw p (fun c => labels (n3 a b) c 1)) (mixY a b)
      (mixY_nonempty a b hb).card_pos hlt
    rw [hcard,mixY_card a b hb',hx,Nat.cast_sub hD] at h
    simpa [F3] using h
  · rw [entropy_full]
    have hcard : Fintype.card (Ω3 a b) - (mixCode a b).card = 2*2^a := by
      rw [card_code,count_n3,mixCode_card a b ha hb',M3]; omega
    have hp : 0 < 2*(2:ℕ)^a := by positivity
    have hlt : (mixCode a b).card < Fintype.card (Ω3 a b) := by omega
    have h := hSh (Ω3 a b) p (mixCode a b) (mixCode_nonempty a b ha hb).card_pos hlt
    rw [hcard,mixCode_card a b ha hb',Nat.cast_sub hD] at h
    simpa [G3,xMass,shannon] using h

noncomputable def optLaw (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Law (Ω3 a b) :=
  open Classical in splitLaw (mixCode a b) x (mixCode_nonempty a b ha hb)
    (mixCode_compl_nonempty a b ha (by omega)) hx hx'

theorem optLaw_p (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (c : Ω3 a b) :
    (optLaw a b ha hb x hx hx').p c =
      if c ∈ mixCode a b then x / ((2:ℝ)^b-2) else (1-x)/(2*2^a) := by
  classical
  have hD : 2 ≤ (2:ℕ)^b := pow2_ge_two (by omega)
  simp [optLaw,splitLaw,mixCode_card a b ha (by omega),mixCode_compl_card a b ha (by omega),
    Nat.cast_sub hD]

theorem optLaw_full (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    entropy (n3 a b) (optLaw a b ha hb x hx.le hx'.le) univ = G3 a b x := by
  classical
  have hD : 2 ≤ (2:ℕ)^b := pow2_ge_two (by omega)
  rw [entropy_full,← shannon]
  unfold optLaw G3
  rw [splitLaw_entropy _ _ _ _ hx hx',mixCode_card a b ha (by omega),mixCode_compl_card a b ha (by omega),
    Nat.cast_sub hD]
  push_cast
  rfl

theorem optLaw_xMass (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    xMass a b (optLaw a b ha hb x hx hx') = x := by
  classical exact splitLaw_mass _ _ _ _ _ _

theorem optLaw_same_fiber (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (S : Finset (Fin 3)) (hS : 1 ∈ S) (c d : Ω3 a b)
    (hd : d ∈ fiber (n3 a b) (whole (n3 a b) S) c) :
    (optLaw a b ha hb x hx hx').p d = (optLaw a b ha hb x hx hx').p c := by
  classical
  rw [mem_fiber,agrees_whole] at hd
  rw [optLaw_p,optLaw_p]
  have he : c ∈ mixCode a b ↔ d ∈ mixCode a b := by rw [mem_mixCode,mem_mixCode,hd 1 hS]
  by_cases hc : c ∈ mixCode a b
  · rw [if_pos hc,if_pos (he.mp hc)]
  · rw [if_neg hc,if_neg (fun hd => hc (he.mpr hd))]

end Layered

