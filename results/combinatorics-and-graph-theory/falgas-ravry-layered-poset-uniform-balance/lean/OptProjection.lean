import ThreeLaw

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ)

def hasBit (c : Code n) (j : Fin s) (v : Bool) : Prop :=
  ∃ i : Coord n, i.1 = j ∧ bit n c i = v

theorem hasBit_pull_iff (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π)
    (c : Code n) (j : Fin s) (v : Bool) :
    hasBit n (pullEquiv n π hπ c) j v ↔ hasBit n c j v := by
  constructor
  · rintro ⟨i,hi,hb⟩
    refine ⟨π i,(hπ i).trans hi,?_⟩
    exact (pull_bit n π hπ c i).symm.trans hb
  · rintro ⟨i,hi,hb⟩
    refine ⟨π.symm i,(preserves_symm n hπ i).trans hi,?_⟩
    change bit n (pullCode n π hπ c) (π.symm i) = v
    rw [pull_bit,π.apply_symm_apply,hb]

theorem hasTrue_iff (c : Code n) (j : Fin s) :
    hasBit n c j true ↔ labels n c j ≠ ∅ := by
  constructor
  · rintro ⟨⟨k,i⟩,h,hb⟩
    change k = j at h
    subst k
    exact nonempty_iff_ne_empty.mp ⟨i,(bit_eq_true n c ⟨j,i⟩).mp hb⟩
  · intro h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact ⟨⟨j,i⟩,rfl,(bit_eq_true n c _).mpr hi⟩

theorem hasFalse_iff (c : Code n) (j : Fin s) :
    hasBit n c j false ↔ labels n c j ≠ univ := by
  classical
  constructor
  · rintro ⟨⟨k,i⟩,h,hb⟩
    change k = j at h
    subst k
    intro he
    simp [bit,he] at hb
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp (fun hf => h (eq_univ_of_forall hf))
    exact ⟨⟨j,i⟩,rfl,by simp [bit,hi]⟩

variable (a b : ℕ)

theorem optLaw_invariant (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    LayerInvariant (n3 a b) (optLaw a b ha hb x hx hx') := by
  classical
  intro π hπ c
  rw [optLaw_p,optLaw_p]
  have he : (pullEquiv (n3 a b) π hπ) c ∈ mixCode a b ↔ c ∈ mixCode a b := by
    rw [mem_mixCode,mem_mixCode,← hasTrue_iff,← hasFalse_iff,
      ← hasTrue_iff,← hasFalse_iff,hasBit_pull_iff,hasBit_pull_iff]
  by_cases hc : c ∈ mixCode a b
  · rw [if_pos hc,if_pos (he.mpr hc)]
  · rw [if_neg hc,if_neg (fun hd => hc (he.mp hd))]

theorem mixed_fiber_any (ha : 0 < a) (hb : 0 < b) (S : Finset (Fin 3)) (hS : 1 ∈ S)
    (c : Ω3 a b) (hc : c ∈ mixCode a b) :
    fiber (n3 a b) (whole (n3 a b) S) c = {c} := by
  classical
  rw [mixCode_eq a b ha hb,mem_sdiff,mem_singleton] at hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc.1
  rcases p with ⟨j,u⟩
  have hj : j = 1 := by
    have := (mem_sigma.mp hp).1
    simpa [S1] using this
  subst j
  have hu : u.1 ≠ univ := by
    intro h
    apply hc.2
    unfold boundary
    simp only [Option.some.injEq,Sigma.mk.injEq,true_and,heq_eq_eq]
    exact Subtype.ext h
  exact mixed_fiber _ S 1 hS u hu

theorem optLaw_whole (ha : 0 < a) (hb : 2 ≤ b) (x : ℝ) (hx : 0 < x) (hx' : x < 1)
    (S : Finset (Fin 3)) (hS : 1 ∈ S) :
    entropy (n3 a b) (optLaw a b ha hb x hx.le hx'.le) (whole (n3 a b) S) =
      G3 a b x - ((1-x)/(2*2^a)) *
        ∑ d ∈ boundaries S, (gapCount (n3 a b) (gap S d) : ℝ) *
          Real.log (gapCount (n3 a b) (gap S d)) := by
  classical
  rw [entropy_loss_uniform_fibers _ _ _
    (optLaw_same_fiber a b ha hb x hx.le hx'.le S hS)]
  have he := optLaw_full a b ha hb x hx hx'
  rw [entropy_full,← shannon] at he
  rw [he,← log_fiber_sum _ (n3_pos a b ha (by omega)),mul_sum]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [optLaw_p]
  by_cases hm : c ∈ mixCode a b
  · rw [if_pos hm,mixed_fiber_any a b ha (by omega) S hS c hm]
    simp
  · rw [if_neg hm]

noncomputable def P3 (a b : ℕ) (ha : 0<a) (hb : 2≤b) (x : ℝ) (hx : 0 < x) (hx' : x<1)
    (S : Finset (Fin 3)) : ℝ :=
  entropy (n3 a b) (optLaw a b ha hb x hx.le hx'.le) (whole (n3 a b) S)

theorem P3_1 (ha : 0<a) (hb : 2≤b) (x : ℝ) (hx : 0<x) (hx' : x<1) :
    P3 a b ha hb x hx hx' S1 = F3 b x := by
  rw [P3,optLaw_whole a b ha hb x hx hx' S1 (by decide),bS1,G3_eq]
  simp [gS1a,gS1b,S0,S2,gapCount_single,n3,Real.log_pow]
  have hC : (2:ℝ)^a ≠ 0 := by positivity
  field_simp
  ring

theorem P3_01 (ha : 0<a) (hb : 2≤b) (x : ℝ) (hx : 0<x) (hx' : x<1) :
    P3 a b ha hb x hx hx' S01 = F3 b x + a*(1-x)*Real.log 2/2 := by
  rw [P3,optLaw_whole a b ha hb x hx hx' S01 (by decide),bS01,G3_eq]
  simp [gS01a,gS01b,gS01c,S2,gapCount_single,gapCount_empty,n3,Real.log_pow,
    show (some (0:Fin 3)) ≠ some 1 by decide]
  have hC : (2:ℝ)^a ≠ 0 := by positivity
  field_simp
  ring

theorem P3_12 (ha : 0<a) (hb : 2≤b) (x : ℝ) (hx : 0<x) (hx' : x<1) :
    P3 a b ha hb x hx hx' S12 = F3 b x + a*(1-x)*Real.log 2/2 := by
  rw [P3,optLaw_whole a b ha hb x hx hx' S12 (by decide),bS12,G3_eq]
  simp [gS12a,gS12b,gS12c,S0,gapCount_single,gapCount_empty,n3,Real.log_pow,
    show (some (1:Fin 3)) ≠ some 2 by decide]
  have hC : (2:ℝ)^a ≠ 0 := by positivity
  field_simp
  ring

theorem optLaw_attains (ha : 0<a) (hb : 2≤b) (x : ℝ) (hx : 0<x) (hx' : x<1)
    (submod : ShannonSubmodular (n3 a b))
    (hroot : F3 b x = b*((1-x)*Real.log 2/2)) :
    ∀ Q : Finset (Coord (n3 a b)),
      ((1-x)*Real.log 2/2)*Q.card ≤ entropy (n3 a b) (optLaw a b ha hb x hx.le hx'.le) Q := by
  classical
  let k := (1-x)*Real.log 2/2
  let p := optLaw a b ha hb x hx.le hx'.le
  let H := P3 a b ha hb x hx hx'
  have h1 : H S1 = b*k := (P3_1 a b ha hb x hx hx').trans hroot
  have h01 : H S01 = (a+b:ℕ)*k := by
    dsimp [H,k]; rw [P3_01 a b ha hb x hx hx',hroot]; push_cast; ring
  have h12 : H S12 = (a+b:ℕ)*k := by
    dsimp [H,k]; rw [P3_12 a b ha hb x hx hx',hroot]; push_cast; ring
  have hfull : entropy (n3 a b) p univ = T3 a b*k := by
    dsimp [p,k]
    rw [optLaw_full a b ha hb x hx hx',G3_eq,hroot,T3]
    push_cast; ring
  have hs0 := submod p (whole (n3 a b) S0) (whole (n3 a b) S1)
  have hs2 := submod p (whole (n3 a b) S1) (whole (n3 a b) S2)
  have hs02 := submod p (whole (n3 a b) S02) (whole (n3 a b) S1)
  rw [← whole_union,← whole_inter,show S0 ∪ S1 = S01 by decide,
    show S0 ∩ S1 = ∅ by decide,whole_empty,entropy_empty,add_zero] at hs0
  rw [← whole_union,← whole_inter,show S1 ∪ S2 = S12 by decide,
    show S1 ∩ S2 = ∅ by decide,whole_empty,entropy_empty,add_zero] at hs2
  rw [← whole_union,← whole_inter,show S02 ∪ S1 = univ by decide,
    show S02 ∩ S1 = ∅ by decide,whole_empty,whole_univ,entropy_empty,add_zero,hfull] at hs02
  change H S01 ≤ H S0 + H S1 at hs0
  change H S12 ≤ H S1 + H S2 at hs2
  change _ ≤ H S02 + H S1 at hs02
  have h0 : k*a ≤ H S0 := by push_cast at h01; linarith
  have h2 : k*a ≤ H S2 := by push_cast at h12; linarith
  have h02 : k*(2*a:ℕ) ≤ H S02 := by unfold T3 at hs02; push_cast at hs02 ⊢; linarith
  have hW (S : Finset (Fin 3)) : k*(whole (n3 a b) S).card ≤ H S := by
    rcases sum_S_cases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [whole_empty,H,P3,entropy_empty]
    · simpa [card_whole,S0,n3] using h0
    · simpa [card_whole,S1,n3,mul_comm] using h1.ge
    · simpa [card_whole,S2,n3] using h2
    · simpa [card_whole,S01,n3,show (0:Fin 3) ≠ 1 by decide,mul_comm] using h01.ge
    · simpa [card_whole,S12,n3,show (1:Fin 3) ≠ 2 by decide,Nat.add_comm,mul_comm] using h12.ge
    · simpa [card_whole,S02,n3,show (0:Fin 3) ≠ 2 by decide,two_mul] using h02
    · change _ ≤ entropy (n3 a b) p _
      rw [whole_univ,card_univ,card_coord,total_n3,hfull,mul_comm]
  obtain ⟨S,hS⟩ := corner_minimum _ p (optLaw_invariant a b ha hb x hx.le hx'.le) submod k
  intro Q
  have hh := hS Q
  have hw := hW S
  change entropy (n3 a b) p (whole (n3 a b) S) - k*(whole (n3 a b) S).card ≤
    entropy (n3 a b) p Q - k*Q.card at hh
  change k*(whole (n3 a b) S).card ≤ entropy (n3 a b) p (whole (n3 a b) S) at hw
  change k*Q.card ≤ entropy (n3 a b) p Q
  linarith

end Layered

