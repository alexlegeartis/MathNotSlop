import Survival
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod

namespace MS
open Set Finset
noncomputable section

/-- All triples of nonnegative multiplicities of the three translations,
with total at most n. -/
abbrev Triple (n : ℕ) :=
  {t : Fin (n+1) × Fin (n+1) × Fin (n+1) //
    t.1.val+t.2.1.val+t.2.2.val≤n}

def first {n : ℕ} (t : Triple n) : ℕ := t.1.1.val
def second {n : ℕ} (t : Triple n) : ℕ := t.1.1.val+t.1.2.1.val+1
def third {n : ℕ} (t : Triple n) : ℕ := t.1.1.val+t.1.2.1.val+t.1.2.2.val+2
theorem code_first_lt {n : ℕ} (t : Triple n) : first t<second t := by unfold first second; omega
theorem code_second_lt {n : ℕ} (t : Triple n) : second t<third t := by unfold second third; omega
theorem code_third_lt {n : ℕ} (t : Triple n) : third t<n+3 := by unfold third; have := t.2; omega

/-- Three bars: increasing positions k1, k1+k2+1, k1+k2+k3+2 in [n+3].
This injects the triples into the 3-subsets of [n+3]. -/
def tripleCode {n : ℕ} (t : Triple n) : ↥((range (n+3)).powersetCard 3) := by
  refine ⟨{first t,second t,third t},?_⟩
  rw [mem_powersetCard]
  refine ⟨?_,?_⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    apply Finset.mem_range.mpr
    rcases hj with rfl|rfl|rfl
    · exact (code_first_lt t).trans ((code_second_lt t).trans (code_third_lt t))
    · exact (code_second_lt t).trans (code_third_lt t)
    · exact code_third_lt t
  · simp [ne_of_lt (code_first_lt t),ne_of_lt (code_second_lt t),
      ne_of_lt ((code_first_lt t).trans (code_second_lt t))]

theorem tripleCode_injective (n : ℕ) : Function.Injective (@tripleCode n) := by
  intro t u h
  have he : ({first t,second t,third t} : Finset ℕ) =
      {first u,second u,third u} := congrArg Subtype.val h
  have h1 : first t=first u := by
    apply le_antisymm
    · have hmem : first u∈({first t,second t,third t}:Finset ℕ) := by rw [he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with e|e|e
      · exact e.symm.le
      · rw [e]; exact (code_first_lt t).le
      · rw [e]; exact ((code_first_lt t).trans (code_second_lt t)).le
    · have hmem : first t∈({first u,second u,third u}:Finset ℕ) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with e|e|e
      · exact e.symm.le
      · rw [e]; exact (code_first_lt u).le
      · rw [e]; exact ((code_first_lt u).trans (code_second_lt u)).le
  have h3 : third t=third u := by
    apply le_antisymm
    · have hmem : third t∈({first u,second u,third u}:Finset ℕ) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with e|e|e
      · rw [e]; exact ((code_first_lt u).trans (code_second_lt u)).le
      · rw [e]; exact (code_second_lt u).le
      · exact e.le
    · have hmem : third u∈({first t,second t,third t}:Finset ℕ) := by rw [he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with e|e|e
      · rw [e]; exact ((code_first_lt t).trans (code_second_lt t)).le
      · rw [e]; exact (code_second_lt t).le
      · exact e.le
  have h2 : second t=second u := by
    have hmem : second t∈({first u,second u,third u}:Finset ℕ) := by rw [← he]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with e|e|e
    · exact False.elim ((ne_of_gt (code_first_lt t)) (e.trans h1.symm))
    · exact e
    · exact False.elim ((ne_of_lt (code_second_lt t)) (e.trans h3.symm))
  unfold first at h1
  unfold second at h2
  unfold third at h3
  apply Subtype.ext
  apply Prod.ext (Fin.ext h1)
  apply Prod.ext
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

theorem triple_card_le (n : ℕ) : Fintype.card (Triple n) ≤ (n+3).choose 3 := by
  classical
  have h := Fintype.card_le_of_injective (@tripleCode n) (tripleCode_injective n)
  simpa only [Fintype.card_coe,card_powersetCard,card_range] using h

/-- Actual displacement sums, with coincidences counted only once. -/
def displacement (P : Param) {n : ℕ} (t : Triple n) : ℝ :=
  (t.1.1.val:ℝ) - t.1.2.1.val*P.a - t.1.2.2.val*P.d

def dispSet (P : Param) (n : ℕ) : Finset ℝ := univ.image (displacement P (n:=n))

theorem mem_dispSet (P : Param) (n : ℕ) (z : ℝ) :
    z∈dispSet P n ↔ ∃ i j k : ℕ, i+j+k≤n ∧ z=(i:ℝ)-j*P.a-k*P.d := by
  constructor
  · intro hz
    obtain ⟨t,_,ht⟩ := mem_image.mp hz
    exact ⟨t.1.1.val,t.1.2.1.val,t.1.2.2.val,t.2,ht.symm⟩
  · rintro ⟨i,j,k,h,rfl⟩
    let t : Triple n := ⟨(⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩),h⟩
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩

def cuts (P : Param) (n : ℕ) : Finset ℝ :=
  (dispSet P n).image (fun z=> -z) ∪ (dispSet P n).image (fun z=> P.R-z)

theorem cuts_card (P : Param) (n : ℕ) : (cuts P n).card≤2*(n+3).choose 3 := by
  have hs : (dispSet P n).card≤(n+3).choose 3 := by
    exact (card_image_le.trans (by simpa using triple_card_le n))
  unfold cuts
  have hi := card_image_le (s:=dispSet P n) (f:=fun z=> -z)
  have hj := card_image_le (s:=dispSet P n) (f:=fun z=> P.R-z)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem disp_zero (P : Param) (n : ℕ) : 0∈dispSet P n :=
  (mem_dispSet P n _).mpr ⟨0,0,0,by omega,by simp⟩
theorem zero_cut (P : Param) (n : ℕ) : 0∈cuts P n := by
  apply Finset.mem_union_left
  exact mem_image.mpr ⟨0,disp_zero P n,neg_zero⟩
theorem R_cut (P : Param) (n : ℕ) : P.R∈cuts P n := by
  apply Finset.mem_union_right
  exact mem_image.mpr ⟨0,disp_zero P n,sub_zero _⟩

theorem disp_mono (P : Param) (n : ℕ) : dispSet P n⊆dispSet P (n+1) := by
  intro z hz
  obtain ⟨i,j,k,h,he⟩ := (mem_dispSet P n z).mp hz
  exact (mem_dispSet P (n+1) z).mpr ⟨i,j,k,by omega,he⟩
theorem cuts_mono (P : Param) (n : ℕ) : cuts P n⊆cuts P (n+1) :=
  union_subset_union (image_subset_image (disp_mono P n)) (image_subset_image (disp_mono P n))

theorem disp_shift (P : Param) (n : ℕ) {z d : ℝ} (hz : z∈dispSet P n)
    (hd : d=1 ∨ d= -P.a ∨ d= -P.d) : z+d∈dispSet P (n+1) := by
  obtain ⟨i,j,k,h,he⟩ := (mem_dispSet P n z).mp hz
  apply (mem_dispSet P (n+1) _).mpr
  rcases hd with rfl|rfl|rfl
  · exact ⟨i+1,j,k,by omega,by rw [he]; push_cast; ring⟩
  · exact ⟨i,j+1,k,by omega,by rw [he]; push_cast; ring⟩
  · exact ⟨i,j,k+1,by omega,by rw [he]; push_cast; ring⟩

theorem cut_shift (P : Param) (n : ℕ) {z d : ℝ} (hz : z∈cuts P n)
    (hd : d=1 ∨ d= -P.a ∨ d= -P.d) : z-d∈cuts P (n+1) := by
  rcases mem_union.mp hz with h|h
  · obtain ⟨t,ht,he⟩ := mem_image.mp h
    exact Finset.mem_union_left _ (mem_image.mpr ⟨t+d,disp_shift P n ht hd,by rw [← he]; ring⟩)
  · obtain ⟨t,ht,he⟩ := mem_image.mp h
    exact Finset.mem_union_right _ (mem_image.mpr ⟨t+d,disp_shift P n ht hd,by rw [← he]; ring⟩)

def NoCuts (P : Param) (n : ℕ) (x y : ℝ) : Prop :=
  ∀ z∈cuts P n, z∉Icc x y

theorem no_cut_shift (P : Param) (n : ℕ) {x y d : ℝ}
    (h : NoCuts P (n+1) x y) (hd : d=1 ∨ d= -P.a ∨ d= -P.d) :
    NoCuts P n (x+d) (y+d) := by
  intro z hz hmem
  exact h (z-d) (cut_shift P n hz hd) ⟨by linarith [hmem.1],by linarith [hmem.2]⟩

/-- Each finite-horizon value is constant on every component away from
the finite set of translated terminal cuts. No boundary-continuity convention. -/
theorem finite_constant (P : Param) (n : ℕ) {x y : ℝ} (hxy : x≤y)
    (hn : NoCuts P n x y) : v P n x=v P n y := by
  induction n generalizing x y with
  | zero =>
    change base P x=base P y
    unfold base
    by_cases h : P.R≤x
    · rw [if_pos h,if_pos (h.trans hxy)]
    · have hy : ¬ P.R≤y := fun e => hn P.R (R_cut P 0) ⟨le_of_not_ge h,e⟩
      rw [if_neg h,if_neg hy]
  | succ n ih =>
    change T P (v P n) x=T P (v P n) y
    by_cases hx : x≤0
    · have hy : y≤0 := by
        by_contra h
        exact hn 0 (zero_cut P (n+1)) ⟨hx,(lt_of_not_ge h).le⟩
      rw [T_low _ _ hx,T_low _ _ hy]
    by_cases hxR : P.R≤x
    · rw [T_high _ _ hxR,T_high _ _ (hxR.trans hxy)]
    have hyR : ¬P.R≤y := fun h => hn P.R (R_cut P (n+1)) ⟨le_of_not_ge hxR,h⟩
    have hi : Interior P x := ⟨lt_of_not_ge hx,lt_of_not_ge hxR⟩
    have hj : Interior P y := ⟨hi.1.trans_le hxy,lt_of_not_ge hyR⟩
    rw [T_inside _ _ hi,T_inside _ _ hj]
    have ha := ih (x:=x+1) (y:=y+1) (by linarith) (no_cut_shift P n hn (Or.inl rfl))
    have hb := ih (x:=x-P.d) (y:=y-P.d) (by linarith)
      (by simpa only [sub_eq_add_neg] using no_cut_shift P n hn (Or.inr (Or.inr rfl)))
    have hf := ih (x:=x-P.a) (y:=y-P.a) (by linarith)
      (by simpa only [sub_eq_add_neg] using no_cut_shift P n hn (Or.inr (Or.inl rfl)))
    unfold A B F
    rw [ha,hb,hf]

end
end MS
