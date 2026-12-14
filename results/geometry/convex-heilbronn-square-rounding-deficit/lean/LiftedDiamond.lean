import Diamond
import ArcRounding
import Mathlib.Algebra.Order.Floor.Semiring

namespace OSP.HeilbronnRounding
open scoped BigOperators

noncomputable def phase (t : ℝ) : ℝ×ℝ :=
  rot^[⌊t⌋₊] (sideVec (t-(⌊t⌋₊:ℝ)))

theorem phase_period {t : ℝ} (ht : 0≤t) : phase (t+4)=phase t := by
  have H : ⌊t+4⌋₊=⌊t⌋₊+4 := Nat.floor_add_natCast ht 4
  unfold phase
  rw [H]
  push_cast
  rw [show t+4-((⌊t⌋₊:ℝ)+4)=t-(⌊t⌋₊:ℝ) by ring,Function.iterate_add_apply]
  congr 1
  simp [Function.iterate_succ_apply,rot]

theorem cross_same_rotate (k : ℕ) (x y : ℝ×ℝ) :
    cross (rot^[k] x) (rot^[k] y)=cross x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',cross_rot,ih]

theorem phase_cases {t v : ℝ} (ht : 0≤t) (hv : t≤v) (hshort : v<t+2) :
    let a := (⌊t⌋₊:ℝ)+1-t
    let b := v-(⌊v⌋₊:ℝ)
    let q := cross (phase t) (phase v)
    0≤a ∧ a≤1 ∧ 0≤b ∧ b≤1 ∧
    ((⌊v⌋₊=⌊t⌋₊ ∧ q=v-t) ∨
     (⌊v⌋₊=⌊t⌋₊+1 ∧ q=a+b-2*a*b ∧ v-t=a+b) ∨
     (⌊v⌋₊=⌊t⌋₊+2 ∧ q=1-a-b ∧ v-t=a+1+b)) := by
  have A := Nat.floor_le ht
  have B := Nat.lt_floor_add_one t
  have C := Nat.floor_le (ht.trans hv)
  have D := Nat.lt_floor_add_one v
  have Hlo := Nat.floor_mono hv
  have Hhi : ⌊v⌋₊<⌊t⌋₊+3 := (Nat.floor_lt (ht.trans hv)).2 (by push_cast; linarith)
  have Ha : t-(⌊t⌋₊:ℝ)=1-((⌊t⌋₊:ℝ)+1-t) := by ring
  dsimp
  refine ⟨by linarith only [B],by linarith only [A],by linarith only [C],by linarith only [D],?_⟩
  have E : ⌊v⌋₊=⌊t⌋₊ ∨ ⌊v⌋₊=⌊t⌋₊+1 ∨ ⌊v⌋₊=⌊t⌋₊+2 := by omega
  rcases E with E|E|E
  · refine Or.inl ⟨E,?_⟩
    unfold phase
    rw [E,cross_same_rotate]
    unfold sideVec cross
    simp
    ring
  · refine Or.inr (Or.inl ⟨E,?_,?_⟩)
    · unfold phase
      rw [E,Function.iterate_add_apply,cross_same_rotate,Ha]
      exact diamond_one_corner _ _
    · rw [E]; push_cast; ring
  · refine Or.inr (Or.inr ⟨E,?_,?_⟩)
    · unfold phase
      rw [E,Function.iterate_add_apply,cross_same_rotate,Ha]
      exact diamond_two_corners _ _
    · rw [E]; push_cast; ring

theorem phase_defect_nonneg {t v : ℝ} (ht : 0≤t) (hv : t≤v) (hshort : v<t+2) :
    cross (phase t) (phase v) ≤ v-t := by
  obtain ⟨ha,hA,hb,hB,H⟩ := phase_cases ht hv hshort
  rcases H with H|H|H
  · rw [H.2]
  · rw [H.2.1,H.2.2]
    nlinarith only [mul_nonneg ha hb]
  · rw [H.2.1,H.2.2]
    linarith only [ha,hb]

theorem near_crossed_corner {t v δ : ℝ} (c : ℕ) (ht : 0≤t) (hc : t<(c:ℝ))
    (hv : (c:ℝ)≤v) (hshort : v<t+2) (hδ : 0≤δ)
    (hdef : v-t-cross (phase t) (phase v)≤2*δ) :
    (c:ℝ)-t≤Real.sqrt δ ∨ v-c≤Real.sqrt δ := by
  have htv : t≤v := hc.le.trans hv
  obtain ⟨ha,hA,hb,hB,H⟩ := phase_cases ht htv hshort
  have C1 : ⌊t⌋₊<c := (Nat.floor_lt ht).2 hc
  have C2 : c≤⌊v⌋₊ := Nat.le_floor hv
  rcases H with H|H|H
  · omega
  · have K : c=⌊t⌋₊+1 := by omega
    have K' : (c:ℝ)=(⌊t⌋₊:ℝ)+1 := by exact_mod_cast K
    let a := (⌊t⌋₊:ℝ)+1-t
    let b := v-(⌊v⌋₊:ℝ)
    have p : a+b-cross (sideVec (1-a)) (rot (sideVec b))≤2*δ := by
      rw [diamond_one_corner]
      linarith only [hdef,H.2.1,H.2.2]
    have J := one_corner_close ha hb hδ p
    have K'' : (c:ℝ)=(⌊v⌋₊:ℝ) := by exact_mod_cast (show c=⌊v⌋₊ by omega)
    rcases min_le_iff.mp J with ha0|hb0
    · exact Or.inl (by simpa only [K',a] using ha0)
    · exact Or.inr (by simpa only [K'',b] using hb0)
  · let a := (⌊t⌋₊:ℝ)+1-t
    let b := v-(⌊v⌋₊:ℝ)
    have p : a+1+b-cross (sideVec (1-a)) (rot (rot (sideVec b)))≤2*δ := by
      rw [diamond_two_corners]
      linarith only [hdef,H.2.1,H.2.2]
    have J := two_corners_close ha hA hb hB hδ p
    by_cases K : c=⌊t⌋₊+1
    · left; have K' : (c:ℝ)=(⌊t⌋₊:ℝ)+1 := by exact_mod_cast K
      simpa only [K',a] using J.1
    · right; have K' : (c:ℝ)=(⌊v⌋₊:ℝ) := by exact_mod_cast (show c=⌊v⌋₊ by omega)
      simpa only [K',b] using J.2

#print axioms phase_cases
#print axioms near_crossed_corner
end OSP.HeilbronnRounding
