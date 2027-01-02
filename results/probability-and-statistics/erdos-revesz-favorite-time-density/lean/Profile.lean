import NB
namespace ER

noncomputable def chain (s : Stack) (site : ℕ → ℤ) (b : Bool)
    (imm : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => nb s (site i) b (chain s site b imm k i + imm i)

noncomputable def lc (s : Stack) (x : ℕ) (k : ℕ) : ℕ → ℕ :=
  chain s (fun i => (x:ℤ)-1-(i:ℤ)) true (fun i => if i < x then 1 else 0) k

noncomputable def rc (s : Stack) (x : ℕ) (j : ℕ) : ℕ → ℕ :=
  chain s (fun i => (x:ℤ)+1+(i:ℤ)) false (fun _ => 0) j

def leftK (s : Stack) (x h : ℕ) : ℕ := scount s x false (h-1)

variable {f : Path} {s : Stack} (hf : follows f s)
  (hz : f 0 = 0) (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1)

include hf hz hs in
lemma left_states {x : ℕ} {t h : ℕ} (ht : f t = (x:ℤ)) (hh : occ f (t+1) x = h) :
    ∀ i : ℕ, lc s x (leftK s x h) i = down f t ((x:ℤ)-1-i) := by
  have C : occ f t x = h-1 := by rw [occ_succ,if_pos ht] at hh; omega
  intro i
  induction i with
  | zero =>
    simp only [lc,chain,Nat.cast_zero,sub_zero,leftK]
    rw [← C]
    exact (departures hf hs x t).2.symm
  | succ i ih =>
    simp only [lc,chain] at ih ⊢
    rw [ih]
    let y : ℤ := (x:ℤ)-1-i
    have H := flux hz hs t (y+1)
    have hxy : y < f t := by rw [ht]; dsimp [y]; omega
    have e : up f t (y+1) = down f t y + (if i < x then 1 else 0) := by
      have h1 : y+1 ≤ f t := by omega
      rw [if_pos h1] at H
      have h2 : (y+1)-1=y := by omega
      rw [h2] at H
      by_cases hi : i < x
      · have hb : ¬ y+1 ≤ 0 := by dsimp [y]; omega
        simp only [if_neg hb,if_pos hi] at H ⊢
        omega
      · have hb : y+1 ≤ 0 := by dsimp [y]; omega
        simp only [if_pos hb,if_neg hi] at H ⊢
        omega
    have E := (nb_of_exit hf hs t y (ne_of_lt hxy)).1 hxy
    change nb s y true (down f t y + (if i < x then 1 else 0)) = _
    rw [← e,← E]
    congr 1
    dsimp [y]
    push_cast
    omega

include hf hz hs in
lemma right_states {x : ℕ} {t h : ℕ} (ht : f t = (x:ℤ)) (hh : occ f (t+1) x = h) :
    ∀ i : ℕ, rc s x (h-1-leftK s x h) i = up f t ((x:ℤ)+1+i) := by
  have C : occ f t x = h-1 := by rw [occ_succ,if_pos ht] at hh; omega
  intro i
  induction i with
  | zero =>
    simp only [rc,chain,Nat.cast_zero,add_zero,leftK]
    rw [←C]
    have H := scount_total s x true (occ f t x)
    change scount s x true (occ f t x) + scount s x false (occ f t x) = _ at H
    rw [(departures hf hs x t).1]
    omega
  | succ i ih =>
    simp only [rc,chain] at ih ⊢
    rw [ih,add_zero]
    let y : ℤ := (x:ℤ)+1+i
    have hxy : f t < y := by rw [ht]; dsimp [y]; omega
    have H := flux hz hs t y
    have hp : ¬ y ≤ 0 := by dsimp [y]; omega
    simp only [if_neg hp,if_neg (not_le_of_gt hxy),add_zero] at H
    have E := (nb_of_exit hf hs t y (ne_of_gt hxy)).2 hxy
    change nb s y false (up f t y) = _
    rw [H,←E]
    congr 1

include hf hz hs in
lemma left_profile {x : ℕ} {t h : ℕ} (ht : f t = (x:ℤ)) (hh : occ f (t+1) x = h)
    (i : ℕ) :
    occ f (t+1) ((x:ℤ)-1-i) = lc s x (leftK s x h) i +
      lc s x (leftK s x h) (i+1) + (if i < x then 1 else 0) := by
  rw [left_states hf hz hs ht hh, left_states hf hz hs ht hh]
  let y : ℤ := (x:ℤ)-1-i
  have e : (x:ℤ)-1-((i+1:ℕ):ℤ) = y-1 := by dsimp [y]; push_cast; omega
  rw [e]
  change occ f (t+1) y = down f t y + down f t (y-1) + (if i < x then 1 else 0)
  rw [arrivals hz hs]
  have F := flux hz hs t y
  have hxy : y ≤ f t := by rw [ht]; dsimp [y]; omega
  rw [if_pos hxy] at F
  by_cases hi : i < x
  · have hy : 0 ≤ y := by dsimp [y]; omega
    rcases hy.eq_or_lt with he|he
    · simp [←he,if_pos hi] at F ⊢
      omega
    · simp [not_le_of_gt he,ne_of_gt he,hi] at F ⊢
      omega
  · have hy : y < 0 := by dsimp [y]; omega
    simp [hy.le,ne_of_lt hy,hi] at F ⊢
    omega

include hf hz hs in
lemma right_profile {x : ℕ} {t h : ℕ} (ht : f t = (x:ℤ)) (hh : occ f (t+1) x = h)
    (i : ℕ) :
    occ f (t+1) ((x:ℤ)+1+i) = rc s x (h-1-leftK s x h) i +
      rc s x (h-1-leftK s x h) (i+1) := by
  rw [right_states hf hz hs ht hh, right_states hf hz hs ht hh]
  let y : ℤ := (x:ℤ)+1+i
  have e : (x:ℤ)+1+((i+1:ℕ):ℤ) = y+1 := by dsimp [y]; push_cast; omega
  rw [e]
  change occ f (t+1) y = up f t y + up f t (y+1)
  rw [arrivals hz hs]
  have F := flux hz hs t (y+1)
  have hxy : f t < y+1 := by rw [ht]; dsimp [y]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have hy' : ¬ y+1 ≤ 0 := by omega
  have E : y+1-1=y := by omega
  rw [E,if_neg hy',if_neg (not_le_of_gt hxy),add_zero,add_zero] at F
  simp [ne_of_gt hy,F]

end ER
