import Base
namespace ER
open Finset
lemma height_eq_of_tie {f : Path} {n : ℕ} (ht : tie f (n+1)) :
    height f (n+1) = height f n := by
  obtain ⟨x,y,hne,hx,hy⟩ := ht
  apply le_antisymm _ (height_mono f (Nat.le_succ n))
  by_cases H : f n = x
  · have H' : f n ≠ y := H ▸ hne
    rw [←hy,occ_succ,if_neg H',add_zero]
    exact occ_le_height f n y
  · rw [←hx,occ_succ,if_neg H,add_zero]
    exact occ_le_height f n x

lemma no_tie_one (f : Path) : ¬ tie f 1 := by
  rintro ⟨x,y,hxy,hx,hy⟩
  have hp := height_pos f (show 0<1 by decide)
  have ex := (occ_pos_iff f 1 x).mp (show 0 < occ f 1 x by rw [hx]; exact hp)
  have ey := (occ_pos_iff f 1 y).mp (show 0 < occ f 1 y by rw [hy]; exact hp)
  obtain ⟨i,hi,he⟩ := ex
  obtain ⟨j,hj,hf⟩ := ey
  have hij : i = j := by omega
  exact hxy (he.symm.trans (hij ▸ hf))

lemma start_of_new_tie {f : Path} {n : ℕ} (ht : tie f (n+1)) (hprev : ¬tie f n) :
    enters f n (height f (n+1)) := by
  have hh := height_eq_of_tie ht
  obtain ⟨x,y,hxy,hx,hy⟩ := ht
  have hold (z : ℤ) (hz : z ≠ f n) (he : occ f (n+1) z = height f (n+1)) :
      occ f n z = height f n := by
    rw [occ_succ,if_neg (Ne.symm hz),add_zero,hh] at he
    exact he
  have hcur : occ f (n+1) (f n) = height f (n+1) := by
    by_contra H
    have Hx : x ≠ f n := fun h => H (h ▸ hx)
    have Hy : y ≠ f n := fun h => H (h ▸ hy)
    exact hprev ⟨x,y,hxy,hold _ Hx hx,hold _ Hy hy⟩
  have Hex : ∃ z, z ≠ f n ∧ occ f (n+1) z = height f (n+1) := by
    by_cases H : x = f n
    · exact ⟨y,fun h => hxy (H.trans h.symm),hy⟩
    · exact ⟨x,H,hx⟩
  obtain ⟨z,hz,hzh⟩ := Hex
  refine ⟨hcur,rfl,z,hz,hzh,?_⟩
  intro u hu
  by_cases h : u = f n
  · exact Or.inl h
  · right
    by_contra H
    exact hprev ⟨u,z,H,hold u h hu,hold z hz hzh⟩

def survive (f : Path) (t j : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ j → f (t+i) ≠ f t

lemma survive_anti (f : Path) {t i j : ℕ} (h : i≤j) :
    survive f t j → survive f t i :=
  fun H k hk hki => H k hk (hki.trans h)

lemma witness (f : Path) (n : ℕ) (ht : tie f (n+1)) :
    ∃ t, 0<t ∧ t≤n ∧ enters f t (height f (n+1)) ∧ survive f t (n-t) := by
  induction n with
  | zero => exact (no_tie_one f ht).elim
  | succ n ih =>
    by_cases hp : tie f (n+1)
    · obtain ⟨t,ht0,htn,he,hs⟩ := ih hp
      have hh := height_eq_of_tie ht
      refine ⟨t,ht0,htn.trans (Nat.le_succ _),hh.symm ▸ he,?_⟩
      intro i hi hin
      by_cases h : i ≤ n-t
      · exact hs i hi h
      · have htni : t+i=n+1 := by omega
        rw [htni]
        intro e
        have h1 : occ f (t+1) (f t) = height f (n+1) := he.1
        have hb : occ f (t+1) (f t) ≤ occ f (n+1) (f t) := occ_mono f (f t) (show t+1≤n+1 by omega)
        rw [h1] at hb
        have hu := occ_le_height f (n+2) (f t)
        rw [occ_succ,if_pos e,hh] at hu
        omega
    · refine ⟨n+1,Nat.succ_pos _,le_rfl,start_of_new_tie ht hp,?_⟩
      intro i hi hin
      omega

lemma visit_unique (f : Path) {t s h : ℕ} {x : ℤ}
    (ht : f t = x) (hs : f s = x) (h1 : occ f (t+1) x = h)
    (h2 : occ f (s+1) x = h) : t = s := by
  wlog H : t ≤ s generalizing t s
  · exact (this hs ht h2 h1 (by omega)).symm
  by_contra Hne
  have hle : occ f (t+1) x ≤ occ f s x := occ_mono f x (show t+1≤s by omega)
  rw [h1] at hle
  rw [occ_succ,if_pos hs] at h2
  omega

end ER
