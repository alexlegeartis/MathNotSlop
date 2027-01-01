import Layout

open Finset Function
namespace Christensen

theorem outside_two {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    ∃ z, z≠x ∧ z≠y := by
  have hc : ({x,y} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have hh := Finset.card_le_two (a:=x) (b:=y)
    simp; omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨z,by simpa using hz⟩

theorem outside_four {n : ℕ} (hn : 5 ≤ n) (x y u v : Fin n) :
    ∃ z, z≠x ∧ z≠y ∧ z≠u ∧ z≠v := by
  have hc : ({x,y,u,v} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have hh := Finset.card_le_four (a:=x) (b:=y) (c:=u) (d:=v)
    simp; omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨z,by simpa using hz⟩

theorem one_inj {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (@oneOut n) := by
  intro x y he
  obtain ⟨z,hzx,hzy⟩ := outside_two hn x y
  have hh (i : Fin n) : i≠x ↔ i≠y := by
    rw [← same_one_anchor hzx,he,same_one_anchor hzy]
  by_contra hc
  exact (hh x).mpr hc rfl

theorem one_two_ne {n : ℕ} (hn : 5 ≤ n) (x y u : Fin n)
    (b : Bool) (hyu : y≠u) :
    oneOut x ≠ twoOut y u b := by
  intro he
  obtain ⟨z,hzx,hzy,hzu,_⟩ := outside_four hn x y u u
  have hh (i : Fin n) : i≠x ↔ i≠y ∧ i≠u := by
    rw [← same_one_anchor hzx,he,same_two_anchor b hyu hzy hzu]
  have hyx : y=x := by
    by_contra hc
    exact ((hh y).mp hc).1 rfl
  have hux : u=x := by
    by_contra hc
    exact ((hh u).mp hc).2 rfl
  exact hyu (hyx.trans hux.symm)

theorem two_sorted_inj {n : ℕ} (hn : 5 ≤ n) {x y u v : Fin n} {b c : Bool}
    (hxy : x<y) (huv : u<v) (he : twoOut x y b = twoOut u v c) :
    x=u ∧ y=v ∧ b=c := by
  obtain ⟨z,hzx,hzy,hzu,hzv⟩ := outside_four hn x y u v
  have hh (i : Fin n) : i≠x ∧ i≠y ↔ i≠u ∧ i≠v := by
    rw [← same_two_anchor b hxy.ne hzx hzy,he,same_two_anchor c huv.ne hzu hzv]
  have hx : x=u ∨ x=v := by
    by_contra hc
    push Not at hc
    exact ((hh x).mpr hc).1 rfl
  have hy : y=u ∨ y=v := by
    by_contra hc
    push Not at hc
    exact ((hh y).mpr hc).2 rfl
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [hx,hy] at hxy; exact (lt_irrefl _ hxy).elim
  · subst u; subst v
    refine ⟨rfl,rfl,?_⟩
    have hc : b=true ↔ c=true := by
      rw [← same_two_pair b hxy.ne,he,same_two_pair c hxy.ne]
    cases b <;> cases c <;> simp_all
  · rw [hx,hy] at hxy; exact (lt_asymm hxy huv).elim
  · rw [hx,hy] at hxy; exact (lt_irrefl _ hxy).elim

/-- A one-outsider host has precisely the two deletion positions for the
    retained outsider's pattern rank a. -/
theorem one_contains_iff {k : ℕ} (hk : 4 ≤ k) (x : Fin (k+1)) (a : Fin k) :
    Contains (oneOut x) (oneOut a) ↔ x=a.castSucc ∨ x=a.succ := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (contains_delete _ _).mp h
    rcases classify_delete (by omega : 2≤k) _ p a hp with he|⟨b,he⟩
    · have hxe := one_inj (by omega : 3≤k+1) he
      by_cases hp' : a.castSucc<p
      · exact Or.inl (hxe.trans (Fin.succAbove_of_castSucc_lt p a hp'))
      · exact Or.inr (hxe.trans (Fin.succAbove_of_le_castSucc p a (le_of_not_gt hp')))
    · exact (one_two_ne (by omega : 5≤k+1) x (p.succAbove a) p b
        (Fin.succAbove_ne p a) he).elim
  · rintro (rfl|rfl)
    · apply (contains_delete _ _).mpr
      exact ⟨Fin.last k,by simpa using one_delete (Fin.last k) a⟩
    · apply (contains_delete _ _).mpr
      exact ⟨0,by simpa using one_delete (0:Fin (k+1)) a⟩

/-- For sorted outsiders x<y, keeping x gives pattern rank x, and
    keeping y after deleting x gives pattern rank y−1. -/
theorem two_contains_iff {k : ℕ} (hk : 4 ≤ k) {x y : Fin (k+1)} (hxy : x<y)
    (b : Bool) (a : Fin k) :
    Contains (twoOut x y b) (oneOut a) ↔ x=a.castSucc ∨ y=a.succ := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (contains_delete _ _).mp h
    rcases classify_delete (by omega : 2≤k) _ p a hp with he|⟨c,he⟩
    · exact (one_two_ne (by omega : 5≤k+1) (p.succAbove a) x y b hxy.ne he.symm).elim
    · by_cases hp' : a.castSucc<p
      · rw [Fin.succAbove_of_castSucc_lt p a hp'] at he
        exact Or.inl (two_sorted_inj (by omega : 5≤k+1) hxy hp' he).1
      · have hp'' : p≤a.castSucc := le_of_not_gt hp'
        rw [Fin.succAbove_of_le_castSucc p a hp''] at he
        have hlt : p<a.succ := Fin.le_castSucc_iff.mp hp''
        rw [two_swap _ _ c hlt.ne.symm] at he
        exact Or.inr (two_sorted_inj (by omega : 5≤k+1) hxy hlt he).2.1
  · rintro (he|he)
    · apply (contains_delete _ _).mpr
      refine ⟨y,?_⟩
      have ha : y.succAbove a = x := by rw [Fin.succAbove_of_castSucc_lt y a (he ▸ hxy),← he]
      simpa only [ha] using two_delete y a b
    · apply (contains_delete _ _).mpr
      refine ⟨x,?_⟩
      have ha : x.succAbove a = y := by
        rw [Fin.succAbove_of_le_castSucc x a (Fin.le_castSucc_iff.mpr (he ▸ hxy)),← he]
      rw [two_swap x y b hxy.ne]
      simpa only [ha] using two_delete x a b

end Christensen
