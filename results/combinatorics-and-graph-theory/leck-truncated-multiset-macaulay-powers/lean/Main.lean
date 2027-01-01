import Product
import Witness
import ModelBridge
import OrderEncoding
open Finset
open scoped BigOperators
namespace Leck
noncomputable section
variable {m n k : ℕ}

def IsMin (x : Pt m n k) (s : ℕ) : Prop :=
  ∀ y : Pt m n k, rk y=rk x →
    (upper rk leP s x).card≤(upper rk leP s y).card

lemma interior_top_higher (hm : 1≤m) (hk : 2≤k) (hkn : k≤n-2) :
    k<topRank m n k := by
  have H : 1*k<(n-1)*k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have H' : (n-1)*k≤m*((n-1)*k) := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((n-1)*k) hm
  exact (by simpa only [one_mul] using H : k<(n-1)*k).trans_le H'

lemma boundary_top_higher (hm : 2≤m) (hn : 3≤n) :
    2*n-3<topRank m n (n-1) := by
  have H : n-1≤(n-1)*(n-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (n-1) (show 1≤n-1 by omega)
  have H' : 2*(n-1)≤topRank m n (n-1) := Nat.mul_le_mul hm H
  omega

/-- At rank k no singleton simultaneously minimizes the next rank and
top rank shadow, in the full interior parameter range. -/
theorem interior_incompatible (hm : 1≤m) (hk : 2≤k) (hkn : k≤n-2)
    (x : Pt m n k) (hx : rk x=k) (h₁ : IsMin x (k+1))
    (h₂ : IsMin x (topRank m n k)) : False := by
  classical
  let j : Fin m := ⟨0,by omega⟩
  let p : Pt m n k := oneBlock j 1 (k-1) (by omega) (by omega) (by omega)
  let q : Pt m n k := oneBlock j 2 (k-2) (by omega) (by omega) (by omega)
  have hp : rk p=k := by
    dsimp [p]
    rw [oneBlock_rank]
    omega
  have hq : rk q=k := by
    dsimp [q]
    rw [oneBlock_rank]
    omega
  have hsat : ∃ c, v x c=k := by
    by_contra hn
    have Hno : ∀ c, v x c≠k := fun c h => hn ⟨c,h⟩
    have Hsup := support_rank x
    have Hblk : (blocked x).card=0 := noSat_noBlocked x Hno (by omega)
    have hpos : 0<(blocked p).card := card_pos.mpr
      ⟨(j,⟨0,by omega⟩),(mem_blocked _ _).mpr (Or.inl (by
        dsimp [p]; rw [oneBlock_sat]; omega))⟩
    have hmin := h₁ p (hp.trans hx.symm)
    have Hx := next_shadow_card x
    have Hp := next_shadow_card p
    rw [hx,Hblk,Nat.sub_zero] at Hx
    rw [hp] at Hp
    rw [Hx,Hp] at hmin
    have hmn : 0<m*n := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨c,hc⟩ := hsat
  have Hsup := sat_support_bound x c (by omega) hc
  have H1 : totalSupport x≤1 := by omega
  have Hgap := interior_gap hm (show 4≤n by omega) (support x) H1
  have Htop := top_shadow_card x (by omega)
  have hmin := h₂ q (hq.trans hx.symm)
  rw [Htop] at hmin
  have Hq : (upper rk leP (topRank m n k) q).card=(n-2)*n^(m-1) := by
    dsimp [q]
    exact oneBlock_top _ _ _ _ _ _
  rw [Hq] at hmin
  exact (not_lt_of_ge hmin) Hgap

/-- Every m≥1 in the full first parameter range is non-Macaulay. -/
theorem interior_not_macaulay (hm : 1≤m) (hk : 2≤k) (hkn : k≤n-2) :
    ¬ Macaulay (rk (m:=m) (n:=n) (k:=k)) leP := by
  intro hM
  let j : Fin m := ⟨0,by omega⟩
  let p : Pt m n k := oneBlock j 1 (k-1) (by omega) (by omega) (by omega)
  have hp : rk p=k := by dsimp [p]; rw [oneBlock_rank]; omega
  obtain ⟨x,hx,hmin⟩ := singleton_minimizer point_ranked hM
    (show (level (rk (m:=m) (n:=n) (k:=k)) k).Nonempty from ⟨p,mem_level.mpr hp⟩)
  exact interior_incompatible hm hk hkn x hx
    (fun y hy => hmin (k+1) (by omega) y (hy.trans hx))
    (fun y hy => hmin (topRank m n k) (interior_top_higher hm hk hkn) y (hy.trans hx))

/-- At rank 2n−3 a next-shadow minimizer must have a saturated coordinate.
Its support is then ≤n−1 and the two-block all-ones vector has a smaller
top shadow. No optimization theorem is assumed. -/
theorem boundary_incompatible (hm : 2≤m) (hn : 3≤n)
    (x : Pt m n (n-1)) (hx : rk x=2*n-3) (h₁ : IsMin x (2*n-3+1))
    (h₂ : IsMin x (topRank m n (n-1))) : False := by
  classical
  let j₀ : Fin m := ⟨0,by omega⟩
  let j₁ : Fin m := ⟨1,by omega⟩
  have hj : j₀≠j₁ := by intro h; have H := congrArg Fin.val h; simp [j₀,j₁] at H
  let p : Pt m n (n-1) := oneBlock j₀ (n-1) (n-2) (by omega) (by omega) (by omega)
  let q : Pt m n (n-1) := twoBlock j₀ j₁ (n-1) (n-2) (by omega) (by omega) (by omega)
  have hp : rk p=2*n-3 := by dsimp [p]; rw [oneBlock_rank]; omega
  have hq : rk q=2*n-3 := by dsimp [q]; rw [twoBlock_rank _ _ hj]; omega
  have hsat : ∃ c, v x c=n-1 := by
    by_contra hnSat
    have Hno : ∀ c, v x c≠n-1 := fun c h => hnSat ⟨c,h⟩
    have Hsup := support_rank x
    have Hblk : (blocked x).card≤1 := noSat_atMostOne x Hno (by omega)
    let c₀ : Coord m n := (j₀,⟨0,by omega⟩)
    let c₁ : Coord m n := (j₀,⟨n-1,by omega⟩)
    have hne : c₀≠c₁ := by
      intro h; have H := congrArg (fun c : Coord m n => c.2.val) h
      dsimp [c₀,c₁] at H
      omega
    have hc₀ : c₀∈blocked p := (mem_blocked _ _).mpr (Or.inl (by
      dsimp [p,c₀]; rw [oneBlock_sat]; omega))
    have hc₁ : c₁∈blocked p := (mem_blocked _ _).mpr (Or.inr (by
      dsimp only [p,c₁]; exact oneBlock_sole _ _ _ _ _ _ rfl))
    have Hbp : 1<(blocked p).card := one_lt_card.mpr ⟨c₀,hc₀,c₁,hc₁,hne⟩
    have hmin := h₁ p (hp.trans hx.symm)
    have Hx := next_shadow_card x
    have Hp := next_shadow_card p
    rw [hx] at Hx
    rw [hp] at Hp
    rw [Hx,Hp] at hmin
    have hmn : 2≤m*n := by
      have H := Nat.mul_le_mul hm (show 1≤n by omega)
      simpa using H
    omega
  obtain ⟨c,hc⟩ := hsat
  have Hsup := sat_support_bound x c (by omega) hc
  have H1 : totalSupport x≤n-1 := by omega
  have Hgap := boundary_gap hm hn (support x) H1
  have Htop := top_shadow_card x (by omega)
  have hmin := h₂ q (hq.trans hx.symm)
  rw [Htop] at hmin
  have Hq : (upper rk leP (topRank m n (n-1)) q).card=2*n^(m-2) := by
    dsimp [q]
    rw [twoBlock_top _ _ hj]
    rw [show n-(n-1)=1 by omega,show n-(n-2)=2 by omega,one_mul]
  rw [Hq] at hmin
  exact (not_lt_of_ge hmin) Hgap

/-- Full second parameter range: k=n−1≥2 and every m≥2. -/
theorem boundary_not_macaulay (hm : 2≤m) (hn : 3≤n) :
    ¬ Macaulay (rk (m:=m) (n:=n) (k:=n-1)) leP := by
  intro hM
  let j : Fin m := ⟨0,by omega⟩
  let p : Pt m n (n-1) := oneBlock j (n-1) (n-2) (by omega) (by omega) (by omega)
  have hp : rk p=2*n-3 := by dsimp [p]; rw [oneBlock_rank]; omega
  obtain ⟨x,hx,hmin⟩ := singleton_minimizer point_ranked hM
    (show (level (rk (m:=m) (n:=n) (k:=n-1)) (2*n-3)).Nonempty from ⟨p,mem_level.mpr hp⟩)
  exact boundary_incompatible hm hn x hx
    (fun y hy => hmin (2*n-3+1) (by omega) y (hy.trans hx))
    (fun y hy => hmin (topRank m n (n-1)) (boundary_top_higher hm hn) y (hy.trans hx))

/-- Leck's universal affirmative conjecture already fails for one factor,
four coordinates over the three-element chain. -/
theorem explicit_counterexample : ¬ Macaulay (rk (m:=1) (n:=4) (k:=2)) leP :=
  interior_not_macaulay (by decide) (by decide) (by decide)

theorem not_all_powers :
    ¬ ∀ (m n k : ℕ), 1≤m → 1≤n → 1≤k →
      Macaulay (rk (m:=m) (n:=n) (k:=k)) leP := by
  intro h
  exact explicit_counterexample (h 1 4 2 (by decide) (by decide) (by decide))

/-- The nonexistence of a genuine auxiliary total Macaulay order, with
no restriction to a particular class of orders. -/
theorem interior_not_ordered (hm : 1≤m) (hk : 2≤k) (hkn : k≤n-2) :
    ¬ OrderedMacaulay (rk (m:=m) (n:=n) (k:=k)) leP :=
  fun h => interior_not_macaulay hm hk hkn ((ordered_macaulay_iff _ _).mp h)
theorem boundary_not_ordered (hm : 2≤m) (hn : 3≤n) :
    ¬ OrderedMacaulay (rk (m:=m) (n:=n) (k:=n-1)) leP :=
  fun h => boundary_not_macaulay hm hn ((ordered_macaulay_iff _ _).mp h)
theorem explicit_order_counterexample :
    ¬ OrderedMacaulay (rk (m:=1) (n:=4) (k:=2)) leP :=
  fun h => explicit_counterexample ((ordered_macaulay_iff _ _).mp h)
theorem not_all_ordered_powers :
    ¬ ∀ (m n k : ℕ), 1≤m → 1≤n → 1≤k →
      OrderedMacaulay (rk (m:=m) (n:=n) (k:=k)) leP := by
  intro h
  exact explicit_order_counterexample (h 1 4 2 (by decide) (by decide) (by decide))

#print axioms ordered_macaulay_iff
#print axioms pointProduct_order
#print axioms cover_iff
#print axioms interior_not_ordered
#print axioms boundary_not_ordered
#print axioms explicit_order_counterexample
#print axioms not_all_ordered_powers

#print axioms interior_incompatible
#print axioms interior_not_macaulay
#print axioms boundary_incompatible
#print axioms boundary_not_macaulay
#print axioms explicit_counterexample
#print axioms not_all_powers
#print axioms singleton_minimizer
#print axioms next_shadow_card
#print axioms top_shadow_card
end
end Leck
