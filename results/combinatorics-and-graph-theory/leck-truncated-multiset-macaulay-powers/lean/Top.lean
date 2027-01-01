import Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset
open scoped BigOperators
namespace Leck
noncomputable section
variable {m n k : ℕ}
local instance : (p : Prop) → Decidable p := Classical.propDecidable

def zeros (x : Pt m n k) (j : Fin m) : Finset (Fin n) :=
  univ.filter (fun i => v x (j,i)=0)
@[simp] lemma mem_zeros (x : Pt m n k) (j : Fin m) (i : Fin n) :
    i∈zeros x j ↔ v x (j,i)=0 := by simp [zeros]
lemma zeros_nonempty (x : Pt m n k) (j : Fin m) : (zeros x j).Nonempty := by
  obtain ⟨i,hi⟩ := has_zero x j
  exact ⟨i,(mem_zeros _ _ _).mpr hi⟩

def suppIndicator (x : Pt m n k) (c : Coord m n) : ℕ := if v x c=0 then 0 else 1
def support (x : Pt m n k) (j : Fin m) : ℕ := ∑ i : Fin n, suppIndicator x (j,i)
def totalSupport (x : Pt m n k) : ℕ := ∑ j, support x j

lemma zeros_card (x : Pt m n k) (j : Fin m) : (zeros x j).card=n-support x j := by
  have H : (zeros x j).card+support x j=n := by
    unfold zeros support
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    calc
      _ = ∑ i : Fin n, (1:ℕ) := by
        apply sum_congr rfl
        intro i hi
        by_cases h : v x (j,i)=0 <;> simp [h,suppIndicator]
      _ = n := by simp
  omega
lemma support_le (x : Pt m n k) (j : Fin m) : support x j≤n-1 := by
  have hz := card_pos.mpr (zeros_nonempty x j)
  rw [zeros_card] at hz
  omega
lemma indicator_le (x : Pt m n k) (c : Coord m n) : suppIndicator x c≤v x c := by
  by_cases h : v x c=0 <;> simp [suppIndicator,h] <;> omega
lemma totalSupport_sum (x : Pt m n k) : totalSupport x=∑ c, suppIndicator x c := by
  unfold totalSupport support
  rw [Fintype.sum_prod_type]
lemma support_rank (x : Pt m n k) : totalSupport x≤rk x := by
  rw [totalSupport_sum]
  exact sum_le_sum (fun c _ => indicator_le x c)
lemma rank_support_excess (x : Pt m n k) :
    rk x = totalSupport x + ∑ c, (v x c-suppIndicator x c) := by
  rw [totalSupport_sum,rk,← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  have H := indicator_le x c
  omega
lemma sat_support_bound (x : Pt m n k) (c : Coord m n) (hk : 0<k) (hc : v x c=k) :
    totalSupport x+(k-1)≤rk x := by
  have h := rank_support_excess x
  have H := sum_at_most (fun d => v x d-suppIndicator x d) c
  have he : suppIndicator x c=1 := by simp [suppIndicator,hc,show k≠0 by omega]
  rw [hc,he] at H
  omega

/-- All rank-top vectors are precisely the choice of one zero per block,
with every other coordinate at k. -/
def topPt (z : Fin m → Fin n) : Pt m n k :=
  mkPt (fun c => if c.2=z c.1 then 0 else k) (by intro c; split_ifs <;> omega)
    (fun j => ⟨z j,by simp⟩)
@[simp] lemma top_val (z : Fin m → Fin n) (c : Coord m n) :
    v (topPt (k:=k) z) c = if c.2=z c.1 then 0 else k := rfl
def topRank (m n k : ℕ) : ℕ := m*((n-1)*k)
lemma top_rk (z : Fin m → Fin n) : rk (topPt (k:=k) z)=topRank m n k := by
  classical
  have hs (j : Fin m) : ∑ i : Fin n, v (topPt (k:=k) z) (j,i)=(n-1)*k := by
    have H := sum_erase_add (s:=univ) (f:=fun i => v (topPt (k:=k) z) (j,i)) (mem_univ (z j))
    have hsum : ∑ i ∈ (univ : Finset (Fin n)).erase (z j), v (topPt (k:=k) z) (j,i) =
        ∑ i ∈ (univ : Finset (Fin n)).erase (z j), k := by
      apply sum_congr rfl
      intro i hi
      simp [top_val,(mem_erase.mp hi).1]
    rw [hsum] at H
    simpa [card_erase_of_mem (mem_univ (z j)),top_val,Nat.mul_comm] using H.symm
  unfold rk topRank
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin m, ((n-1)*k) := sum_congr rfl (fun j _ => hs j)
    _ = _ := by simp

lemma le_top_iff (x : Pt m n k) (z : Fin m → Fin n) :
    leP x (topPt z) ↔ ∀ j, v x (j,z j)=0 := by
  constructor
  · intro h j
    have H := h (j,z j)
    simpa using H
  · intro h c
    by_cases hc : c.2=z c.1
    · have he : c=(c.1,z c.1) := Prod.ext rfl hc
      rw [he,h c.1]
      exact Nat.zero_le _
    · simpa [top_val,hc] using v_le x c

lemma top_inj (hk : 0<k) : Function.Injective (topPt (m:=m) (n:=n) (k:=k)) := by
  intro z w h
  funext j
  have H := congrArg (fun x : Pt m n k => v x (j,z j)) h
  have hz : v (topPt (k:=k) z) (j,z j)=0 := by simp
  rw [hz,top_val] at H
  by_contra hn
  simp [hn] at H
  omega

lemma every_below_top (x : Pt m n k) : ∃ z, leP x (topPt z) := by
  classical
  choose z hz using has_zero x
  exact ⟨z,(le_top_iff x z).mpr hz⟩
lemma rank_le_top (x : Pt m n k) : rk x≤topRank m n k := by
  obtain ⟨z,hz⟩ := every_below_top x
  simpa only [top_rk] using rk_mono hz
lemma top_surj {x : Pt m n k} (hx : rk x=topRank m n k) : ∃ z, topPt z=x := by
  obtain ⟨z,hz⟩ := every_below_top x
  exact ⟨z,(rk_equal hz (hx.trans (top_rk z).symm)).symm⟩

abbrev ZeroChoice (x : Pt m n k) := (j : Fin m) → ↥(zeros x j)

/-- Actual top supersets correspond bijectively to independent choices of
a zero of x in each block. -/
def topEquiv (x : Pt m n k) (hk : 0<k) :
    ZeroChoice x ≃ ↥(upper rk leP (topRank m n k) x) :=
  Equiv.ofBijective
    (fun z => ⟨topPt (fun j => (z j).val),
      mem_upper.mpr ⟨top_rk _,(le_top_iff _ _).mpr (fun j => (mem_zeros _ _ _).mp (z j).property)⟩⟩)
    (by
      constructor
      · intro z w h
        have he : topPt (k:=k) (fun j => (z j).val)=topPt (k:=k) (fun j => (w j).val) :=
          congrArg Subtype.val h
        have h' := (top_inj hk) he
        funext j
        exact Subtype.ext (congrFun h' j)
      · intro y
        have hy := mem_upper.mp y.property
        obtain ⟨z,hz⟩ := top_surj hy.1
        have hz' : leP x (topPt z) := hz.symm ▸ hy.2
        let Z : ZeroChoice x := fun j => ⟨z j,(mem_zeros _ _ _).mpr ((le_top_iff _ _).mp hz' j)⟩
        exact ⟨Z,Subtype.ext hz⟩)

theorem top_shadow_card (x : Pt m n k) (hk : 0<k) :
    (upper rk leP (topRank m n k) x).card=∏ j, (n-support x j) := by
  have H := Fintype.card_congr (topEquiv x hk)
  rw [Fintype.card_pi,Fintype.card_coe] at H
  simp_rw [Fintype.card_coe,zeros_card] at H
  exact H.symm

#print axioms top_shadow_card
#print axioms sat_support_bound
#print axioms rank_le_top
end
end Leck
