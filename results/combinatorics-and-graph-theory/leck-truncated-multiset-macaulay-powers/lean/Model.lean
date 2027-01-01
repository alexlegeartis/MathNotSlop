import Macaulay
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
open scoped BigOperators
namespace Leck
noncomputable section
abbrev Coord (m n : ℕ) := Fin m × Fin n
/-- Precisely ([0,k]^n \ F(1_n))^m: each block has at least one zero. -/
abbrev Pt (m n k : ℕ) := {f : Coord m n → Fin (k+1) // ∀ j : Fin m, ∃ i : Fin n, (f (j,i)).val=0}
variable {m n k : ℕ}
local instance : (p : Prop) → Decidable p := Classical.propDecidable
instance ptFintype : Fintype (Pt m n k) := Fintype.ofFinite _
instance ptDecEq : DecidableEq (Pt m n k) := Classical.decEq _

def v (x : Pt m n k) (c : Coord m n) : ℕ := (x.1 c).val
lemma v_le (x : Pt m n k) (c : Coord m n) : v x c ≤ k := Nat.le_of_lt_succ (x.1 c).isLt
lemma has_zero (x : Pt m n k) (j : Fin m) : ∃ i : Fin n, v x (j,i)=0 := x.2 j

def mkPt (f : Coord m n → ℕ) (hb : ∀ c, f c≤k) (hz : ∀ j : Fin m, ∃ i : Fin n, f (j,i)=0) :
    Pt m n k := ⟨fun c => ⟨f c,Nat.lt_succ_of_le (hb c)⟩,hz⟩
@[simp] lemma v_mkPt (f : Coord m n → ℕ) (hb : ∀ c, f c≤k)
    (hz : ∀ j : Fin m, ∃ i : Fin n, f (j,i)=0) (c : Coord m n) : v (mkPt f hb hz) c=f c := rfl
@[ext] lemma pt_ext {x y : Pt m n k} (h : ∀ c, v x c=v y c) : x=y := by
  apply Subtype.ext
  funext c
  apply Fin.ext
  exact h c
def leP (x y : Pt m n k) : Prop := ∀ c, v x c≤v y c
def rk (x : Pt m n k) : ℕ := ∑ c, v x c
lemma rk_mono {x y : Pt m n k} (hxy : leP x y) : rk x≤rk y :=
  sum_le_sum (fun c _ => hxy c)
lemma rk_diff {x y : Pt m n k} (hxy : leP x y) :
    rk y = rk x + ∑ c, (v y c-v x c) := by
  unfold rk
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  have h := hxy c
  omega

lemma sum_at_most {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (i : ι) :
    f i≤∑ j, f j := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma rk_equal {x y : Pt m n k} (hxy : leP x y) (h : rk x=rk y) : x=y := by
  apply pt_ext
  intro c
  have H := rk_diff hxy
  have hc := sum_at_most (fun d => v y d-v x d) c
  have hh := hxy c
  omega

lemma exists_strict {x y : Pt m n k} (hxy : leP x y) (h : rk x<rk y) :
    ∃ c, v x c<v y c := by
  by_contra hn
  have he : x=y := pt_ext (fun c => by
    have hc := hxy c
    have hp : ¬ v x c<v y c := fun hc => hn ⟨c,hc⟩
    omega)
  subst y
  exact Nat.lt_irrefl _ h

/-- Going down in the coordinatewise order keeps at least one zero in each block. -/
def downPt (y : Pt m n k) (f : Coord m n → ℕ) (hf : ∀ c, f c≤v y c) : Pt m n k :=
  mkPt f (fun c => (hf c).trans (v_le y c)) (by
    intro j
    obtain ⟨i,hi⟩ := has_zero y j
    exact ⟨i,by have H := hf (j,i); omega⟩)
@[simp] lemma v_downPt (y : Pt m n k) (f : Coord m n → ℕ) (hf : ∀ c, f c≤v y c) (c : Coord m n) :
    v (downPt y f hf) c=f c := rfl

lemma rank_replace {x y : Pt m n k} (c : Coord m n) (h : ∀ d≠c, v x d=v y d) :
    rk x+v y c = rk y+v x c := by
  classical
  have hx := sum_erase_add (s:=univ) (f:=v x) (mem_univ c)
  have hy := sum_erase_add (s:=univ) (f:=v y) (mem_univ c)
  have he : ∑ d ∈ (univ : Finset (Coord m n)).erase c, v x d =
      ∑ d ∈ (univ : Finset (Coord m n)).erase c, v y d := by
    apply sum_congr rfl
    intro d hd
    exact h d (mem_erase.mp hd).1
  unfold rk
  omega

/-- The actual ranked product has a predecessor in each interval. -/
theorem point_ranked : Ranked (rk (m:=m) (n:=n) (k:=k)) leP := by
  refine ⟨fun x c => le_rfl,fun h h' c => (h c).trans (h' c),rk_equal,?_⟩
  intro x y s hxy hx hy
  obtain ⟨c,hc⟩ := exists_strict hxy (by omega)
  let f := Function.update (v y) c (v y c-1)
  have hf (d : Coord m n) : f d≤v y d := by
    by_cases h : d=c
    · subst d; simp [f]
    · simp [f,Function.update_of_ne h]
  let z := downPt y f hf
  have hz : ∀ d, v z d=f d := fun _ => rfl
  refine ⟨z,?_,?_,fun d => hf d⟩
  · have H := rank_replace c (x:=z) (y:=y) (by intro d hd; simp [hz,f,Function.update_of_ne hd])
    have hzc : v z c=v y c-1 := by simp [hz,f]
    omega
  · intro d
    rw [hz]
    by_cases h : d=c
    · subst d
      have hh : f c=v y c-1 := by simp [f]
      omega
    · simpa [f,Function.update_of_ne h] using hxy d

/-- The actual poset order is a partial order, with this ordinary sum of
coordinates as rank. -/
lemma leP_antisymm {x y : Pt m n k} (hxy : leP x y) (hyx : leP y x) : x=y :=
  pt_ext (fun c => le_antisymm (hxy c) (hyx c))

#print axioms point_ranked
#print axioms leP_antisymm
end
end Leck
