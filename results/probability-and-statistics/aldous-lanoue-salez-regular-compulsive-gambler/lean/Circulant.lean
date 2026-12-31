import Source
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even

open Relation
namespace ALS
namespace Circulant
variable {n r : ℕ}

-- Nonzero offsets ±1,...,±floor(r/2), and the antipode for odd degree.
def offNat (n r : ℕ) (j : Fin r) : ℕ :=
  if j.val<r/2 then j.val+1 else if j.val<2*(r/2) then n-(j.val-r/2+1) else n/2

theorem off_range (hn : r<n) (hr:2≤r) (j:Fin r) :
    0<offNat n r j ∧ offNat n r j<n := by
  have := j.isLt
  unfold offNat
  split_ifs <;> omega

theorem off_inj (hn:r<n) (hr:2≤r) : Function.Injective (offNat n r) := by
  intro i j h
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  unfold offNat at h
  split_ifs at h <;> omega

theorem off_neg (hn:r<n) (hr:2≤r) (he:Even (n*r)) (j:Fin r) :
    ∃ k:Fin r, offNat n r j+offNat n r k=n := by
  have hj:=j.isLt
  by_cases h : j.val<r/2
  · let k : Fin r := ⟨j.val+r/2,by omega⟩
    refine ⟨k,?_⟩
    have hk : ¬k.val<r/2 := by dsimp [k]; omega
    have hk' : k.val<2*(r/2) := by dsimp [k]; omega
    rw [offNat,if_pos h,offNat,if_neg hk,if_pos hk']
    dsimp [k]
    omega
  · by_cases h' : j.val<2*(r/2)
    · let k : Fin r := ⟨j.val-r/2,by omega⟩
      refine ⟨k,?_⟩
      have hk : k.val<r/2 := by dsimp [k]; omega
      rw [offNat,if_neg h,if_pos h',offNat,if_pos hk]
      dsimp [k]
      omega
    · have hne : ¬Even r := by
        rintro ⟨a,ha⟩
        omega
      have hEven : Even n := (Nat.even_mul.mp he).resolve_right hne
      obtain ⟨a,ha⟩ := hEven
      refine ⟨j,?_⟩
      simp only [offNat,h,h',if_false]
      omega

def off (hn:r<n) (hr:2≤r) (j:Fin r) : Fin n :=
  ⟨offNat n r j,(off_range hn hr j).2⟩

theorem off_nonzero [NeZero n] (hn:r<n) (hr:2≤r) (j:Fin r) : off hn hr j≠0 := by
  intro he
  have hv := congrArg Fin.val he
  have hp := (off_range hn hr j).1
  simp [off] at hv
  omega

theorem off_one [NeZero n] (hn:r<n) (hr:2≤r) :
    off hn hr ⟨0,by omega⟩=1 := by
  apply Fin.ext
  have h : 0<r/2 := by omega
  have hn' : 1<n := by omega
  simp [off,offNat,h,Fin.val_one, Nat.mod_eq_of_lt hn']

def adj [NeZero n] (hn:r<n) (hr:2≤r) (x y:Fin n) : Prop :=
  ∃ j:Fin r,x+off hn hr j=y

theorem adj_sym [NeZero n] (hn:r<n) (hr:2≤r) (he:Even (n*r)) {x y:Fin n}
    (h:adj hn hr x y) : adj hn hr y x := by
  rcases h with ⟨j,rfl⟩
  obtain ⟨k,hk⟩ := off_neg hn hr he j
  have hsum : off hn hr j+off hn hr k=0 := by
    apply Fin.ext
    simp [Fin.val_add,off,hk]
  exact ⟨k,by rw [add_assoc,hsum,add_zero]⟩

theorem adj_irrefl [NeZero n] (hn:r<n) (hr:2≤r) (x:Fin n) : ¬adj hn hr x x := by
  rintro ⟨j,hj⟩
  have h : x+off hn hr j=x+0 := by simpa using hj
  exact off_nonzero hn hr j (add_left_cancel h)

noncomputable def deg [NeZero n] (hn:r<n) (hr:2≤r) (x:Fin n) :
    Fin r ≃ {y:Fin n // adj hn hr x y} :=
  Equiv.ofBijective (fun j=>⟨x+off hn hr j,⟨j,rfl⟩⟩) (by
    constructor
    · intro i j hij
      have hh := add_left_cancel (congrArg Subtype.val hij)
      exact off_inj hn hr (congrArg Fin.val hh)
    · rintro ⟨y,j,hj⟩
      exact ⟨j,Subtype.ext hj⟩)

theorem adj_connected [NeZero n] (hn:r<n) (hr:2≤r) (he:Even (n*r)) (x y:Fin n) :
    ReflTransGen (adj hn hr) x y := by
  have back {a b:Fin n} (h:ReflTransGen (adj hn hr) a b) :
      ReflTransGen (adj hn hr) b a := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact (ReflTransGen.single (adj_sym hn hr he e)).trans ih
  have from0 (k:ℕ) (hk:k<n) : ReflTransGen (adj hn hr) 0 (⟨k,hk⟩:Fin n) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      have hk' : k<n := by omega
      apply (ih hk').tail
      refine ⟨⟨0,by omega⟩,?_⟩
      rw [off_one]
      apply Fin.ext
      have hn' : 1<n := by omega
      simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hn',Nat.mod_eq_of_lt hk]
  exact (back (from0 x.val x.isLt)).trans (from0 y.val y.isLt)

noncomputable def graph (hn:r<n) (hr:2≤r) (he:Even (n*r)) : RegularGraph r := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨Fin n,inferInstance,⟨0⟩,adj hn hr,adj_sym hn hr he,adj_irrefl hn hr,
    fun x=>⟨deg hn hr x⟩,adj_connected hn hr he⟩

theorem graph_order (hn:r<n) (hr:2≤r) (he:Even (n*r)) :
    order (graph hn hr he)=n := by
  change Fintype.card (Fin n)=n
  simp

end Circulant
end ALS
