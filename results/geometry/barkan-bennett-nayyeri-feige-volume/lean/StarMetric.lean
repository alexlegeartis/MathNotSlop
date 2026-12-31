import Chains
namespace BBN
abbrev Star (d : Nat) := Option (Fin (d+1))

def starDist {d : Nat} : Star d→Star d→ℝ
  | none,none=>0
  | none,some _=>1
  | some _,none=>1
  | some i,some j=>if i=j then 0 else 2

noncomputable instance starMetric (d : Nat) : MetricSpace (Star d) where
  dist := starDist
  dist_self := by intro x; cases x <;> simp [starDist]
  dist_comm := by
    intro x y
    cases x <;> cases y <;> simp [starDist,eq_comm]
  dist_triangle := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [starDist] <;> split_ifs <;> (try simp_all) <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    cases x <;> cases y <;> simp_all [starDist]

theorem star_dist_none_some (d : Nat) (i : Fin (d+1)) :
    dist (none : Star d) (some i)=1 := rfl
theorem star_dist_some_none (d : Nat) (i : Fin (d+1)) :
    dist (some i : Star d) none=1 := rfl
theorem star_dist_some_some (d : Nat) (i j : Fin (d+1)) :
    dist (some i : Star d) (some j)=if i=j then 0 else 2 := rfl

def leaf (d : Nat) : Fin (d+1)→Star d := some

def replacement (d : Nat) (i : Fin (d+1)) : Fin (d+1)→Star d :=
    fun j=>if j=i then none else some j

def centerFirst (d : Nat) (i : Fin (d+1)) : Fin (d+1)→Star d :=
    Fin.cases none (fun j=>some (i.succAbove j))

def moveCenter (d : Nat) (i : Fin (d+1)) : Fin (d+1)→Fin (d+1) :=
    Fin.cases i i.succAbove

theorem moveCenter_inj (d : Nat) (i : Fin (d+1)) : Function.Injective (moveCenter d i) := by
  intro x y
  refine Fin.cases ?_ (fun u=>?_) x
  · refine Fin.cases ?_ (fun v=>?_) y
    · simp
    · intro h
      have hh : i=i.succAbove v := h
      exact False.elim (Fin.succAbove_ne i v hh.symm)
  · refine Fin.cases ?_ (fun v=>?_) y
    · intro h
      have hh : i.succAbove u=i := h
      exact False.elim (Fin.succAbove_ne i u hh)
    · intro h
      have hh : i.succAbove u=i.succAbove v := h
      exact congrArg Fin.succ (Fin.succAbove_right_injective hh)

noncomputable def centerPerm (d : Nat) (i : Fin (d+1)) : Equiv.Perm (Fin (d+1)) :=
    Equiv.ofBijective (moveCenter d i) ((Finite.injective_iff_bijective).mp (moveCenter_inj d i))

theorem replacement_center_first (d : Nat) (i : Fin (d+1)) :
    replacement d i ∘ centerPerm d i=centerFirst d i := by
  funext j
  refine Fin.cases ?_ (fun j=>?_) j
  · simp [replacement,centerPerm,moveCenter,centerFirst]
  · simp [replacement,centerPerm,moveCenter,centerFirst,Fin.succAbove_ne]

theorem IV_perm {Y : Type*} [PseudoMetricSpace Y] (d : Nat) (hd : 0<d)
    (s : Fin (d+1)→Y) (σ : Equiv.Perm (Fin (d+1))) :
    IV d (s ∘ σ)=IV d s := by
  apply le_antisymm
  · apply IV_le
    intro p hp
    have H := volume_le_IV d hd s (p ∘ σ.symm) (by intro i j; simpa using hp (σ.symm i) (σ.symm j))
    rwa [volume_perm] at H
  · apply IV_le
    intro p hp
    have H := volume_le_IV d hd (s ∘ σ) (p ∘ σ) (fun i j=>hp _ _)
    rwa [volume_perm] at H

#print axioms starMetric
#print axioms IV_perm
end BBN
