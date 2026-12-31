import Standard

namespace FHT
open Finset
noncomputable section

/-- For each old tiling choose a label and either of two colors for a final
domino, or choose an existing monomer to mark. -/
abbrev FirstChoices (n : ℕ) :=
  Σ t : Tiling n, ((Fin (dom t.1.1 + 1) × Fin 2) ⊕ Pos t.1.1 false)

abbrev FirstOutputs (n : ℕ) := (FinalDomino (n+2) × Fin 2) ⊕ Marked n

def firstMarkedBijection (n : ℕ) : FirstChoices n ≃ FirstOutputs n :=
  (Equiv.sigmaSumDistrib _ _).trans
    (Equiv.sumCongr
      ((Equiv.sigmaProdDistrib (fun t : Tiling n => Fin (dom t.1.1 + 1)) (Fin 2)).symm.trans
        (Equiv.prodCongr (appendDomEquiv n) (Equiv.refl _)))
      (Equiv.refl _))

theorem firstFiberCard {n : ℕ} (t : Tiling n) :
    Fintype.card ((Fin (dom t.1.1 + 1) × Fin 2) ⊕ Pos t.1.1 false) = n+2 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pos_card]
  have hw : weight t.1.1 = n := t.1.2
  rw [weight_eq] at hw
  unfold mon at hw
  omega

/-- Reindex the choices by an n+2 element set in each fiber. -/
def firstChoicesEquiv (n : ℕ) : FirstChoices n ≃ Tiling n × Fin (n+2) :=
  Equiv.sigmaEquivProdOfEquiv (fun t => Fintype.equivFinOfCardEq (firstFiberCard t))

theorem first_count_by_bijection (n : ℕ) :
    2*b (n+2)+R n = (n+2)*a n := by
  have h := Fintype.card_congr ((firstMarkedBijection n).symm.trans (firstChoicesEquiv n))
  simpa [b,R,a,Nat.mul_comm] using h

/-- Insert a distinguished monomer in one of the gaps, or append a labeled
domino. The two alternatives give exactly n+2 choices per old tiling. -/
abbrev SecondChoices (n : ℕ) :=
  Σ t : Tiling n, Fin (t.1.1.length + 1) ⊕ Fin (dom t.1.1 + 1)

abbrev SecondOutputs (n : ℕ) := Marked (n+1) ⊕ FinalDomino (n+2)

def secondMarkedBijection (n : ℕ) : SecondChoices n ≃ SecondOutputs n :=
  (Equiv.sigmaSumDistrib _ _).trans (Equiv.sumCongr (markEquiv n) (appendDomEquiv n))

theorem secondFiberCard {n : ℕ} (t : Tiling n) :
    Fintype.card (Fin (t.1.1.length + 1) ⊕ Fin (dom t.1.1 + 1)) = n+2 := by
  simp only [Fintype.card_sum,Fintype.card_fin]
  have hw : weight t.1.1 = n := t.1.2
  unfold weight at hw
  omega

def secondChoicesEquiv (n : ℕ) : SecondChoices n ≃ Tiling n × Fin (n+2) :=
  Equiv.sigmaEquivProdOfEquiv (fun t => Fintype.equivFinOfCardEq (secondFiberCard t))

theorem second_count_by_bijection (n : ℕ) :
    R (n+1)+b (n+2) = (n+2)*a n := by
  have h := Fintype.card_congr ((secondMarkedBijection n).symm.trans (secondChoicesEquiv n))
  simpa [b,R,a,Nat.mul_comm] using h

/-- Derive the recurrence directly from the two explicit marked-object
bijections. -/
theorem marked_recurrence_balanced (m : ℕ) :
    2 * a (m+3) + (m+2) * a m = 3 * a (m+2) + (m+2) * a (m+1) := by
  have h1 := first_count_by_bijection (m+1)
  have h2 := second_count_by_bijection m
  have h3 := final_count (m+2)
  have h4 := final_count (m+1)
  change 2 * b (m+3) + R (m+1) = (m+3) * a (m+1) at h1
  change a (m+3) = a (m+2) + b (m+3) at h3
  change a (m+2) = a (m+1) + b (m+2) at h4
  rw [show m+3 = (m+2)+1 by omega, Nat.add_mul, one_mul] at h1
  change 2 * b (m+3) + R (m+1) = (m+2)*a (m+1) + a (m+1) at h1
  omega

theorem marked_recurrence (n : ℕ) (hn : 3≤n) :
    2*a n=3*a (n-1)+(n-1)*a (n-2)-(n-1)*a (n-3) := by
  have h := marked_recurrence_balanced (n-3)
  rw [show n-3+3=n by omega, show n-3+2=n-1 by omega, show n-3+1=n-2 by omega] at h
  omega

end
end FHT
