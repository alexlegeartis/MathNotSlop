import Lower
import Period
open Finset
namespace LucasDensity

def badP (U : ℕ → ℤ) (p l X : ℕ) : Finset ℕ :=
  (range X).filter (fun n => padicValRat p (catalan U l n) < 0)

theorem local_count {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (D : RankData U p) (l k X : ℕ)
    (hl : 0 < l) (hk : A D + D.delta ≤ k) (hm : p^(8*(2*l*k)) ≤ X) :
    2^k*(badP U p l X).card ≤ (2+D.rho)*X := by
  let j := 2*l*k
  let R := D.rho*p^k
  let E := (range X).filter (fun n => R ∣ n+1)
  let F := poorN p D.rho (8*j) j X
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hr : 0 < D.rho := by have := D.two; omega
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : badP U p l X ⊆ E ∪ F := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    by_contra hb
    have hne : ¬ R ∣ n+1 := by
      intro hd
      exact hb (mem_union_left _ (mem_filter.mpr ⟨hn1,hd⟩))
    have hnf : ¬ H p (8*j) (n/D.rho) ≤ j := by
      intro hd
      exact hb (mem_union_right _ (mem_filter.mpr ⟨hn1,hd⟩))
    have hd := val_small_term p D n k hne
    have hg := val_digit h p D l n (8*j) hl
    have ht : l * padicValInt p (U (n+1)) ≤ j := by
      have hh : padicValInt p (U (n+1)) ≤ 2*k := by omega
      exact (Nat.mul_le_mul_left l hh).trans (by dsimp [j]; ring_nf; rfl)
    rw [val_cat h] at hn2
    have ht' : (l : ℤ)*padicValInt p (U (n+1)) ≤ j := by exact_mod_cast ht
    omega
  have hE : 2^k*E.card ≤ X := by
    calc
      _ ≤ p^k*E.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp k)
      _ ≤ R*E.card := Nat.mul_le_mul_right _ (by
        dsimp [R]; have hh := Nat.mul_le_mul_right (p^k) (show 1 ≤ D.rho by omega); simpa using hh)
      _ ≤ R*(X/R) := Nat.mul_le_mul_left _ (shifted_multiple_bound X R hR)
      _ ≤ X := Nat.mul_div_le X R
  have hj : k ≤ j := by dsimp [j]; nlinarith
  have hF : 2^k*F.card ≤ X+D.rho*p^(8*j) := by
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)).trans
      (poorN_bound p D.rho j X hp hr)
  calc
    _ ≤ 2^k*(E∪F).card := Nat.mul_le_mul_left _ (card_le_card hsubset)
    _ ≤ 2^k*(E.card+F.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
    _ = 2^k*E.card + 2^k*F.card := by ring
    _ ≤ X+(X+D.rho*p^(8*j)) := Nat.add_le_add hE hF
    _ ≤ X+(X+D.rho*X) := by exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _) _
    _ = _ := by ring

end LucasDensity
