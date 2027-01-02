import Stacks
import Last
namespace ER
open scoped Classical
lemma scount_mono (s : Stack) (y : ℤ) (b : Bool) : Monotone (scount s y b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [scount_step]
  omega

lemma scount_total (s : Stack) (y : ℤ) (b : Bool) (n : ℕ) :
    scount s y b n + scount s y (!b) n = n := by
  induction n with
  | zero => simp [scount]
  | succ n ih =>
    rw [scount_step,scount_step]
    cases b <;> cases H : s y n <;> simp [H] at * <;> omega

/-- Failures preceding the kth success; zero default if no such prefix exists. -/
noncomputable def nb (s : Stack) (y : ℤ) (b : Bool) (k : ℕ) : ℕ :=
  if h : ∃ n, scount s y b n = k then Nat.find h - k else 0

lemma nb_zero (s : Stack) (y : ℤ) (b : Bool) : nb s y b 0 = 0 := by
  have E : ∃ n, scount s y b n = 0 := ⟨0,by simp [scount]⟩
  have H := Nat.find_min' E (show scount s y b 0 = 0 by simp [scount])
  simp [nb,E,show Nat.find E = 0 by omega]

lemma nb_at_last (s : Stack) (y : ℤ) (b : Bool) (n : ℕ)
    (h : s y n = b) :
    nb s y b (scount s y b (n+1)) = scount s y (!b) (n+1) := by
  have E : ∃ m, scount s y b m = scount s y b (n+1) := ⟨n+1,rfl⟩
  have H₁ := Nat.find_min' E (show scount s y b (n+1) = scount s y b (n+1) from rfl)
  have H₂ := Nat.find_spec E
  have H₃ : n+1 ≤ Nat.find E := by
    by_contra! hlt
    have H : scount s y b (Nat.find E) ≤ scount s y b n := scount_mono s y b (show Nat.find E ≤ n by omega)
    rw [H₂,scount_step,if_pos h] at H
    omega
  have he : Nat.find E = n+1 := le_antisymm H₁ H₃
  rw [nb,dif_pos E,he]
  have H := scount_total s y b (n+1)
  omega

lemma nb_of_exit {f : Path} {s : Stack} (hf : follows f s)
    (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1) (t : ℕ) (y : ℤ)
    (hy : y ≠ f t) :
    (y < f t → down f t (y-1) = nb s y true (up f t (y+1))) ∧
    (f t < y → up f t (y+1) = nb s y false (down f t (y-1))) := by
  obtain ⟨hu,hd⟩ := departures hf hs y t
  rw [hu,hd]
  by_cases hp : 0 < occ f t y
  · obtain ⟨i,hit,hiy,hl,hr,hleft⟩ := exit_witness hp hy.symm hs
    have E := occ_last hit hiy (fun j hj hlt => hl j hj hlt.le)
    have hF := hf i
    rw [hiy] at hF
    constructor
    · intro hyf
      have hb : s y (occ f i y) = true := by simp [hF,hr hyf]
      rw [← E]
      exact (nb_at_last s y true _ hb).symm
    · intro hfy
      have hb : s y (occ f i y) = false := by
        rw [hF,hleft hfy]
        simp only [decide_eq_false_iff_not]
        omega
      rw [← E]
      exact (nb_at_last s y false _ hb).symm
  · have H : occ f t y = 0 := by omega
    rw [H]
    simp [scount,nb_zero]

end ER
