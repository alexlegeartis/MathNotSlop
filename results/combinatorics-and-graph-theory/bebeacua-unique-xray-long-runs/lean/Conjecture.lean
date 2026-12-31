import Forcing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

open Finset
namespace Bebeacua

/-- Literal nonzero permutation-matrix entries on one antidiagonal.
Their cardinal is the sum of the 0/1 entries in that antidiagonal. -/
def antidiagonalCells {n : ℕ} (p : Perm n) (s : ℕ) :
    Finset (Row n × Row n) :=
  Finset.univ.filter (fun z => p z.1=z.2 ∧ z.1.val+z.2.val=s)

theorem antidiagonal_card_hist {n : ℕ} (p : Perm n) (s : ℕ) :
    (antidiagonalCells p s).card=hist p s := by
  have he : (sumRows p s).image (fun r => (r,p r))=antidiagonalCells p s := by
    ext z
    simp only [Finset.mem_image,mem_sumRows,antidiagonalCells,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨rfl,hr⟩
    · rintro ⟨hr,hs⟩
      exact ⟨z.1,by simpa only [antiSum,hr] using hs,Prod.ext rfl hr⟩
  rw [← he,Finset.card_image_of_injective]
  · rfl
  · exact fun r t h => congrArg Prod.fst h

/-- The exact paper's degeneracy delta(x(p)): the number of ALL
permutations with the same antidiagonal x-ray. -/
noncomputable def degeneracy {n : ℕ} (p : Perm n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : Perm n => xray q=xray p)).card

theorem degeneracy_one_iff {n : ℕ} (p : Perm n) :
    degeneracy p=1 ↔ UniqueXray p := by
  classical
  unfold degeneracy UniqueXray
  let S := Finset.univ.filter (fun q : Perm n => xray q=xray p)
  change S.card=1 ↔ _
  have hp : p∈S := by simp [S]
  constructor
  · intro hs q hq
    have he : {p} = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        exact hp
      · simpa using hs.le
    have hm : q∈S := by simp [S,hq]
    rwa [← he,Finset.mem_singleton] at hm
  · intro hu
    have he : S={p} := by
      ext q
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨hu q,fun h => h ▸ rfl⟩
    simp [he]

/-- Every k has a consecutive run exactly of the claimed k+1
positive positions, starting at zero-based index 5k, or source's
one-based coordinate 5k+1. -/
theorem family_positive_run (k : ℕ) :
    PositiveRun (family k) (5*k) (k+1) := by
  have hbound : 5*k+(k+1)≤2*order k-1 := by unfold order; omega
  refine ⟨hbound,?_⟩
  intro j hj
  change 0<hist (family k) (5*k+j+2)
  rw [family_hist]
  by_cases h : j<k
  · have he : 5*k+j+2=highSum k j := by unfold highSum; omega
    rw [he,targetHist_high k j h]
    omega
  · have he : 5*k+j+2=finalSum k := by unfold finalSum; omega
    rw [he,targetHist_final]
    omega

theorem family_degeneracy_one (k : ℕ) : degeneracy (family k)=1 :=
  (degeneracy_one_iff _).mpr (family_uniqueXray k)

/-- Full all-k theorem with exact h_s, degeneracy one, and run length.
This is slightly stronger (includes k=0) than the note's k≥1. -/
theorem all_k_family (k : ℕ) :
    (∃! p : Perm (order k), HasTarget k p) ∧
    HasTarget k (family k) ∧
    degeneracy (family k)=1 ∧ PositiveRun (family k) (5*k) (k+1) :=
  ⟨all_k_unique_target k,family_hist k,family_degeneracy_one k,family_positive_run k⟩

/-- One-line notation of a permutation, source's one-based row order. -/
def permutationWord {n : ℕ} (p : Perm n) : List ℕ :=
  List.ofFn fun i : Fin n => (p (mkRow n (i.val+1) (by omega) (by have hi := i.isLt; omega))).val

def xrayWord {n : ℕ} (p : Perm n) : List ℕ := List.ofFn (xray p)

/-- The finite k=2 example is exactly 649281753. -/
theorem example_permutation : permutationWord (family 2)=[6,4,9,2,8,1,7,5,3] := by
  change List.ofFn (fun i : Fin (order 2) => familyVal 2 (i.val+1))=_
  decide

/-- And its actual shifted x-ray is exactly 00002200002210000. -/
theorem example_xray : xrayWord (family 2)=[0,0,0,0,2,2,0,0,0,0,2,2,1,0,0,0,0] := by
  have h : xray (family 2)=(fun i : Fin (2*order 2-1) => targetHist 2 (i.val+2)) := by
    funext i
    exact family_hist 2 _
  unfold xrayWord
  rw [h]
  decide

theorem example_unique : degeneracy (family 2)=1 ∧ PositiveRun (family 2) 10 3 :=
  ⟨family_degeneracy_one 2, family_positive_run 2⟩

/-- Exact yes/no conjecture at end of Bebeacua–Mansour–Postnikov–
Severini (2005), §3, p.5: if degeneracy=1, there are no three
adjacent nonzero coordinates. A run longer than 2 contains such a
triple, so refuting this statement refutes the original. -/
theorem original_conjecture_false :
    ¬ (∀ (n : ℕ) (p : Perm n), degeneracy p=1 →
        ∀ start : ℕ, ¬ PositiveRun p start 3) := by
  intro h
  exact h (order 2) (family 2) example_unique.1 10 example_unique.2

#print axioms antidiagonal_card_hist
#print axioms degeneracy_one_iff
#print axioms all_k_family
#print axioms example_permutation
#print axioms example_xray
#print axioms original_conjecture_false
end Bebeacua
