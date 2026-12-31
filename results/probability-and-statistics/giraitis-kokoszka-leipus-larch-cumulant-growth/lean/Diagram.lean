import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Paths
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
namespace Larch
noncomputable section
open scoped BigOperators
open Finset
abbrev Groups := Fin 4
abbrev Factor (L : Groups→List ℤ) := Σ g : Groups, Fin (L g).length
def factorTime {L : Groups→List ℤ} (x : Factor L) : ℤ := (L x.1).get x.2
/-- Connectedness of the grouping graph in cut form: every nontrivial group cut has a crossing. -/
def Connected {L : Groups→List ℤ} (p : Factor L→Factor L) : Prop :=
  ∀ S : Finset Groups, S.Nonempty→ S≠univ→∃ x : Factor L,x.1∈S ∧ (p x).1∉S
def ValidPairing (L : Groups→List ℤ) (p : Factor L→Factor L) : Prop :=
  (∀ x,p (p x)=x) ∧ (∀ x,p x≠x) ∧ (∀ x,factorTime (p x)=factorTime x) ∧ Connected p
def diagramCount (L : Groups→List ℤ) : ℕ := by
  classical
  exact Fintype.card {p : Factor L→Factor L // ValidPairing L p}
lemma diagramCount_pos_of_pairing {L : Groups→List ℤ} (p : Factor L→Factor L)
    (hp : ValidPairing L p) : 1≤diagramCount L := by
  classical
  unfold diagramCount
  exact Fintype.card_pos_iff.mpr ⟨⟨p,hp⟩⟩

/-- Four monomials from the two-tail selected term, with all factors individually labelled. -/
def chosenList (h r s i j : ℤ) (g : Groups) : List ℤ :=
  if g=0 then [0,0] else if g=1 then [h,0,i,h,0,j] else if g=2 then [r,r,i] else [s,s,j]
abbrev Chosen (h r s i j : ℤ) := Factor (chosenList h r s i j)
def fa (h r s i j : ℤ) (n : Fin 2) : Chosen h r s i j :=
  ⟨0,⟨n.val,by simpa [chosenList] using n.isLt⟩⟩
def fb (h r s i j : ℤ) (n : Fin 6) : Chosen h r s i j :=
  ⟨1,⟨n.val,by simpa [chosenList] using n.isLt⟩⟩
def fc (h r s i j : ℤ) (n : Fin 3) : Chosen h r s i j :=
  ⟨2,⟨n.val,by simpa [chosenList] using n.isLt⟩⟩
def fd (h r s i j : ℤ) (n : Fin 3) : Chosen h r s i j :=
  ⟨3,⟨n.val,by simpa [chosenList] using n.isLt⟩⟩
def chosenPair (h r s i j : ℤ) (x : Chosen h r s i j) : Chosen h r s i j :=
  if x.1=0 then
    if x.2.val=0 then fb h r s i j 1 else fb h r s i j 4
  else if x.1=1 then
    if x.2.val=0 then fb h r s i j 3 else
    if x.2.val=1 then fa h r s i j 0 else
    if x.2.val=2 then fc h r s i j 2 else
    if x.2.val=3 then fb h r s i j 0 else
    if x.2.val=4 then fa h r s i j 1 else fd h r s i j 2
  else if x.1=2 then
    if x.2.val=0 then fc h r s i j 1 else
    if x.2.val=1 then fc h r s i j 0 else fb h r s i j 2
  else
    if x.2.val=0 then fd h r s i j 1 else
    if x.2.val=1 then fd h r s i j 0 else fb h r s i j 5
lemma chosen_pair_basic (h r s i j : ℤ) :
    (∀ x, chosenPair h r s i j (chosenPair h r s i j x)=x) ∧
    (∀ x, chosenPair h r s i j x≠x) ∧
    (∀ x, factorTime (chosenPair h r s i j x)=factorTime x) := by
  constructor
  · rintro ⟨g,n⟩
    fin_cases g <;> fin_cases n <;> simp [chosenPair,fa,fb,fc,fd,chosenList] <;> rfl
  constructor
  · rintro ⟨g,n⟩
    fin_cases g <;> fin_cases n <;> simp [chosenPair,fa,fb,fc,fd,chosenList] <;> intro he
    all_goals
      have H := congrArg (fun x : Chosen h r s i j => (x.1.val,x.2.val)) he
      simp at H
  · rintro ⟨g,n⟩
    fin_cases g <;> fin_cases n <;> simp [chosenPair,fa,fb,fc,fd,chosenList,factorTime]
lemma chosen_connected (h r s i j : ℤ) : Connected (chosenPair h r s i j) := by
  intro S hS hU
  by_cases hB : (1:Groups)∈S
  · have H : ∃ g : Groups,g∉S := by
      by_contra hn
      push_neg at hn
      exact hU (eq_univ_of_forall hn)
    obtain ⟨g,hg⟩ := H
    fin_cases g
    · exact ⟨fb h r s i j 1,hB,by simpa [chosenPair,fa,fb] using hg⟩
    · exact False.elim (hg hB)
    · exact ⟨fb h r s i j 2,hB,by simpa [chosenPair,fc,fb] using hg⟩
    · exact ⟨fb h r s i j 5,hB,by simpa [chosenPair,fd,fb] using hg⟩
  · obtain ⟨g,hg⟩ := hS
    fin_cases g
    · exact ⟨fa h r s i j 0,by simpa [fa] using hg,by simpa [chosenPair,fb,fa] using hB⟩
    · exact False.elim (hB hg)
    · exact ⟨fc h r s i j 2,by simpa [fc] using hg,by simpa [chosenPair,fb,fc] using hB⟩
    · exact ⟨fd h r s i j 2,by simpa [fd] using hg,by simpa [chosenPair,fb,fd] using hB⟩
theorem chosen_pair_count (h r s i j : ℤ) : 1≤diagramCount (chosenList h r s i j) := by
  have H := chosen_pair_basic h r s i j
  exact diagramCount_pos_of_pairing (chosenPair h r s i j) ⟨H.1,H.2.1,H.2.2,chosen_connected h r s i j⟩

/-- A finite diagram polynomial is the exact sum over separately labelled ordered choices. -/
def diagramPolynomial {I : Type} [Fintype I] (w : Groups→I→ℝ) (L : Groups→I→List ℤ) : ℝ :=
  ∑ z : Groups→I, (∏ g,w g (z g))*(diagramCount (fun g=>L g (z g)):ℝ)
lemma diagramPolynomial_nonneg {I : Type} [Fintype I] (w : Groups→I→ℝ) (L : Groups→I→List ℤ)
    (hw : ∀ g z,0≤w g z) : 0≤diagramPolynomial w L := by
  unfold diagramPolynomial
  exact Finset.sum_nonneg fun z _=>mul_nonneg (Finset.prod_nonneg fun g _=>hw g (z g)) (by positivity)
lemma selected_terms_lower {I J : Type} [Fintype I] [Fintype J] (w : Groups→I→ℝ)
    (L : Groups→I→List ℤ) (hw : ∀ g z,0≤w g z) (f : J ↪ (Groups→I))
    (hf : ∀ z,1≤diagramCount (fun g=>L g (f z g))) :
    (∑ z : J, ∏ g,w g (f z g)) ≤ diagramPolynomial w L := by
  classical
  unfold diagramPolynomial
  calc
    _ ≤ ∑ z : J,(∏ g,w g (f z g))*(diagramCount (fun g=>L g (f z g)):ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      have H : (1:ℝ)≤(diagramCount (fun g=>L g (f z g)):ℝ) := by exact_mod_cast hf z
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H (Finset.prod_nonneg fun g _=>hw g (f z g))
    _ = ∑ z∈Finset.univ.map f,(∏ g,w g (z g))*(diagramCount (fun g=>L g (z g)):ℝ) := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>
      mul_nonneg (Finset.prod_nonneg fun g _=>hw g (z g)) (by positivity))
end
end Larch
#print axioms Larch.chosen_pair_count
#print axioms Larch.selected_terms_lower
