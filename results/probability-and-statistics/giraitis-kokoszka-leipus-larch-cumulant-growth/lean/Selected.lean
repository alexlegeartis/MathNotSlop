import Mathlib.Algebra.BigOperators.Fin
import Diagram
namespace Larch
noncomputable section
open scoped BigOperators
open Finset
abbrev Choices (M : ℕ) := Fin M × Fin M × Bool × Bool
def selected {K M h r s : ℕ} (hK : 2≤K) (hh : 0<h) (hKh : h≤K)
    (hM : M≤K) (hr : r+M≤K) (hs : s+M≤K) (z : Choices M) (g : Groups) : SqPath K :=
  let i := z.1.val
  let j := z.2.1.val
  let p0 := emptyPath K
  let pr := onePath K (r+i) (by omega) (by dsimp [i]; have := z.1.isLt; omega)
  let ps := onePath K (s+j) (by omega) (by dsimp [j]; have := z.2.1.isLt; omega)
  if g=0 then (p0,p0)
  else if g=1 then
    (twoPath K (h-1) i hK (by omega) (by dsimp [i]; have := z.1.isLt; omega),
     twoPath K (h-1) j hK (by omega) (by dsimp [j]; have := z.2.1.isLt; omega))
  else if g=2 then (if z.2.2.1 then (p0,pr) else (pr,p0))
  else (if z.2.2.2 then (p0,ps) else (ps,p0))
def groupTimes (h r s : ℕ) (g : Groups) : ℤ :=
  if g=0 then 0 else if g=1 then h else if g=2 then r else s
lemma selected_injective {K M h r s : ℕ} (hK : 2≤K) (hh : 0<h) (hKh : h≤K)
    (hM : M≤K) (hr : r+M≤K) (hs : s+M≤K) :
    Function.Injective (selected hK hh hKh hM hr hs) := by
  intro z w H
  rcases z with ⟨i,j,c,d⟩
  rcases w with ⟨i',j',c',d'⟩
  have H1 := congrArg (fun p : SqPath K => p.1.1) (congrFun H (1:Groups))
  have H2 := congrArg (fun p : SqPath K => p.2.1) (congrFun H (1:Groups))
  simp [selected,twoPath,mkPath] at H1 H2
  have hi : i=i' := Fin.ext H1
  have hj : j=j' := Fin.ext H2
  subst i'; subst j'
  have H3 := congrArg (fun p : SqPath K => p.1.1.length) (congrFun H (2:Groups))
  have H4 := congrArg (fun p : SqPath K => p.1.1.length) (congrFun H (3:Groups))
  have Hc : c=c' := by
    cases c <;> cases c' <;> simp [selected,onePath,emptyPath,mkPath] at H3 ⊢
  have Hd : d=d' := by
    cases d <;> cases d' <;> simp [selected,onePath,emptyPath,mkPath] at H4 ⊢
  simp [Hc,Hd]

lemma selected_times {K M h r s : ℕ} (hK : 2≤K) (hh : 0<h) (hKh : h≤K)
    (hM : M≤K) (hr : r+M≤K) (hs : s+M≤K) (z : Choices M) :
    (fun g=>sqTimes (groupTimes h r s g) (selected hK hh hKh hM hr hs z g)) =
      chosenList (h:ℤ) (r:ℤ) (s:ℤ) (-(z.1.val:ℤ)-1) (-(z.2.1.val:ℤ)-1) := by
  rcases z with ⟨i,j,c,d⟩
  funext g
  fin_cases g <;> cases c <;> cases d <;>
    simp [selected,groupTimes,sqTimes,times,tailTimes,chosenList,twoPath,onePath,emptyPath,mkPath] <;> omega

lemma selected_weight {K M h r s : ℕ} (hK : 2≤K) (hh : 0<h) (hKh : h≤K)
    (hM : M≤K) (hr : r+M≤K) (hs : s+M≤K) (z : Choices M) (b : ℕ→ℝ) :
    (∏ g : Groups,sqWeight b (selected hK hh hKh hM hr hs z g)) =
      b (h-1)^2 * (b z.1.val*b (r+z.1.val)) * (b z.2.1.val*b (s+z.2.1.val)) := by
  rcases z with ⟨i,j,c,d⟩
  cases c <;> cases d <;>
    simp [Groups,Fin.prod_univ_succ,selected,sqWeight,weight,twoPath,onePath,emptyPath,mkPath] <;> ring

def lagSum (b : ℕ→ℝ) (M u : ℕ) : ℝ := ∑ i : Fin M,b i.val*b (u+i.val)
/-- Exactly the selected rectangles of ordered terms (including the two cross terms
at each of the two later times). No need to assume distinct innovation times i,j. -/
theorem finite_two_tails (b : ℕ→ℝ) (hb : ∀ j,0≤b j) {K M h r s : ℕ}
    (hK : 2≤K) (hh : 0<h) (hKh : h≤K) (hM : M≤K) (hr : r+M≤K) (hs : s+M≤K) :
    4*b (h-1)^2*lagSum b M r*lagSum b M s ≤
      diagramPolynomial (I:=SqPath K) (fun _=>sqWeight b) (fun g=>sqTimes (groupTimes h r s g)) := by
  let E : Choices M ↪ (Groups→SqPath K) :=
    ⟨selected hK hh hKh hM hr hs, selected_injective hK hh hKh hM hr hs⟩
  have H := selected_terms_lower (fun _=>sqWeight b) (fun g=>sqTimes (groupTimes h r s g))
    (fun _=>sqWeight_nonneg b hb) E (by
      intro z
      change 1≤diagramCount (fun g=>sqTimes (groupTimes h r s g) (selected hK hh hKh hM hr hs z g))
      rw [selected_times hK hh hKh hM hr hs z]
      exact chosen_pair_count _ _ _ _ _)
  apply le_trans _ H
  have HE (z : Choices M) : (∏ g,sqWeight b (E z g)) =
      b (h-1)^2 * (b z.1.val*b (r+z.1.val)) * (b z.2.1.val*b (s+z.2.1.val)) :=
    selected_weight hK hh hKh hM hr hs z b
  simp only [HE,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  unfold lagSum
  rw [Finset.mul_sum,Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  ring_nf
  exact le_rfl
end
end Larch
#print axioms Larch.finite_two_tails
