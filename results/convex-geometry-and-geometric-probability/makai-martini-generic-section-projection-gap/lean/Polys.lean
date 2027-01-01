import Base
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
open scoped BigOperators
open MvPolynomial
namespace MM
noncomputable section
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
def ev {d} (p : Poly d) (z : V d) : ℝ := MvPolynomial.eval z p
def gr {d} (p : Poly d) (z : V d) : V d := fun l => ev (pderiv l p) z
def lin {d} (a : ℝ) (v b : V d) : Poly d :=
  C a + ∑ l, C (v l) * (X l - C (b l))
lemma ev_lin {d} (a : ℝ) (v b z : V d) : ev (lin a v b) z = a + dot v (z-b) := by
  simp [ev,lin,dot]
lemma ev_lin_center {d} (a : ℝ) (v b : V d) : ev (lin a v b) b = a := by
  simp [ev_lin,dot]
lemma gr_lin {d} (a : ℝ) (v b z : V d) : gr (lin a v b) z = v := by
  classical
  ext l
  simp [gr,ev,lin,Pi.single_apply]
lemma deg_lin {d} (a : ℝ) (v b : V d) : (lin a v b).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le (by simp)
  apply totalDegree_finsetSum_le
  intro l hl
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add]
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  simp
def vanisher {d} (a b : V d) : Poly d := lin 0 (a-b) b
lemma vanisher_zero {d} (a b : V d) : ev (vanisher a b) b = 0 := ev_lin_center _ _ _
lemma vanisher_pos {d} {a b : V d} (h : a ≠ b) : 0 < ev (vanisher a b) a := by
  rw [vanisher,ev_lin,zero_add]
  exact dot_self_pos (sub_ne_zero.mpr h)
lemma gr_mul {d} (p q : Poly d) (z : V d) :
    gr (p*q) z = ev q z • gr p z + ev p z • gr q z := by
  ext l
  simp only [gr,ev,pderiv_mul,map_add,map_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma ev_mul {d} (p q : Poly d) (z : V d) :
    ev (p*q) z = ev p z * ev q z := by simp [ev]
def ZeroJet {d} (p : Poly d) (z : V d) : Prop := ev p z = 0 ∧ gr p z = 0
lemma zeroJet_square {d} {p : Poly d} {z : V d} (h : ev p z = 0) :
    ZeroJet (p^2) z := by
  simp [ZeroJet,pow_two,ev_mul,gr_mul,h]
lemma zeroJet_mul {d} {p : Poly d} {z : V d} (h : ZeroJet p z) (q : Poly d) :
    ZeroJet (p*q) z := by
  simp [ZeroJet,ev_mul,gr_mul,h.1,h.2]
noncomputable def guard {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) (i : ι) : Poly d :=
  ∏ j ∈ Finset.univ.erase i, (vanisher (w i) (w j))^2
lemma guard_pos {d} {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → V d}
    (hw : Function.Injective w) (i : ι) : 0 < ev (guard w i) (w i) := by
  unfold guard ev
  rw [map_prod]
  apply Finset.prod_pos
  intro j hj
  rw [map_pow]
  exact pow_pos (vanisher_pos (fun h => (Finset.ne_of_mem_erase hj) (hw h).symm)) _
lemma guard_vanish {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) {i j : ι} (hij : j ≠ i) : ZeroJet (guard w i) (w j) := by
  classical
  unfold guard
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  exact zeroJet_mul (zeroJet_square (vanisher_zero _ _)) _
lemma deg_guard {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) (i : ι) : (guard w i).totalDegree ≤ 2*Fintype.card ι := by
  unfold guard
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (2:ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (totalDegree_pow _ _).trans
      have hh := deg_lin 0 (w i-w j) (w j)
      change (vanisher (w i) (w j)).totalDegree ≤ 1 at hh
      omega
    _ ≤ 2*Fintype.card ι := by
      rw [Finset.sum_const_nat (fun _ _ => rfl)]
      have h := Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset ι))
      rw [Finset.card_univ] at h
      omega
noncomputable def singleJet {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) (i : ι) (a : ℝ) (v : V d) : Poly d :=
  let q := guard w i
  let c := a / ev q (w i)
  q * lin c (fun l => (v l - c*gr q (w i) l) / ev q (w i)) (w i)
lemma singleJet_at {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {w : ι → V d} (hw : Function.Injective w) (i : ι) (a : ℝ) (v : V d) :
    ev (singleJet w i a v) (w i) = a ∧ gr (singleJet w i a v) (w i) = v := by
  have hq : ev (guard w i) (w i) ≠ 0 := (guard_pos hw i).ne'
  simp only [singleJet,ev_mul,ev_lin_center,gr_mul,gr_lin]
  constructor
  · field_simp
  · ext l
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
lemma singleJet_else {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) {i j : ι} (hij : j ≠ i) (a : ℝ) (v : V d) :
    ZeroJet (singleJet w i a v) (w j) :=
  zeroJet_mul (guard_vanish w hij) _
lemma deg_singleJet {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → V d) (i : ι) (a : ℝ) (v : V d) :
    (singleJet w i a v).totalDegree ≤ 2*Fintype.card ι+1 := by
  unfold singleJet
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add (deg_guard w i) (deg_lin _ _ _)
lemma ev_sum {d} {ι : Type} (s : Finset ι) (p : ι → Poly d) (z : V d) :
    ev (∑ i ∈ s, p i) z = ∑ i ∈ s, ev (p i) z := by simp [ev]
lemma gr_sum {d} {ι : Type} (s : Finset ι) (p : ι → Poly d) (z : V d) :
    gr (∑ i ∈ s, p i) z = ∑ i ∈ s, gr (p i) z := by
  ext l
  simp [gr,ev,Finset.sum_apply]
lemma interpolate {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {w : ι → V d} (hw : Function.Injective w) (a : ι → ℝ) (v : ι → V d) :
    ∃ p : Poly d, p.totalDegree ≤ 2*Fintype.card ι+1 ∧
      ∀ i, ev p (w i) = a i ∧ gr p (w i) = v i := by
  refine ⟨∑ j, singleJet w j (a j) (v j), ?_, ?_⟩
  · exact totalDegree_finsetSum_le (fun j _ => deg_singleJet w j (a j) (v j))
  intro i
  have h := singleJet_at hw i (a i) (v i)
  constructor
  · rw [ev_sum,Finset.sum_eq_single i]
    · exact h.1
    · intro j hj hji
      exact (singleJet_else w hji.symm (a j) (v j)).1
    · simp
  · rw [gr_sum,Finset.sum_eq_single i]
    · exact h.2
    · intro j hj hji
      exact (singleJet_else w hji.symm (a j) (v j)).2
    · simp
end
end MM
