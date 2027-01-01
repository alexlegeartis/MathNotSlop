import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def rp (s : Finset ℝ) : Polynomial ℝ := ∏ r ∈ s, (X-C r)
def cardP (s : Finset ℝ) (v : ℝ) : Polynomial ℝ := rp (s.erase v)
def aug (s : Finset ℝ) (v : ℝ) : Polynomial ℝ := X*(X-1)*cardP s v

@[simp] lemma rp_eval (s : Finset ℝ) (x : ℝ) : (rp s).eval x=∏ r ∈ s, (x-r) := by
  simp [rp,Polynomial.eval_prod]
lemma rp_monic (s : Finset ℝ) : (rp s).Monic := monic_prod_X_sub_C id s
lemma rp_deg (s : Finset ℝ) : (rp s).natDegree=s.card := by
  unfold rp
  rw [natDegree_prod_of_monic s (fun r : ℝ => X-C r) (fun i _ => monic_X_sub_C i)]
  simp
lemma rp_ne (s : Finset ℝ) : rp s ≠ 0 := (rp_monic s).ne_zero
lemma rp_eval_zero_iff (s : Finset ℝ) (x : ℝ) : (rp s).eval x=0 ↔ x∈s := by
  rw [rp_eval,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨r,hr,h⟩
    rwa [sub_eq_zero.mp h]
  · intro h
    exact ⟨x,h,sub_self _⟩
lemma rp_erase {s : Finset ℝ} {v : ℝ} (hv : v∈s) :
    rp s=(X-C v)*rp (s.erase v) := by
  unfold rp
  rw [← Finset.mul_prod_erase _ _ hv]
lemma cardP_monic (s : Finset ℝ) (v : ℝ) : (cardP s v).Monic := rp_monic _
lemma cardP_deg {s : Finset ℝ} {v : ℝ} (hv : v∈s) : (cardP s v).natDegree=s.card-1 := by
  rw [cardP,rp_deg,Finset.card_erase_of_mem hv]
lemma cardP_at_ne (s : Finset ℝ) (v : ℝ) : (cardP s v).eval v ≠ 0 := by
  rw [cardP,ne_eq,rp_eval_zero_iff]
  simp
lemma cardP_at_other {s : Finset ℝ} {v x : ℝ} (hx : x∈s) (hne : x≠v) :
    (cardP s v).eval x=0 := by
  rw [cardP,rp_eval_zero_iff,Finset.mem_erase]
  exact ⟨hne,hx⟩
lemma rp_disj_union {p q : Finset ℝ} (h : Disjoint p q) : rp (p∪q)=rp p*rp q := by
  unfold rp
  rw [Finset.prod_union h]
lemma cardP_left {p q : Finset ℝ} {v : ℝ} (h : Disjoint p q) (hv : v∈p) :
    cardP (p∪q) v=cardP p v*rp q := by
  have hn : v∉q := fun hx=>Finset.disjoint_left.mp h hv hx
  rw [cardP,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hn,rp_disj_union (h.mono_left (Finset.erase_subset _ _))]
  rfl
lemma cardP_right {p q : Finset ℝ} {v : ℝ} (h : Disjoint p q) (hv : v∈q) :
    cardP (p∪q) v=rp p*cardP q v := by
  have hn : v∉p := fun hx=>Finset.disjoint_left.mp h hx hv
  rw [cardP,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hn,rp_disj_union (h.mono_right (Finset.erase_subset _ _))]
  rfl
lemma derivative_rp_at {s : Finset ℝ} {v : ℝ} (hv : v∈s) :
    (rp s).derivative.eval v=(cardP s v).eval v := by
  rw [rp_erase hv,derivative_mul]
  simp [cardP]
lemma rp_eval_pos_gt {s : Finset ℝ} {z : ℝ}
    (h : ∀ r∈s, r≤1) (hz : 1<z) : 0<(rp s).eval z := by
  rw [rp_eval]
  exact Finset.prod_pos (fun r hr => sub_pos.mpr ((h r hr).trans_lt hz))
lemma rp_eval_pos_lt {s : Finset ℝ} {z : ℝ}
    (h : ∀ r∈s, 0≤r) (hz : z<0) (he : Even s.card) : 0<(rp s).eval z := by
  rw [rp_eval]
  have H : (∏ r ∈ s, (z-r)) = (∏ _r ∈ s, (-1:ℝ))*(∏ r ∈ s, (r-z)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    ring
  rw [H,Finset.prod_const,he.neg_one_pow,one_mul]
  exact Finset.prod_pos (fun r hr => sub_pos.mpr (hz.trans_le (h r hr)))
lemma cardP_out {s : Finset ℝ} {v z : ℝ} (h : ∀ r∈s, r∈Set.Ioo (0:ℝ) 1)
    (he : Even (s.erase v).card) (hz : z<0 ∨ 1<z) : 0<(cardP s v).eval z := by
  rcases hz with h0|h1
  · exact rp_eval_pos_lt (fun r hr=>(h r (Finset.mem_of_mem_erase hr)).1.le) h0 he
  · exact rp_eval_pos_gt (fun r hr=>(h r (Finset.mem_of_mem_erase hr)).2.le) h1
lemma aug_monic (s : Finset ℝ) (v : ℝ) : (aug s v).Monic := by
  unfold aug
  exact (monic_X.mul (by simpa using monic_X_sub_C (1:ℝ))).mul (cardP_monic _ _)
lemma aug_deg {s : Finset ℝ} {v : ℝ} (hv : v∈s) :
    (aug s v).natDegree=s.card+1 := by
  unfold aug
  have H : (X-1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1:ℝ)
  rw [(monic_X.mul H).natDegree_mul (cardP_monic _ _),monic_X.natDegree_mul H,cardP_deg hv]
  have H2 : (X-1 : ℝ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℝ)
  rw [natDegree_X,H2]
  have h := Finset.card_pos.mpr ⟨v,hv⟩
  omega
@[simp] lemma aug_eval (s : Finset ℝ) (v x : ℝ) : (aug s v).eval x=x*(x-1)*(cardP s v).eval x := by simp [aug]
lemma aug_out {s : Finset ℝ} {v z : ℝ} (h : ∀ r∈s, r∈Set.Ioo (0:ℝ) 1)
    (he : Even (s.erase v).card) (hz : z<0 ∨ 1<z) : 0<(aug s v).eval z := by
  rw [aug_eval]
  have H : 0<z*(z-1) := by
    rcases hz with h0|h1
    · exact mul_pos_of_neg_of_neg h0 (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  exact mul_pos H (cardP_out h he hz)

/-- Polynomial quotient for the Gaussian resolvent argument. -/
lemma cancel_at {P F : Polynomial ℝ} {z : ℝ} {d : ℕ} (hD : 0<d)
    (hp : (P^2).natDegree≤d) (hf : F.natDegree≤d) :
    ∃ R : Polynomial ℝ, R.natDegree<d ∧
      C ((P.eval z)^2)*F-C (F.eval z)*P^2 = (X-C z)*R := by
  let G := C ((P.eval z)^2)*F-C (F.eval z)*P^2
  have hd : G.natDegree≤d := by
    unfold G
    have H1 : (C ((P.eval z)^2)*F).natDegree ≤ d := by
      exact natDegree_mul_le.trans (by simpa using hf)
    have H2 : (C (F.eval z)*P^2).natDegree ≤ d := by
      exact natDegree_mul_le.trans (by simpa using hp)
    exact (natDegree_sub_le _ _).trans (max_le H1 H2)
  have hz : G.IsRoot z := by
    unfold G IsRoot
    simp
    ring
  obtain ⟨R,hR⟩ := (dvd_iff_isRoot.mpr hz)
  refine ⟨R,?_,hR⟩
  by_cases hr : R=0
  · simpa [hr] using hD
  · rw [hR,natDegree_mul (X_sub_C_ne_zero z) hr,natDegree_X_sub_C] at hd
    omega
lemma monic_diff {F P : Polynomial ℝ} {d : ℕ} (hD : 0<d)
    (hf : F.Monic) (hp : P.Monic) (hF : F.natDegree=d) (hP : P.natDegree=d) :
    (F-P).natDegree<d := by
  have H := natDegree_sub_le F P
  rw [hF,hP,max_self] at H
  by_contra! h
  have he : (F-P).natDegree=d := le_antisymm H h
  have hF' := hf.coeff_natDegree
  have hP' := hp.coeff_natDegree
  rw [hF] at hF'
  rw [hP] at hP'
  have hc : (F-P).coeff d=0 := by rw [coeff_sub,hF',hP',sub_self]
  by_cases hn : F-P=0
  · rw [hn,natDegree_zero] at he
    omega
  · exact (leadingCoeff_ne_zero.mpr hn) (by rwa [leadingCoeff,he])
end
end JacobiQuad
