import Tilt
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem DLaw.ext {α : Type*} (p q : DLaw α) (h : ∀ x,p x=q x) : p=q := by
  cases p with | mk p hp =>
    cases q with | mk q hq =>
      congr 1
      funext x
      exact h x

theorem push_comp {α β γ : Type*} (p : DLaw α) (f : α→β) (g : β→γ) :
    push (push p f) g=push p (g∘f) := by
  classical
  apply DLaw.ext
  intro z
  change (∑' y : β, if g y=z then ∑' x,if f x=y then p x else 0 else 0)=
    ∑' x,if g (f x)=z then p x else 0
  have E (y : β) : (if g y=z then ∑' x,if f x=y then p x else 0 else 0)=
      ∑' x,if g y=z ∧ f x=y then p x else 0 := by by_cases h:g y=z <;> simp [h]
  simp_rw [E]; rw [ENNReal.tsum_comm]
  apply tsum_congr; intro x
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy; simp [Ne.symm hy]

theorem iid_push {α β : Type*} (p : DLaw α) (f : α→β) (n : ℕ) :
    push (iid p n) (fun x i => f (x i))=iid (push p f) n := by
  classical
  induction n with
  | zero =>
    apply DLaw.ext; intro y
    change (∑' x : Fin 0→α,@ite ℝ≥0∞ ((fun i => f (x i))=y) (Classical.propDecidable _) (iidMass p x) 0)=iidMass (push p f) y
    have H (x : Fin 0→α) : (fun i => f (x i))=y := Subsingleton.elim _ _
    simp [H,iidMass]
  | succ n ih =>
    apply DLaw.ext; intro y
    change (∑' x : Fin (n+1)→α,@ite ℝ≥0∞ ((fun i => f (x i))=y) (Classical.propDecidable _) (iidMass p x) 0)=iidMass (push p f) y
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq,ENNReal.tsum_prod']
    have E (a : α) (b : Fin n→α) : ((fun i => f (@Fin.cons n (fun _ => α) a b i))=y) ↔
        f a=y 0 ∧ (fun i => f (b i))=(fun i => y i.succ) := by
      constructor
      · intro h
        refine ⟨by simpa using congrFun h 0,?_⟩
        funext i; simpa using congrFun h i.succ
      · rintro ⟨h0,ht⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · simpa using congrFun ht j
    have E' (a : α) (b : Fin n→α) :
        (@ite ℝ≥0∞ ((fun i => f (@Fin.cons n (fun _ => α) a b i))=y) (Classical.propDecidable _) (iidMass p (Fin.cons a b)) 0)=
        (if f a=y 0 then p a else 0)*(@ite ℝ≥0∞ ((fun i => f (b i))=(fun i => y i.succ)) (Classical.propDecidable _) (iidMass p b) 0) := by
      simp only [E,iidMass_cons]
      by_cases h0:f a=y 0 <;> by_cases ht:(fun i => f (b i))=(fun i => y i.succ) <;> simp [h0,ht]
    change (∑' a : α,∑' b : Fin n→α,@ite ℝ≥0∞ ((fun i => f (@Fin.cons n (fun _ => α) a b i))=y) (Classical.propDecidable _) (iidMass p (Fin.cons a b)) 0)=_
    simp_rw [E',ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    have H := congrArg (fun q : DLaw (Fin n→β) => q (fun i => y i.succ)) ih
    change (∑' b : Fin n→α,@ite ℝ≥0∞ ((fun i => f (b i))=(fun i => y i.succ)) (Classical.propDecidable _) (iidMass p b) 0)=
      iidMass (push p f) (fun i => y i.succ) at H
    rw [H]
    unfold iidMass
    rw [Fin.prod_univ_succ]
    rfl

theorem prob_single {α : Type*} (p : DLaw α) (x : α) : p.prob {x}=p x := by
  classical
  unfold DLaw.prob
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [hy]

theorem prob_zero_of_point_zero {α : Type*} (p : DLaw α) (A : Set α)
    (h : ∀ x∈A,p x=0) : p.prob A=0 := by
  classical
  unfold DLaw.prob
  have E (x:α) : (if x∈A then p x else 0)=0 := by by_cases hx:x∈A <;> simp [hx,h x]
  simp_rw [E,tsum_zero]

theorem push_cond_prob {α β : Type*} (p : DLaw α) (f : α→β) (A B : Set β)
    (h : p.prob (f ⁻¹' A)≠0) (h' : (push p f).prob A≠0) :
    (push (cond p (f ⁻¹' A) h) f).prob B=(cond (push p f) A h').prob B := by
  rw [push_prob,cond_prob,cond_prob,push_prob,push_prob]
  rfl

theorem push_cond {α β : Type*} (p : DLaw α) (f : α→β) (A : Set β)
    (h : p.prob (f ⁻¹' A)≠0) (h' : (push p f).prob A≠0) :
    push (cond p (f ⁻¹' A) h) f = cond (push p f) A h' := by
  apply DLaw.ext; intro y
  rw [← prob_single _ y,← prob_single _ y,push_cond_prob]
end
end Janson

