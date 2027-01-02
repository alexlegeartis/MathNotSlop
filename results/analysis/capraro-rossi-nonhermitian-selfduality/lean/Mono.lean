import Column
open Complex
open scoped ComplexConjugate
namespace Radius269
def Monomial (T : V ≃ₗ[ℂ] V) : Prop :=
  (∃ a b : ℂ, normSq a = 1 ∧ normSq b = 1 ∧ ∀ x : V, T x = (a*x.1,b*x.2)) ∨
  (∃ a b : ℂ, normSq a = 1 ∧ normSq b = 1 ∧ ∀ x : V, T x = (b*x.2,a*x.1))
lemma mono (T : V ≃ₗ[ℂ] V) (e : sq (T (1,0)) = 1) (f : sq (T (0,1)) = 1)
    (u : (T (1,0)).2 = 0 ∨ (T (1,0)).1 = 0)
    (v : (T (0,1)).2 = 0 ∨ (T (0,1)).1 = 0) : Monomial T := by
  unfold sq at e f
  rcases u with h|h <;> rcases v with k|k
  · obtain ⟨x,hx⟩ := T.surjective (0,1)
    rw [expand T x] at hx
    have E := congrArg Prod.snd hx
    simp [h,k] at E
  · left
    refine ⟨(T (1,0)).1,(T (0,1)).2,by simpa [h] using e,by simpa [k] using f,?_⟩
    intro x
    rw [expand T x]
    apply Prod.ext <;> simp [h,k,mul_comm]
  · right
    refine ⟨(T (1,0)).2,(T (0,1)).1,by simpa [h] using e,by simpa [k] using f,?_⟩
    intro x
    rw [expand T x]
    apply Prod.ext <;> simp [h,k,mul_comm]
  · obtain ⟨x,hx⟩ := T.surjective (1,0)
    rw [expand T x] at hx
    have E := congrArg Prod.fst hx
    simp [h,k] at E
lemma real_unit (a : ℂ) (e : normSq a = 1) (h : conj a = a) : a = 1 ∨ a = -1 := by
  have g := Complex.mul_conj a
  rw [h,e,Complex.ofReal_one] at g
  exact mul_eq_zero.mp (show (a-1)*(a+1) = 0 by linear_combination g) |>.imp
    sub_eq_zero.mp (fun s => eq_neg_of_add_eq_zero_left s)
lemma herm (T : V ≃ₗ[ℂ] V) (h : Monomial T)
    (sym : ∀ x y : V, form (T x) y = conj (form (T y) x)) :
    (∀ x : V, T x = (x.1,-x.2)) ∨ (∀ x : V, T x = (-x.1,x.2)) ∨
    (∀ x : V, T x = (x.2,x.1)) ∨ (∀ x : V, T x = (-x.2,-x.1)) := by
  have e := sym (1,0) (1,0)
  have g := sym (1,0) (0,1)
  rcases h with ⟨a,b,ha,_,t⟩|⟨a,b,ha,_,t⟩
  · simp [t,form] at e g
    have r : conj a = a := e
    have s : a = -b := by simpa only [r] using g
    have sb : b = -a := by rw [s,neg_neg]
    rcases real_unit a ha r with p|p
    · exact Or.inl (fun x => by simp [t,sb,p])
    · exact Or.inr (Or.inl (fun x => by simp [t,sb,p]))
  · simp [t,form] at e g
    have r : conj a = a := by simpa using e
    have s : a = b := by simpa only [r] using g
    rcases real_unit a ha r with p|p
    · exact Or.inr (Or.inr (Or.inl (fun x => by simp [t,← s,p])))
    · exact Or.inr (Or.inr (Or.inr (fun x => by simp [t,← s,p])))
end Radius269
