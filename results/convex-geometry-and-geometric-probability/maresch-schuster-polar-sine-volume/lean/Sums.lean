import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace MS
noncomputable section

variable {S V : Type} [Fintype S] [DecidableEq V]
abbrev Fun (S V : Type) := (V → S) → ℝ
variable (w : S → ℝ)

def avg (v : V) (f : Fun S V) : Fun S V := fun a => ∑ s, w s * f (Function.update a v s)
def integrate : List V → Fun S V → Fun S V
  | [], f => f
  | v::l, f => integrate l (avg w v f)

lemma avg_mono (hw : ∀ s, 0 ≤ w s) (v : V) {f g : Fun S V} (h : ∀ a, f a ≤ g a) :
    ∀ a, avg w v f a ≤ avg w v g a := fun a => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) (hw s)
lemma int_mono (hw : ∀ s, 0 ≤ w s) (l : List V) {f g : Fun S V} (h : ∀ a, f a ≤ g a) :
    ∀ a, integrate w l f a ≤ integrate w l g a := by
  induction l generalizing f g with
  | nil => exact h
  | cons v l ih => exact ih (avg_mono w hw v h)
lemma avg_add (v : V) (f g : Fun S V) : avg w v (f+g) = avg w v f+avg w v g := by
  funext a; simp [avg,Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma avg_mul_const (v : V) (f : Fun S V) (c : ℝ) :
    avg w v (fun a => c*f a) = fun a => c*avg w v f a := by
  funext a; simp [avg,←Finset.mul_sum,mul_left_comm]
lemma avg_zero (v : V) : avg w v (0:Fun S V) = 0 := by funext a; simp [avg]
lemma int_add (l : List V) (f g : Fun S V) : integrate w l (f+g) = integrate w l f+integrate w l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih => simp only [integrate,avg_add,ih]
lemma int_mul_const (l : List V) (f : Fun S V) (c : ℝ) : integrate w l (fun a=>c*f a) = fun a=>c*integrate w l f a := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih => simp only [integrate,avg_mul_const,ih]
lemma int_zero (l : List V) : integrate w l (0:Fun S V) = 0 := by induction l with
  | nil => rfl
  | cons v l ih => simpa only [integrate, avg_zero] using ih
lemma int_nonneg (hw : ∀ s,0≤w s) (l : List V) {f : Fun S V} (hf : ∀ a,0≤f a) (a : V→S) :
    0 ≤ integrate w l f a := by
  have h := int_mono w hw l (f:=0) (g:=f) hf a
  simpa only [int_zero,Pi.zero_apply] using h
lemma avg_const (v : V) (c : ℝ) : avg w v (fun _=>c) = fun _ => (∑ s,w s)*c := by
  funext a; simp [avg,Finset.sum_mul]
lemma int_const (l : List V) (c : ℝ) : integrate w l (fun _=>c) = fun _ => (∑ s,w s)^l.length*c := by
  induction l generalizing c with
  | nil => simp [integrate]
  | cons v l ih => simp [integrate,avg_const,ih,pow_succ,mul_assoc]
lemma integrate_append (l m : List V) (f : Fun S V) : integrate w (l++m) f = integrate w m (integrate w l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append,integrate,ih]
lemma avg_comm (v t : V) (f : Fun S V) : avg w v (avg w t f) = avg w t (avg w v f) := by
  by_cases hv : v=t
  · subst t; rfl
  funext a
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s hs
  apply Finset.sum_congr rfl; intro r hr
  rw [Function.update_comm hv]
  ring
lemma int_perm {l m : List V} (h : l.Perm m) (f : Fun S V) : integrate w l f = integrate w m f := by
  induction h generalizing f with
  | nil => rfl
  | cons v h ih => exact ih _
  | swap v t l => simp only [integrate,avg_comm w v t]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

def Indep (v : V) (g : Fun S V) : Prop := ∀ a s, g (Function.update a v s)=g a
lemma avg_mul_indep (v : V) (f g : Fun S V) (hg : Indep v g) :
    avg w v (f*g)=avg w v f*g := by
  funext a
  simp only [avg,Pi.mul_apply,hg a,←mul_assoc,Finset.sum_mul]
lemma avg_indep (v : V) (f : Fun S V) (hf : Indep v f) : avg w v f = fun a=>(∑ s,w s)*f a := by
  funext a; simp only [avg,hf a,Finset.sum_mul]
lemma int_mul_indep (l : List V) (f g : Fun S V) (hg : ∀ v∈l, Indep v g) :
    integrate w l (f*g)=integrate w l f*g := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    simp only [integrate,avg_mul_indep w v f g (hg v (by simp))]
    exact ih _ (fun x hx=>hg x (by simp [hx]))
lemma indep_avg (v t : V) (hne : v≠t) (f : Fun S V) (h : Indep v f) : Indep v (avg w t f) := by
  intro a s
  unfold avg
  apply Finset.sum_congr rfl; intro r hr
  rw [Function.update_comm hne,h]
lemma avg_eliminates (v : V) (f : Fun S V) : Indep v (avg w v f) := by
  intro a s; simp [avg,Function.update_idem]
lemma int_eliminates (l : List V) (v : V) (hv : v∈l) (f : Fun S V) : Indep v (integrate w l f) := by
  obtain ⟨l₁,l₂,h⟩ := List.append_of_mem hv
  subst l
  have hp : (l₁++v::l₂).Perm ((l₁++l₂)++[v]) := by
    simpa [List.append_assoc] using (List.Perm.append_left l₁ (List.perm_middle (a:=v) (l₁:=l₂) (l₂:=[])).symm)
  rw [int_perm w hp,integrate_append]
  exact avg_eliminates w v _

end
end MS
