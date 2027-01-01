import Core
import Mathlib.Tactic.Ring
namespace Mykh
noncomputable section
variable {ι : Type*}
inductive Sep {X : Type*} [TopologicalSpace X] : (X → ι → ℝ) → Prop
| atom (f : X → ℝ) (g : ι → ℝ) (hf : Continuous f) : Sep (fun x i => f x*g i)
| plus {f g : X → ι → ℝ} (hf : Sep f) (hg : Sep g) : Sep (fun x i => f x i+g x i)

lemma Sep.times {X : Type*} [TopologicalSpace X] {f g : X → ι → ℝ}
    (hf : Sep f) (hg : Sep g) : Sep (fun x i => f x i*g x i) := by
  induction hf with
  | atom a b ha =>
    induction hg with
    | atom c d hc =>
      convert Sep.atom (fun x => a x*c x) (fun i => b i*d i) (ha.mul hc) using 1
      funext x i; ring
    | plus _ _ ih ik => simpa only [mul_add] using ih.plus ik
  | plus _ _ ih ik => simpa only [add_mul] using ih.plus ik

lemma sepOne {X : Type*} [TopologicalSpace X] : Sep (fun (_ : X) (_ : ι) => (1:ℝ)) := by
  simpa using Sep.atom (fun _ : X => (1:ℝ)) (fun _ : ι => (1:ℝ)) continuous_const

def kern (m : ℕ) (s t : ℝ) := (1-(s-t)^2)^m
lemma kern_sep (m : ℕ) (z : ι → ℝ) : Sep (fun s i => kern m s (z i)) := by
  have h : Sep (fun s : ℝ => fun i => 1-(s-z i)^2) := by
    have a := Sep.atom (fun s : ℝ => 1-s^2) (fun _ : ι => 1) (continuous_const.sub (continuous_id.pow 2))
    have b := Sep.atom (fun s : ℝ => 2*s) z (continuous_const.mul continuous_id)
    have c := Sep.atom (fun _ : ℝ => (1:ℝ)) (fun i => -(z i)^2) continuous_const
    convert (a.plus b).plus c using 1
    funext s i; ring
  unfold kern
  induction m with
  | zero => simpa using (sepOne (X:=ℝ) (ι:=ι))
  | succ n ih => simpa only [pow_succ] using ih.times h

lemma sepL (t : ι → ℝ) {f : ℝ → ι → ℝ} (h : Sep f) :
    Sep (fun a : E ι => fun i => L (fun j => f (t j) i) a) := by
  induction h with
  | atom u v hu =>
    convert Sep.atom (L (fun j => u (t j))) v (L_cont _) using 1
    funext a i
    rw [L_sum,L_sum,Finset.sum_mul]
    simp only [mul_assoc]
  | plus _ _ ih ik =>
    convert ih.plus ik using 1
    funext a i
    simp only [L_sum,mul_add,Finset.sum_add_distrib]

lemma sepCont {f : E ι → ι → ℝ} (h : Sep f) (w : ι → ℝ) :
    Continuous (fun a => ∑ i ∈ support a, val a i*w i*f a i) := by
  induction h with
  | atom u v hu =>
    convert (L_cont (fun i => w i*v i)).mul hu using 1
    funext a
    change (∑ i ∈ support a, val a i*w i*(u a*v i)) = L (fun i => w i*v i) a*u a
    rw [L_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  | plus _ _ ih ik =>
    convert ih.add ik using 1
    funext a
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

def graphM (t : ι → ℝ) (m d : ℕ) (w : ι → ℝ) (γ : ι → Fin d → ι) (a : E ι) :=
  ∑ i ∈ support a, val a i*w i*∏ j, L (fun k => kern m (t k) (t (γ i j))) a
lemma graphM_cont (t : ι → ℝ) (m d : ℕ) (w : ι → ℝ) (γ : ι → Fin d → ι) :
    Continuous (graphM t m d w γ) := by
  have h (S : Finset (Fin d)) : Sep (fun a : E ι => fun i =>
      ∏ j ∈ S, L (fun k => kern m (t k) (t (γ i j))) a) := by
    induction S using Finset.induction_on with
    | empty => simpa using (sepOne (X:=E ι) (ι:=ι))
    | @insert j S hj ih =>
      simp only [Finset.prod_insert hj]
      exact (sepL t (kern_sep m (fun i => t (γ i j)))).times ih
  exact sepCont (h Finset.univ) w
end
end Mykh
