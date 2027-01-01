import SplitGraph
open scoped BigOperators
namespace MS
noncomputable section

variable {S V : Type} [Fintype S] [DecidableEq V]
variable (w : S→ℝ)

def Depends (l : List V) (f : Fun S V) : Prop := ∀ a b, (∀ v∈l,a v=b v) → f a=f b
lemma avg_depends {v : V} {l : List V} {f : Fun S V} (h : Depends (v::l) f) : Depends l (avg w v f) := by
  intro a b hab
  unfold avg
  apply Finset.sum_congr rfl; intro s hs
  congr 1
  apply h
  intro x hx
  by_cases he : x=v
  · subst x; simp
  · rw [Function.update_of_ne he,Function.update_of_ne he]
    exact hab x ((List.mem_cons.mp hx).resolve_left he)
lemma int_depends {l : List V} {f : Fun S V} (hf : Depends l f) (a b : V→S) :
    integrate w l f a=integrate w l f b := by
  induction l generalizing f with
  | nil => exact hf a b (by simp)
  | cons v l ih => exact ih (avg_depends w hf)

lemma avg_param {P : Type} (v : V) (p : (V→S)→P) (f : P→Fun S V) (h : ∀ a s,p (Function.update a v s)=p a) :
    avg w v (fun a=>f (p a) a)=fun a=>avg w v (f (p a)) a := by
  funext a
  unfold avg
  apply Finset.sum_congr rfl; intro s hs; change w s * f (p (Function.update a v s)) (Function.update a v s) = _; rw [h]
lemma int_param {P : Type} (l : List V) (p : (V→S)→P) (f : P→Fun S V)
    (h : ∀ v∈l,∀ a s,p (Function.update a v s)=p a) :
    integrate w l (fun a=>f (p a) a)=fun a=>integrate w l (f (p a)) a := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    simp only [integrate,avg_param w v p f (h v (by simp))]
    exact ih (fun q=>avg w v (f q)) (fun t ht=>h t (by simp [ht]))

end
end MS
