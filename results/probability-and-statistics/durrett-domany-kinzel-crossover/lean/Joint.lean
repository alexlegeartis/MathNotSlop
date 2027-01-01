import Count
namespace DK
open Set MeasureTheory Finset
open scoped Classical
lemma fiber_mass {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
 (p : Params) (X : Omega→α) (S : Finset α) (hX : Measurable X) (hS : ∀ ω,X ω∈S)
 (f : α→β) (b : β) :
 (∑ a∈S.filter (fun a=>f a=b), P p {ω|X ω=a}) = P p {ω|f (X ω)=b} := by
 have H := sum_measureReal_preimage_singleton (μ:=law p) (S.filter (fun a=>f a=b))
   (fun a _=>hX (measurableSet_singleton a))
 have eq : X ⁻¹' (↑(S.filter (fun a=>f a=b)):Set α) = {ω|f (X ω)=b} := by
   ext ω; simp [hS]
 rw [eq] at H
 exact H
lemma joint_push {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
 (p : Params) (X : Omega→α) (S : Finset α) (hX : Measurable X) (hS : ∀ ω,X ω∈S)
 (f : α→β) (B : Finset β) (hB : ∀ a∈S,f a∈B) (g : β→ℝ) :
 (∑ a∈S,P p {ω| X ω=a}*g (f a)) = ∑ b∈B,P p {ω|f (X ω)=b}*g b := by
 calc
   _ = ∑ a∈S, ∑ b∈B, if f a=b then P p {ω|X ω=a}*g b else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [sum_ite_eq,if_pos (hB a ha)]
   _ = ∑ b∈B, ∑ a∈S, if f a=b then P p {ω|X ω=a}*g b else 0 := sum_comm
   _ = _ := by
      apply sum_congr rfl; intro b hb
      rw [← sum_filter,← sum_mul,fiber_mass p X S hX hS f b]
end DK
