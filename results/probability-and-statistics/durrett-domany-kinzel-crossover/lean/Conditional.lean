import OneSite
import Count
namespace DK
open Set MeasureTheory ProbabilityTheory
open scoped Classical
lemma iid_sites (p : Params) :
    iIndepFun (fun x (r : Rows) => r x) (rows p) :=
  iIndepFun_infinitePi (X := fun _ r => r) (fun _ => measurable_id)
lemma past_row (p : Params) (t : ℕ) (A : Set Omega)
    (ha : MeasurableSet A) (hp : depends (Finset.range t) (fun ω=>decide (ω∈A)))
    (U : Set Rows) (hu : MeasurableSet U) :
    P p (A ∩ ((fun ω : Omega => ω t) ⁻¹' U)) = P p A * (rows p).real U := by
  have hm : MeasurableSet ((fun ω : Omega => ω t) ⁻¹' U) := measurable_pi_apply t hu
  rw [independent_events p t 1 A _ ha hm hp,P_one_row p t U hu]
  intro ω ψ h
  simp only [mem_preimage,h t (by simp)]
lemma conditional_site (p : Params) (t : ℕ) (x : ℤ) (A : Set Omega) (S : Set ℤ)
    (ha : MeasurableSet A) (hp : depends (Finset.range t) (fun ω=>decide (ω∈A)))
    (hs : ∀ ω ∈ A, back (env ω) (keep ω) 0 {0} t = S) :
    P p (A ∩ {ω | x ∈ back (env ω) (keep ω) 0 {0} (t+1)}) =
       P p A * rate p S x := by
  let B := {ω : Omega | x ∈ pred (env ω) (keep ω) t S}
  have hb : MeasurableSet B :=
    (show Measurable (fun ω : Omega => ω t x) by fun_prop)
      (cell_exists_meas {c : Cell | accepts S x c})
  have hd : depends (Finset.Ico t (t+1)) (fun ω=>decide (ω∈B)) := by
    intro ω ψ h
    change decide (accepts S x (ω t x)) = decide (accepts S x (ψ t x))
    rw [h t (by simp)]
  have eq : A ∩ {ω | x ∈ back (env ω) (keep ω) 0 {0} (t+1)} = A ∩ B := by
    ext ω
    by_cases h : ω ∈ A
    · simp [h,back,hs ω h,B]
    · simp [h]
  rw [eq,independent_events p t 1 A B ha hb hp hd]
  exact congrArg (fun z => P p A * z) (step_site p S x t)
end DK
