import Conditional
namespace DK
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical
lemma cell_rate (p : Params) (S : Set ℤ) (x : ℤ) :
 (cell p).real {c:Cell|accepts S x c}=rate p S x := by
 rw [← P_one_cell p 0 x _ (cell_exists_meas _)]
 exact step_site p S x 0
lemma cell_test (p : Params) (S : Set ℤ) (x : ℤ) (b : Bool) :
 (cell p).real {c:Cell|decide (accepts S x c)=b} =
 if b then rate p S x else 1-rate p S x := by
 cases b
 · rw [show ({c:Cell|decide (accepts S x c)=false}) = {c:Cell|accepts S x c}ᶜ by ext c; simp]
   have H := measureReal_compl (μ:=cell p) (cell_exists_meas {c:Cell|accepts S x c})
   rw [H,show (cell p).real univ=1 by simp,cell_rate]
   rfl
 · rw [show ({c:Cell|decide (accepts S x c)=true}) = {c:Cell|accepts S x c} by ext c; simp,cell_rate]
   rfl
lemma conditional_pattern (p : Params) (t : ℕ) (A : Set Omega) (S : Set ℤ)
 (ha : MeasurableSet A) (hp : depends (range t) (fun ω=>decide (ω∈A)))
 (hs : ∀ ω∈A,back (env ω) (keep ω) 0 {0} t=S)
 (J : Finset ℤ) (b : ℤ→Bool) :
 P p (A ∩ {ω | ∀ x∈J,decide (x∈back (env ω) (keep ω) 0 {0} (t+1))=b x}) =
 P p A * ∏ x∈J, (if b x then rate p S x else 1-rate p S x) := by
 let E : ℤ→Set Cell := fun x=>{c|decide (accepts S x c)=b x}
 let U : Set Rows := ⋂ x∈J, (fun r : Rows=>r x) ⁻¹' E x
 have hu : MeasurableSet U := by
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx => (measurable_pi_apply x) (cell_exists_meas _)
 have eq : A ∩ {ω | ∀ x∈J,decide (x∈back (env ω) (keep ω) 0 {0} (t+1))=b x} =
      A ∩ ((fun ω : Omega=>ω t) ⁻¹' U) := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_preimage,U,Set.mem_iInter]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨h,?_⟩
      intro x hx
      specialize h' x hx
      have hh : x∈back (env ω) (keep ω) 0 {0} (t+1) ↔ accepts S x (ω t x) := by
         rw [back,hs ω h,Nat.zero_add]; rfl
      exact (decide_eq_decide.mpr hh).symm.trans h'
    · rintro ⟨h,h'⟩
      refine ⟨h,?_⟩
      intro x hx
      have hh : x∈back (env ω) (keep ω) 0 {0} (t+1) ↔ accepts S x (ω t x) := by
         rw [back,hs ω h,Nat.zero_add]; rfl
      exact (decide_eq_decide.mpr hh).trans (h' x hx)
 rw [eq,past_row p t A ha hp U hu]
 congr 1
 have hprod := (iid_sites p).meas_biInter (S:=J) (s:=fun x=> (fun r : Rows=>r x) ⁻¹' E x) (fun x _=>⟨E x,cell_exists_meas _,rfl⟩)
 change (rows p) U = ∏ x∈J, (rows p) ((fun r : Rows=>r x) ⁻¹' E x) at hprod
 simp only [measureReal_def]
 rw [hprod,ENNReal.toReal_prod]
 apply prod_congr rfl; intro x hx
 have h := Measure.map_apply (μ:=rows p) (show Measurable (fun r : Rows=>r x) from measurable_pi_apply x) (cell_exists_meas (E x))
 rw [cell_map p x] at h
 rw [← h,← measureReal_def]
 exact cell_test p S x (b x)
end DK
