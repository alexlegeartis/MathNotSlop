import Pattern
namespace DK
open Set MeasureTheory Finset
open scoped Classical
noncomputable def parents (S : Finset ℤ) := S ∪ S.map (translate (-1))
lemma pred_parent (A : Medium) (K : Keep) (s : ℕ) (S : Finset ℤ) :
 pred A K s (S:Set ℤ) ⊆ (parents S:Set ℤ) := by
 intro x hx
 obtain ⟨hk,b,ha,hb⟩ := hx
 change go x b∈(S:Set ℤ) at hb
 cases b
 · exact Finset.mem_union.mpr (Or.inl (by simpa [go] using hb))
 · apply Finset.mem_union.mpr; right
   exact Finset.mem_map.mpr ⟨x+1,by simpa [go] using hb,by simp <;> ring⟩
lemma pred_finite (A : Medium) (K : Keep) (s : ℕ) {S : Set ℤ} (h : S.Finite) :
 (pred A K s S).Finite := by
 rw [← h.coe_toFinset]
 exact (parents h.toFinset).finite_toSet.subset (pred_parent A K s h.toFinset)
lemma back_finite (A : Medium) (K : Keep) (s t : ℕ) {S : Set ℤ} (h : S.Finite) :
 (back A K s S t).Finite := by
 induction t with
 | zero => exact h
 | succ t ih => exact pred_finite _ _ _ ih
noncomputable def trace (ω : Omega) (t : ℕ) : Finset ℤ :=
 (back_finite (env ω) (keep ω) 0 t (Set.finite_singleton 0)).toFinset
@[simp] lemma trace_mem (ω : Omega) (t : ℕ) (x : ℤ) :
 x∈trace ω t ↔ x∈back (env ω) (keep ω) 0 {0} t := Set.Finite.mem_toFinset _
lemma trace_set (ω : Omega) (t : ℕ) :
 (trace ω t:Set ℤ)=back (env ω) (keep ω) 0 {0} t := by ext x; exact trace_mem ω t x
lemma back_mem_meas (s t : ℕ) (S : Set ℤ) (x : ℤ) :
 MeasurableSet {ω : Omega | x∈back (env ω) (keep ω) s S t} := by
 induction t generalizing x with
 | zero => by_cases h : x∈S <;> simp [back,h]
 | succ t ih =>
   rw [show {ω : Omega | x∈back (env ω) (keep ω) s S (t+1)} =
    ⋃ b:Bool, ((fun ω : Omega=>ω (s+t) x) ⁻¹' {c:Cell|c.2=true ∧ allow c.1 b}) ∩
                 {ω | go x b∈back (env ω) (keep ω) s S t} by
             ext ω; simp [back,pred,env,keep]; aesop]
   exact MeasurableSet.iUnion fun b =>
    ((by fun_prop : Measurable (fun ω : Omega=>ω (s+t) x)) (cell_exists_meas _)).inter (ih _)
lemma back_dep2 (s t : ℕ) (S : Set ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω : Omega=>back (env ω) (keep ω) s S t) := by
 induction t with
 | zero => intro ω ψ h; rfl
 | succ t ih =>
   intro ω ψ h
   have hh := ih ω ψ (fun i hi=>h i (by simp only [Finset.mem_Ico] at hi ⊢; omega))
   change back (env ω) (keep ω) s S t=back (env ψ) (keep ψ) s S t at hh
   simp only [back,hh,pred,env,keep]
   rw [h (s+t) (by simp)]
lemma trace_meas (t : ℕ) : Measurable (fun ω=>trace ω t) := by
 apply measurable_to_countable'
 intro F
 rw [show (fun ω=>trace ω t) ⁻¹' {F} = ⋂ y:ℤ,
    if y∈F then {ω:Omega|y∈back (env ω) (keep ω) 0 {0} t}
    else {ω:Omega|y∈back (env ω) (keep ω) 0 {0} t}ᶜ by
      ext ω; simp only [Set.mem_preimage,mem_singleton_iff,mem_iInter]
      constructor
      · intro h y; rw [← h]; by_cases hy : y∈trace ω t <;> simp [hy,← trace_mem]
      · intro h; ext y; specialize h y; by_cases hy:y∈F <;> simp [hy,← trace_mem] at h ⊢ <;> exact h]
 exact MeasurableSet.iInter fun y => by split <;> [exact back_mem_meas _ _ _ _;exact (back_mem_meas _ _ _ _).compl]
lemma trace_dep (t : ℕ) :
 depends (range t) (fun ω=>trace ω t) := by
 intro ω ψ h
 have e := back_dep2 0 t ({0}:Set ℤ) ω ψ (by simpa using h)
 change back (env ω) (keep ω) 0 {0} t=back (env ψ) (keep ψ) 0 {0} t at e
 ext x; simp [e]
lemma trace_init (ω : Omega) : trace ω 0={0} := by ext x; simp [trace_mem,back]
noncomputable def sr (p q : ℝ) (S : Finset ℤ) (x : ℤ) : ℝ :=
 if x∈S ∧ x+1∈S then q else if x∈S ∨ x+1∈S then p else 0
noncomputable def transKernel (p q : ℝ) (S F : Finset ℤ) : ℝ :=
 if F⊆parents S then ∏ x∈parents S, if x∈F then sr p q S x else 1-sr p q S x else 0
lemma same_rate (p : Params) (S : Finset ℤ) (x : ℤ) :
 rate p (S:Set ℤ) x=sr ((1-p.ε)*(1+p.d)/2) (1-p.ε) S x := by simp [rate,sr]
lemma trace_cond (p : Params) (t : ℕ) (S F : Finset ℤ) :
 P p {ω|trace ω t=S ∧ trace ω (t+1)=F}
 = P p {ω|trace ω t=S}*transKernel ((1-p.ε)*(1+p.d)/2) (1-p.ε) S F := by
 let A := {ω:Omega|trace ω t=S}
 have ha : MeasurableSet A := trace_meas t (measurableSet_singleton S)
 have hp : depends (range t) (fun ω=>@decide (ω∈A) (Classical.propDecidable _)) := by
    intro ω ψ h
    have e := trace_dep t ω ψ h
    change trace ω t=trace ψ t at e
    apply decide_eq_decide.mpr
    change trace ω t=S ↔ trace ψ t=S
    rw [e]
 have hs (ω : Omega) (h : ω∈A) : back (env ω) (keep ω) 0 {0} t=(S:Set ℤ) := by
    have e : trace ω t=S := h
    rw [← trace_set ω t,e]
 have hp' (ω : Omega) (h : ω∈A) : trace ω (t+1) ⊆ parents S := by
    intro x hx
    apply pred_parent (env ω) (keep ω) t S
    simpa [trace_mem,back,hs ω h] using hx
 by_cases hF : F⊆parents S
 · have eq : {ω|trace ω t=S ∧ trace ω (t+1)=F} =
      A ∩ {ω|∀ x∈parents S,decide (x∈back (env ω) (keep ω) 0 {0} (t+1))=decide (x∈F)} := by
     ext ω
     constructor
     · rintro ⟨h,h'⟩; refine ⟨h,?_⟩
       intro x hx
       apply decide_eq_decide.mpr
       rw [← trace_mem ω (t+1) x,h']
     · rintro ⟨h,h'⟩; refine ⟨h,?_⟩
       ext x
       by_cases hx : x∈parents S
       · simpa only [← trace_mem] using decide_eq_decide.mp (h' x hx)
       · exact iff_of_false (fun h₁=>hx (hp' ω h h₁)) (fun h₂=>hx (hF h₂))
   rw [eq,conditional_pattern p t A (S:Set ℤ) ha hp hs (parents S) (fun x=>decide (x∈F)),transKernel,if_pos hF]
   congr 1
   apply prod_congr rfl; intro x hx
   simp [same_rate]
 · have eq : {ω|trace ω t=S ∧ trace ω (t+1)=F}=∅ := by
     ext ω; simp; intro h h'; exact hF (h' ▸ hp' ω h)
   rw [eq,P_empty,transKernel,if_neg hF,mul_zero]
end DK
