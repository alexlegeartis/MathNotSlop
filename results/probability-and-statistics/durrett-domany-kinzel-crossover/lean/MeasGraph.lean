import Events
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
namespace DK
open MeasureTheory Set
open scoped Classical
instance : MeasurableSpace (Finset ℤ) := ⊤
instance : MeasurableSingletonClass (Finset ℤ) := ⟨fun _ => trivial⟩
lemma read_meas (s : ℕ) (X : Omega→ℤ) (hX : Measurable X) :
 Measurable (fun ω : Omega => ω s (X ω)) := by
 apply measurable_to_countable'
 intro c
 rw [show (fun ω : Omega => ω s (X ω)) ⁻¹' {c}
    = ⋃ x:ℤ, X ⁻¹' {x} ∩ (fun ω : Omega=>ω s x) ⁻¹' {c} by ext ω; simp]
 exact MeasurableSet.iUnion fun x => (hX (measurableSet_singleton x)).inter
   ((by fun_prop : Measurable (fun ω : Omega=>ω s x)) (measurableSet_singleton c))
lemma lo_meas (s t : ℕ) (x : ℤ) : Measurable (fun ω : Omega => low (env ω) s x t) := by
 induction t with
 | zero => exact measurable_const
 | succ t ih =>
   simp only [low,loStep,go,env]
   apply ih.add
   exact (measurable_of_countable (fun z : Cell => if z.1 == Env.right then (1:ℤ) else 0)).comp (read_meas (s+t) _ ih)
lemma hi_meas (s t : ℕ) (x : ℤ) : Measurable (fun ω : Omega => high (env ω) s x t) := by
 induction t with
 | zero => exact measurable_const
 | succ t ih =>
   simp only [high,hiStep,go,env]
   apply ih.add
   exact (measurable_of_countable (fun z : Cell => if !(z.1 == Env.left) then (1:ℤ) else 0)).comp (read_meas (s+t) _ ih)
lemma lo_dep (s t : ℕ) (x : ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω : Omega => low (env ω) s x t) := by
 induction t with
 | zero => intro ω ψ h; rfl
 | succ t ih =>
   intro ω ψ h
   have hh := ih ω ψ (fun i hi=>h i (by simp only [Finset.mem_Ico] at hi ⊢; omega))
   simp only [low,hh,loStep,env]
   rw [h (s+t) (by simp)]
lemma hi_dep (s t : ℕ) (x : ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω : Omega => high (env ω) s x t) := by
 induction t with
 | zero => intro ω ψ h; rfl
 | succ t ih =>
   intro ω ψ h
   have hh := ih ω ψ (fun i hi=>h i (by simp only [Finset.mem_Ico] at hi ⊢; omega))
   simp only [high,hh,hiStep,env]
   rw [h (s+t) (by simp)]
lemma run_mem_meas (s t : ℕ) (S : Set ℤ) (y : ℤ) :
 MeasurableSet {ω : Omega | y∈run (env ω) (keep ω) s S t} := by
 induction t generalizing y with
 | zero => by_cases h : y∈S <;> simp [run,h]
 | succ t ih =>
   rw [show {ω : Omega | y∈run (env ω) (keep ω) s S (t+1)}
    = ⋃ x:ℤ, ⋃ b:Bool, {ω : Omega|x∈run (env ω) (keep ω) s S t} ∩
       (fun ω : Omega => ω (s+t) x) ⁻¹' {c:Cell | c.2=true ∧ allow c.1 b ∧ y=go x b} by ext ω; simp [run,reach,env,keep]]
   exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun b =>
    (ih x).inter ((by fun_prop : Measurable (fun ω : Omega=> ω (s+t) x))
      MeasurableSet.of_discrete)
lemma run_dep (s t : ℕ) (S : Set ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω : Omega => run (env ω) (keep ω) s S t) := by
 induction t with
 | zero => intro ω ψ h; rfl
 | succ t ih =>
   intro ω ψ h
   have hh := ih ω ψ (fun i hi=>h i (by simp only [Finset.mem_Ico] at hi ⊢; omega))
   simp only [run,hh,reach,env,keep]
   rw [h (s+t) (by simp)]
noncomputable def fRun (ω : Omega) (s t : ℕ) (S : Finset ℤ) : Finset ℤ :=
 (run_finite (env ω) (keep ω) s t S.finite_toSet).toFinset
@[simp] lemma mem_fRun (ω : Omega) (s t : ℕ) (S : Finset ℤ) (y : ℤ) :
 y∈fRun ω s t S ↔ y∈run (env ω) (keep ω) s S t := Set.Finite.mem_toFinset _
lemma fRun_meas (s t : ℕ) (S : Finset ℤ) : Measurable (fun ω=>fRun ω s t S) := by
 apply measurable_to_countable'
 intro F
 rw [show (fun ω=>fRun ω s t S) ⁻¹' {F} = ⋂ y:ℤ,
    if y∈F then {ω:Omega|y∈run (env ω) (keep ω) s S t}
    else {ω:Omega|y∈run (env ω) (keep ω) s S t}ᶜ by
      ext ω; simp only [mem_preimage,mem_singleton_iff,mem_iInter]
      constructor
      · intro h y; rw [← h]; by_cases hy : y∈fRun ω s t S <;> simp [hy,← mem_fRun]
      · intro h; ext y; specialize h y; by_cases hy:y∈F <;> simp [hy,← mem_fRun] at h ⊢ <;> exact h]
 exact MeasurableSet.iInter fun y => by split <;> [exact run_mem_meas _ _ _ _;exact (run_mem_meas _ _ _ _).compl]
lemma fRun_dep (s t : ℕ) (S : Finset ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω=>fRun ω s t S) := by
 intro ω ψ h
 have E := run_dep s t (S:Set ℤ) ω ψ h
 ext y; simp [E]
lemma survives_meas (s t : ℕ) (S : Set ℤ) :
 MeasurableSet {ω : Omega | (run (env ω) (keep ω) s S t).Nonempty} := by
 rw [show {ω : Omega | (run (env ω) (keep ω) s S t).Nonempty}
   = ⋃ y:ℤ, {ω : Omega | y∈run (env ω) (keep ω) s S t} by ext ω; simp [Set.Nonempty]]
 exact MeasurableSet.iUnion (run_mem_meas s t S)
lemma survives_dep (s t : ℕ) (S : Set ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω=>decide ((run (env ω) (keep ω) s S t).Nonempty)) := by
 classical
 intro ω ψ h; change decide ((run (env ω) (keep ω) s S t).Nonempty) = decide ((run (env ψ) (keep ψ) s S t).Nonempty); have e := run_dep s t S ω ψ h; change run (env ω) (keep ω) s S t = run (env ψ) (keep ψ) s S t at e; rw [e]
lemma space_shift (ω : Omega) (s t : ℕ) (S : Set ℤ) (x : ℤ) :
 run (env ω) (keep ω) s ((fun z=>x+z) '' S) t =
 (fun z=>x+z) '' run (env (fun n k=>ω (s+n) (x+k))) (keep (fun n k=>ω (s+n) (x+k))) 0 S t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   ext y
   simp only [run,ih,reach,mem_setOf_eq,mem_image,env,keep,Nat.zero_add]
   constructor
   · rintro ⟨_,⟨z,hz,rfl⟩,b,hk,ha,rfl⟩
     refine ⟨go z b,⟨z,hz,b,hk,ha,rfl⟩,?_⟩
     unfold go; omega
   · rintro ⟨_,⟨z,hz,b,hk,ha,rfl⟩,rfl⟩
     exact ⟨x+z,⟨z,hz,rfl⟩,b,hk,ha,by unfold go; omega⟩
lemma single_shift (p : Params) (s t : ℕ) (x : ℤ) :
 P p {ω | (run (env ω) (keep ω) s {x} t).Nonempty} =
 P p {ω | (run (env ω) (keep ω) 0 {0} t).Nonempty} := by
 rw [← P_shift p s x _ (survives_meas 0 t {0})]
 congr 1; ext ω
 simp only [mem_setOf_eq,mem_preimage]
 rw [show ({x}:Set ℤ)=(fun z=>x+z) '' ({0}:Set ℤ) by simp]
 rw [space_shift]
 exact Set.image_nonempty
end DK
