import MeasGraph
namespace DK
open Set MeasureTheory
open scoped Classical
def contact (ω : Omega) (s : ℕ) (l r : ℤ) : ℕ → Prop
 | 0 => True
 | t+1 => (l≠r ∨ keep ω s l=true) ∧ contact ω (s+1) (loStep (env ω s) l) (hiStep (env ω s) r) t
lemma reach_bounds (ω : Omega) (s : ℕ) (S : Set ℤ) (l r : ℤ)
 (h : S ⊆ Icc l r) :
 reach (env ω) (keep ω) s S ⊆ Icc (loStep (env ω s) l) (hiStep (env ω s) r) := by
 simpa [run,low,high] using envelope_bounds (env ω) (keep ω) s 1 S l r h
lemma run_first (A : Medium) (K : Keep) (s t : ℕ) (S : Set ℤ) :
 run A K s S (t+1) = run A K (s+1) (reach A K s S) t := by
 rw [show t+1=1+t by omega,run_add]; simp [run]
lemma necessary_contact (ω : Omega) (s t : ℕ) (S : Set ℤ) (l r : ℤ) (h : S⊆Icc l r)
 (hs : (run (env ω) (keep ω) s S t).Nonempty) : contact ω s l r t := by
 induction t generalizing S s l r with
 | zero => trivial
 | succ t ih =>
   rw [run_first] at hs
   have hn : (reach (env ω) (keep ω) s S).Nonempty := by
     by_contra! h
     rw [h,run_empty] at hs
     exact not_nonempty_empty hs
   refine ⟨?_,ih _ _ _ _ (reach_bounds ω s S l r h) hs⟩
   by_cases e : l=r
   · right
     obtain ⟨y,z,hz,b,hk,ha,rfl⟩ := hn
     have hh := h hz
     change l≤z ∧ z≤r at hh
     have ez : z=l := by omega
     simpa [ez] using hk
   · exact Or.inl e
lemma contact_anti (ω : Omega) (s t : ℕ) (l r : ℤ) :
 contact ω s l r (t+1) → contact ω s l r t := by
 induction t generalizing s l r with
 | zero => intro _; trivial
 | succ t ih => intro h; exact ⟨h.1,ih _ _ _ h.2⟩
lemma contact_meas (s t : ℕ) (l r : ℤ) :
 MeasurableSet {ω : Omega | contact ω s l r t} := by
 induction t generalizing s l r with
 | zero => simp [contact]
 | succ t ih =>
   rw [show {ω : Omega|contact ω s l r (t+1)} =
    ⋃ l':ℤ, ⋃ r':ℤ,
      ((fun ω : Omega=>(ω s l,ω s r)) ⁻¹' {ab : Cell×Cell |
          (l≠r ∨ ab.1.2=true) ∧ go l (ab.1.1 == Env.right)=l' ∧
          go r (!(ab.2.1 == Env.left))=r'}) ∩
      {ω:Omega|contact ω (s+1) l' r' t} by
       ext ω; simp [contact,env,keep,loStep,hiStep,and_assoc]]
   exact MeasurableSet.iUnion fun l' => MeasurableSet.iUnion fun r' =>
    ((by fun_prop : Measurable (fun ω : Omega=>(ω s l,ω s r)))
      MeasurableSet.of_discrete).inter (ih _ _ _)
lemma contact_dep (s t : ℕ) (l r : ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω => decide (contact ω s l r t)) := by
 classical
 induction t generalizing s l r with
 | zero => intro ω ψ h; rfl
 | succ t ih =>
   intro ω ψ h
   have hrow := h s (by simp)
   have hnext : ∀ l' r', contact ω (s+1) l' r' t ↔ contact ψ (s+1) l' r' t := by
     intro l' r'
     have E := ih (s+1) l' r' ω ψ (fun i hi=>h i (by simp only [Finset.mem_Ico] at hi ⊢; omega))
     change decide (contact ω (s+1) l' r' t)=decide (contact ψ (s+1) l' r' t) at E
     constructor <;> intro hh
     · exact of_decide_eq_true (E ▸ decide_eq_true hh)
     · exact of_decide_eq_true (E.symm ▸ decide_eq_true hh)
   change decide (contact ω s l r (t+1))=decide (contact ψ s l r (t+1))
   apply decide_eq_decide.mpr
   simp only [contact,env,keep,loStep,hiStep,hrow,hnext]
lemma go_add (x z : ℤ) (b : Bool) : go (x+z) b = x+go z b := by unfold go; omega
lemma contact_shift (ω : Omega) (s t : ℕ) (x l r : ℤ) :
 contact ω s (x+l) (x+r) t ↔ contact (fun n k=>ω (s+n) (x+k)) 0 l r t := by
 -- use a stronger same-time spatial translation then a time shift
 have H : ∀ (ω : Omega) (s t : ℕ) (x l r : ℤ),
   contact ω s (x+l) (x+r) t ↔ contact (fun n k=>ω n (x+k)) s l r t := by
   intro ω s t; induction t generalizing s with
   | zero => intros; rfl
   | succ t ih =>
     intro x l r
     simp only [contact,keep,loStep,hiStep,env,go_add]
     rw [show (x+l≠x+r) ↔ (l≠r) by omega]
     exact and_congr_right (fun _=>ih _ _ _ _)
 have T : ∀ (ω : Omega) (s k t : ℕ) (l r : ℤ),
   contact ω (s+k) l r t ↔ contact (fun n=>ω (s+n)) k l r t := by
   intro ω s k t; induction t generalizing k with
   | zero => intros; rfl
   | succ t ih =>
     intro l r; simp only [contact,env,keep,loStep,hiStep, Nat.add_assoc]
     exact and_congr_right (fun _=>ih _ _ _)
 exact (H ω s t x l r).trans (by simpa using T (fun n k=>ω n (x+k)) s 0 t l r)
noncomputable def C (p : Params) (t j : ℕ) : ℝ :=
 P p {ω | contact ω 0 0 j t}
lemma C_nn (p : Params) (t j : ℕ) : 0 ≤ C p t j := P_nn _ _
lemma C_le_one (p : Params) (t j : ℕ) : C p t j ≤ 1 := P_le_one _ _
lemma C_zero (p : Params) (j : ℕ) : C p 0 j=1 := by simp [C,contact,P_univ]
lemma C_anti (p : Params) (j : ℕ) : Antitone (fun t=>C p t j) :=
 antitone_nat_of_succ_le fun t=>P_mono p (fun ω h=>contact_anti ω 0 t 0 j h)
lemma C_shift (p : Params) (s t : ℕ) (x : ℤ) (j : ℕ) :
 P p {ω|contact ω s x (x+(j:ℤ)) t}= C p t j := by
 rw [C,← P_shift p s x _ (contact_meas 0 t 0 j)]
 congr 1; ext ω; simpa using contact_shift ω s t x 0 j
lemma single_bound (p : Params) (t : ℕ) :
 P p {ω | (run (env ω) (keep ω) 0 {0} t).Nonempty} ≤ C p t 0 := by
 apply P_mono p
 intro ω h
 exact necessary_contact ω 0 t _ 0 0 (by simp) h
end DK
