import PutnamDynamics
import Mathlib.Algebra.BigOperators.Fin
open Finset Set
noncomputable section
namespace Stevic
namespace Putnam

theorem rawFin_truncate {h : ℕ} (A : ℝ) (p q : Fin (h+1)) (u : Fin (h+2)→ℝ) :
    rawFin A false p.castSucc q.castSucc u =
      rawFin A true p q (fun i=>u i.castSucc) := by
  rw [rawFin_if,rawFin_if,Fin.sum_univ_castSucc]
  simp [Fin.castSucc_inj,Fin.castSucc_ne_last]

theorem step_truncate {h : ℕ} (A : ℝ) (p q r s : Fin (h+1)) (u : Fin (h+2)→ℝ) :
    (fun i : Fin (h+1)=> step A false p.castSucc q.castSucc r.castSucc s.castSucc u i.castSucc) =
      step A true p q r s (fun i=>u i.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [step,rawFin_truncate]
  · simp [step,Fin.castSucc_succ,←Fin.succ_castSucc]

theorem states_truncate {h : ℕ} (A : ℝ) (p q r s : Fin (h+1)) (u : Fin (h+2)→ℝ) (n : ℕ) :
    (fun i : Fin (h+1)=>states A false p.castSucc q.castSucc r.castSucc s.castSucc u n i.castSucc) =
      states A true p q r s (fun i=>u i.castSucc) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [states]
    rw [step_truncate,ih]

theorem states_ne_one_all {K : Type*} [Field K] [Algebra K ℝ] {k : ℕ}
    (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Fin (k+2)} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Fin (k+2)))≠{r,s})
    {u : Fin (k+2)→ℝ} (hpos : ∀ i,0<u i) (hAI : AlgebraicIndependent K u) :
    ∀ n i,states (algebraMap K ℝ A) b p q r s u n i≠1 := by
  by_cases heff : b=true ∨ p=Fin.last (k+1) ∨ q=Fin.last (k+1) ∨ r=Fin.last (k+1) ∨ s=Fin.last (k+1)
  · exact fun n i=>AI_ne_one (states_AI A hA b hpq hrs hne heff hpos hAI n) i
  · push_neg at heff
    obtain ⟨hb,hp,hq,hr,hs⟩ := heff
    have B : b=false := by cases b <;> simp_all
    subst b
    let p' : Fin (k+1) := p.castLT (Fin.val_lt_last hp)
    let q' : Fin (k+1) := q.castLT (Fin.val_lt_last hq)
    let r' : Fin (k+1) := r.castLT (Fin.val_lt_last hr)
    let s' : Fin (k+1) := s.castLT (Fin.val_lt_last hs)
    have ep : p'.castSucc=p := by ext; rfl
    have eq : q'.castSucc=q := by ext; rfl
    have er : r'.castSucc=r := by ext; rfl
    have es : s'.castSucc=s := by ext; rfl
    have hpq' : p'≠q' := by intro e; exact hpq (by rw [←ep,←eq,e])
    have hrs' : r'≠s' := by intro e; exact hrs (by rw [←er,←es,e])
    have hne' : ({p',q'}:Finset (Fin (k+1)))≠{r',s'} := by
      intro e
      apply hne
      have H := congrArg (Finset.image (@Fin.castSucc (k+1))) e
      simpa [ep,eq,er,es] using H
    have hu' := hAI.comp Fin.castSucc (Fin.castSucc_injective (k+1))
    have hsm := states_AI A hA true hpq' hrs' hne' (Or.inl rfl) (fun i=>hpos i.castSucc) hu'
    have hprefix (n : ℕ) (i : Fin (k+1)) : states (algebraMap K ℝ A) false p q r s u n i.castSucc≠1 := by
      have H := congrFun (states_truncate (algebraMap K ℝ A) p' q' r' s' u n) i
      rw [ep,eq,er,es] at H
      rw [H]
      exact AI_ne_one (hsm n) i
    intro n i
    refine Fin.lastCases ?_ (fun j=>hprefix n j) i
    cases n with
    | zero => exact AI_ne_one hAI _
    | succ n =>
      change step (algebraMap K ℝ A) false p q r s (states (algebraMap K ℝ A) false p q r s u n) (Fin.last (k+1)) ≠ 1
      rw [←Fin.succ_last]
      exact hprefix n (Fin.last k)

theorem ordered_pairs_distinct {k : ℕ} {p q r s : Fin (k+2)}
    (hpq : p<q) (hrs : r<s) (h : r.val+s.val<p.val+q.val) :
    ({p,q}:Finset (Fin (k+2)))≠{r,s} := by
  intro e
  have H1 : p=r ∨ p=s := by
    have H : p∈({r,s}:Finset (Fin (k+2))) := by rw [←e]; simp
    simpa using H
  have H2 : q=r ∨ q=s := by
    have H : q∈({r,s}:Finset (Fin (k+2))) := by rw [←e]; simp
    simpa using H
  rcases H1 with hp|hp <;> rcases H2 with hq|hq <;> subst_vars <;> omega

end Putnam
end Stevic
