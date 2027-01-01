import PutnamAlg
open Finset Set
noncomputable section
namespace Stevic
namespace Putnam

def rawFin {h : ℕ} (A : ℝ) (b : Bool) (p q : Fin (h+1)) (u : Fin (h+1)→ℝ) :=
  raw A b (finSuccEquivLast p) (finSuccEquivLast q) (u ∘ finSuccEquivLast.symm)

theorem rawFin_if {h : ℕ} (A : ℝ) (b : Bool) (p q : Fin (h+1)) (u : Fin (h+1)→ℝ) :
    rawFin A b p q u =
      A+(∑ i : Fin (h+1), if (b=true ∨ i≠Fin.last h) ∧ i≠p ∧ i≠q then u i else 0)+u p*u q := by
  let e : Fin (h+1) ≃ Option (Fin h) := finSuccEquivLast
  unfold rawFin
  change raw A b (e p) (e q) (u ∘ e.symm)=_
  rw [raw_eq_if]
  have hsum := e.sum_comp (fun i : Option (Fin h)=>if (b=true ∨ i≠none) ∧ i≠e p ∧ i≠e q then (u ∘ e.symm) i else 0)
  rw [←hsum]
  have he : e (Fin.last h)=none := by simp [e]
  have hne (i j : Fin (h+1)) : e i≠e j ↔ i≠j := e.injective.ne_iff
  simp only [Function.comp_apply,Equiv.symm_apply_apply,←he,hne]

def finBase (h : ℕ) (b : Bool) : Finset (Fin (h+1)) := if b then univ else univ.erase (Fin.last h)

theorem rawFin_source {h : ℕ} (A : ℝ) (b : Bool) (p q : Fin (h+1)) (u : Fin (h+1)→ℝ) :
    rawFin A b p q u=A+(∑ i∈((finBase h b).erase p).erase q,u i)+u p*u q := by
  rw [rawFin_if,←sum_filter]
  have E : (univ.filter fun i : Fin (h+1)=> (b=true ∨ i≠Fin.last h) ∧ i≠p ∧ i≠q)=((finBase h b).erase p).erase q := by
    ext i
    cases b <;> simp [finBase,and_left_comm,and_comm,and_assoc]
  rw [E]

theorem rawFin_pos {h : ℕ} {A : ℝ} (hA : 0≤A) (b : Bool) (p q : Fin (h+1))
    (u : Fin (h+1)→ℝ) (hu : ∀ i,0<u i) :
    0<rawFin A b p q u := raw_pos hA b _ _ _ (fun i=>hu _)

def step {h : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (h+1)) (u : Fin (h+1)→ℝ) : Fin (h+1)→ℝ :=
  Fin.cons (rawFin A b p q u/rawFin A b r s u) (fun i : Fin h=>u i.castSucc)

theorem step_pos {h : ℕ} {A : ℝ} (hA : 0≤A) (b : Bool) (p q r s : Fin (h+1))
    {u : Fin (h+1)→ℝ} (hu : ∀ i,0<u i) : ∀ i,0<step A b p q r s u i := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact div_pos (rawFin_pos hA b p q u hu) (rawFin_pos hA b r s u hu)
  · exact hu _

theorem step_AI {K : Type*} [Field K] [Algebra K ℝ] {h : ℕ}
    (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Fin (h+1)} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Fin (h+1)))≠{r,s})
    (heff : b=true ∨ p=Fin.last h ∨ q=Fin.last h ∨ r=Fin.last h ∨ s=Fin.last h)
    {u : Fin (h+1)→ℝ} (hpos : ∀ i,0<u i) (hAI : AlgebraicIndependent K u) :
    AlgebraicIndependent K (step (algebraMap K ℝ A) b p q r s u) := by
  let e : Fin (h+1) ≃ Option (Fin h) := finSuccEquivLast
  have he (i : Fin (h+1)) : e i=none ↔ i=Fin.last h := by
    rw [←show e (Fin.last h)=none by simp [e],Equiv.apply_eq_iff_eq]
  have hv : u ∘ e.symm = fun i : Option (Fin h)=>i.elim (u (Fin.last h)) (fun j=>u j.castSucc) := by
    funext i
    cases i <;> simp [e,Function.comp_def]
  have hAI' := hAI.comp e.symm e.symm.injective
  rw [hv] at hAI'
  have hn : ({e p,e q}:Finset (Option (Fin h)))≠{e r,e s} := by
    intro eq
    apply hne
    ext x
    have H := congrArg (fun t : Finset (Option (Fin h))=> e x∈t) eq
    simpa using H
  have hf : b=true ∨ e p=none ∨ e q=none ∨ e r=none ∨ e s=none := by
    simpa only [he] using heff
  have hs := replacement_AI A hA b (e.injective.ne hpq) (e.injective.ne hrs) hn hf
      (hpos:=fun i=>by rw [←congrFun hv i]; exact hpos _) hAI'
  have H := hs.comp (finSuccEquiv h) (finSuccEquiv h).injective
  -- actual equality of families
  convert H using 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [step,rawFin,updateValue,e,←hv]
  · simp [step,Function.comp_def]

def states {h : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (h+1)) (u : Fin (h+1)→ℝ) :
    ℕ→Fin (h+1)→ℝ
  | 0 => u
  | n+1 => step A b p q r s (states A b p q r s u n)

theorem states_pos {h : ℕ} {A : ℝ} (hA : 0≤A) (b : Bool) (p q r s : Fin (h+1))
    {u : Fin (h+1)→ℝ} (hu : ∀ i,0<u i) :
    ∀ n i,0<states A b p q r s u n i := by
  intro n
  induction n with
  | zero => exact hu
  | succ n ih => exact step_pos hA b p q r s ih

theorem states_AI {K : Type*} [Field K] [Algebra K ℝ] {h : ℕ}
    (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Fin (h+1)} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Fin (h+1)))≠{r,s})
    (heff : b=true ∨ p=Fin.last h ∨ q=Fin.last h ∨ r=Fin.last h ∨ s=Fin.last h)
    {u : Fin (h+1)→ℝ} (hpos : ∀ i,0<u i) (hAI : AlgebraicIndependent K u) :
    ∀ n, AlgebraicIndependent K (states (algebraMap K ℝ A) b p q r s u n) := by
  intro n
  induction n with
  | zero => exact hAI
  | succ n ih => exact step_AI A hA b hpq hrs hne heff (states_pos hA b p q r s hpos n) ih

def series {h : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (h+1)) (u : Fin (h+1)→ℝ) (m : ℕ) :=
  if hm : m<h then u ⟨h-m,by omega⟩ else states A b p q r s u (m-h) 0

theorem states_coord {h : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (h+1)) (u : Fin (h+1)→ℝ)
    (n : ℕ) (i : Fin (h+1)) :
    states A b p q r s u n i=series A b p q r s u (h+n-i.val) := by
  induction n generalizing i with
  | zero =>
    unfold states series
    by_cases hi : i.val=0
    · have hnot : ¬ h+0-i.val<h := by omega
      rw [dif_neg hnot]
      have hzero : h+0-i.val-h=0 := by omega
      rw [hzero]
      congr
      ext
      exact hi
    · have hlt : h+0-i.val<h := by omega
      rw [dif_pos hlt]
      congr
      apply Fin.ext
      change i.val = h-(h+0-i.val)
      have hi' := i.isLt
      omega
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.val_zero,Nat.sub_zero,series,dif_neg (by omega),show h+(n+1)-h=n+1 by omega]
    · change states A b p q r s u n j.castSucc = _
      rw [ih]
      congr 1
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega

theorem series_rec {h : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (h+1)) (u : Fin (h+1)→ℝ) (n : ℕ) :
    series A b p q r s u (h+n+1) =
      rawFin A b p q (fun i=>series A b p q r s u (h+n-i.val)) /
      rawFin A b r s (fun i=>series A b p q r s u (h+n-i.val)) := by
  have hs : (fun i : Fin (h+1)=>series A b p q r s u (h+n-i.val))=states A b p q r s u n := by
    funext i
    exact (states_coord A b p q r s u n i).symm
  rw [hs,show h+n+1=h+(n+1)-(0:Fin (h+1)).val by simp [add_assoc],
    ←states_coord]
  rfl

theorem series_all {h : ℕ} {A : ℝ} (hA : 0≤A) (b : Bool) (p q r s : Fin (h+1))
    {u : Fin (h+1)→ℝ} (hu : ∀ i,0<u i)
    (hno : ∀ n i, states A b p q r s u n i≠1) :
    ∀ m, 0<series A b p q r s u m ∧ series A b p q r s u m≠1 := by
  intro m
  unfold series
  split
  · exact ⟨hu _,hno 0 _⟩
  · exact ⟨states_pos hA b p q r s hu _ _,hno _ _⟩

end Putnam
end Stevic
