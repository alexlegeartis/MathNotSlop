import CDF
namespace Joag
open MeasureTheory ProbabilityTheory
open Finset
def nb (b : Bool) : ℕ := if b then 1 else 0
def E (x : Ω) : Bool := decide (1 < 2*nb (x 2)+nb (x 1)+nb (x 3))
def F (x : Ω) : Bool := decide (2 < 2*nb (x 0)+nb (x 1)+nb (x 3))
set_option maxRecDepth 10000 in
theorem masses : mass E = 7 ∧ mass F=5 ∧ mass (fun x=>E x && F x)=3 := by decide +kernel
noncomputable section
def aE (i : Fin 4) : ℝ := if i.val=2 then 2 else if i.val=1 ∨ i.val=3 then 1 else 0
def aF (i : Fin 4) : ℝ := if i.val=0 then 2 else if i.val=1 ∨ i.val=3 then 1 else 0
lemma aE_nonneg (i : Fin 4) : 0 ≤ aE i := by unfold aE; split_ifs <;> norm_num
lemma aF_nonneg (i : Fin 4) : 0 ≤ aF i := by unfold aF; split_ifs <;> norm_num
lemma lin_E (x : Ω) : lin X aE x = 2*X 2 x+X 1 x+X 3 x := by
  norm_num [lin,aE,Fin.sum_univ_succ,Fin.val_succ] <;> rw [show Fin.succ (2:Fin 3)=(3:Fin 4) by decide] <;> ring
lemma lin_F (x : Ω) : lin X aF x = 2*X 0 x+X 1 x+X 3 x := by
  norm_num [lin,aF,Fin.sum_univ_succ,Fin.val_succ] <;> rw [show Fin.succ (2:Fin 3)=(3:Fin 4) by decide] <;> ring
lemma E_th : threshold (lin X aE) 1 = E := by
  funext x
  unfold threshold E
  rw [lin_E]
  unfold X bit nb
  cases h1:x 1 <;> cases h2:x 2 <;> cases h3:x 3 <;> norm_num [h1,h2,h3]
lemma F_th : threshold (lin X aF) 2 = F := by
  funext x
  unfold threshold F
  rw [lin_F]
  unfold X bit nb
  cases h0:x 0 <;> cases h1:x 1 <;> cases h3:x 3 <;> norm_num [h0,h1,h3]
lemma E_event : {x : Ω | 1 < lin X aE x} = {x | E x = true} := by
  rw [←threshold_event,E_th]
lemma F_event : {x : Ω | 2 < lin X aF x} = {x | F x = true} := by
  rw [←threshold_event,F_th]
lemma joint_event : {x : Ω | 1 < lin X aE x ∧ 2 < lin X aF x} =
    {x | (E x && F x) = true} := by
  rw [←event_joint]
  ext x
  change (x ∈ {x : Ω | 1 < lin X aE x} ∧ x ∈ {x : Ω | 2 < lin X aF x}) ↔ _
  rw [E_event,F_event]
  rfl
theorem exact_probabilities : P.real {x | 1 < lin X aE x}=7/11 ∧
    P.real {x | 2 < lin X aF x}=5/11 ∧
    P.real {x | 1 < lin X aE x ∧ 2 < lin X aF x}=3/11 := by
  rw [E_event,F_event,joint_event,event_prob,event_prob,event_prob,masses.1,masses.2.1,masses.2.2]
  norm_num
theorem bad_covariance : covariance (ind E) (ind F) P = -2/121 := by
  rw [actual_cov,C_ind,masses.1,masses.2.1,masses.2.2]
  norm_num
theorem not_pld : ¬ PLD P X := by
  intro h
  have H := h aE aF aE_nonneg aF_nonneg 1 2
  rw [exact_probabilities.1,exact_probabilities.2.1,exact_probabilities.2.2] at H
  norm_num at H
theorem counterexample : DPLD P X ∧ ¬ PLD P X := ⟨dpld,not_pld⟩
theorem counterexample_partition : partitionDPLD P X ∧ ¬ PLD P X :=
  ⟨(partition_iff P X).mp dpld,not_pld⟩
/-- Actual probability space, actual real-valued random variables, and
    stronger all-increasing-functions covariance plus failure of PLD. -/
theorem full_counterexample :
    ∃ (ν : Measure Ω) (Y : Fin 4 → Ω → ℝ),
      IsProbabilityMeasure ν ∧ (∀ i, Measurable (Y i)) ∧ (∀ i x, Y i x = 0 ∨ Y i x = 1) ∧
      (∀ s t : Finset (Fin 4), Disjoint s t →
        ∀ f g : Ω → ℝ, Monotone f → Monotone g → Depends s f → Depends t g →
          0 ≤ covariance f g ν) ∧ partitionDPLD ν Y ∧ ¬ PLD ν Y := by
  refine ⟨P,X,inferInstance,fun _ => measurable_all _,?_,?_,counterexample_partition⟩
  · intro i x
    unfold X bit
    cases x i <;> simp
  · intro s t h f g hf hg df dg
    exact actual_disjoint_cov h hf hg df dg
/-- The literal lower-CDF version with complementary-coordinate blocks. -/
theorem source_lower_counterexample :
    (∀ (A : Finset (Fin 4)) (a b : Fin 4 → ℝ), (∀ i, 0≤a i) → (∀ i, 0≤b i) →
      LowerPQD P (fun x => ∑ i ∈ A, a i*X i x) (fun x => ∑ i ∈ Aᶜ, b i*X i x)) ∧
    ¬ (∀ a b : Fin 4→ℝ, (∀ i, 0≤a i) → (∀ i, 0≤b i) → LowerPQD P (lin X a) (lin X b)) := by
  constructor
  · intro A a b ha hb
    exact (pqd_iff_lower _ _).mp (counterexample_partition.1 A a b ha hb)
  · intro h
    apply not_pld
    intro a b ha hb
    exact (pqd_iff_lower _ _).mpr (h a b ha hb)
end
end Joag
