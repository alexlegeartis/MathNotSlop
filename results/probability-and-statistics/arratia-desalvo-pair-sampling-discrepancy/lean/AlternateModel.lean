import Weights
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

abbrev Omega := ℕ → ℕ
abbrev SamplingLaw := Measure Omega
-- The exact independent sequence of colors, with left draws at even
-- indices and right draws at odd indices (zero-based indexing).
def atoms (I:Finset ℕ) (f:ℕ→ℕ) : Set Omega := {ω|∀ i∈I,ω i=f i}
def IID (p:Dist) (P:SamplingLaw) : Prop := P univ=1 ∧ ∀ I:Finset ℕ,∀ f:ℕ→ℕ,
    P.real (atoms I f)=∏ i∈I,p.p (f i)
def matchAt (ω:Omega) (k:ℕ) : Prop := ∃ j<k, j%2≠k%2 ∧ ω j=ω k
def firstAlt (B:Set ℕ) : Set Omega := {ω|∃ k,matchAt ω k ∧ (∀ j<k,¬matchAt ω j) ∧ ω k∈B}
def AltSpec (p y:Dist) (P:SamplingLaw) : Prop := IID p P ∧ ∀ B:Set ℕ,mass y.p B=P.real (firstAlt B)
-- Exact original alternating model, not Poissonized alternation. Existence
-- is the standard countable iid product; actual winner is first match in
-- deterministic left/right order (Arratia--DeSalvo v2 p.18 definition).
def AlternatePrior : Prop := ∀ p:Dist,∃ P:SamplingLaw,∃ y:Dist,AltSpec p y P

def edgeEvent (B:Set ℕ) (i j:ℕ) : Set Omega := {ω|ω (2*i)=ω (2*j+1) ∧ ω (2*i)∈B}
def blockEvent (B:Set ℕ) (m:ℕ) : Set Omega := {ω|∃ i<m,∃ j<m,ω∈edgeEvent B i j}
lemma coordinate_meas (i:ℕ) : Measurable (fun ω:Omega=>ω i) := measurable_pi_apply i
lemma edge_meas (B:Set ℕ) (i j:ℕ) : MeasurableSet (edgeEvent B i j) := by
  exact (measurableSet_eq_fun (coordinate_meas _) (coordinate_meas _)).inter (coordinate_meas _ (MeasurableSet.of_discrete))
lemma block_meas (B:Set ℕ) (m:ℕ) : MeasurableSet (blockEvent B m) := by
  have he : blockEvent B m=⋃ i:Fin m,⋃ j:Fin m,edgeEvent B i.val j.val:=by
    ext ω; simp only [blockEvent,mem_setOf_eq,mem_iUnion]
    exact ⟨fun ⟨i,hi,j,hj,H⟩=>⟨⟨i,hi⟩,⟨j,hj⟩,H⟩,fun ⟨i,j,H⟩=>⟨i,i.isLt,j,j.isLt,H⟩⟩
  rw [he]; exact MeasurableSet.iUnion (fun i=>MeasurableSet.iUnion (fun j=>edge_meas _ _ _))
lemma match_meas (k:ℕ) : MeasurableSet {ω:Omega|matchAt ω k} := by
  have he : {ω:Omega|matchAt ω k}=⋃ j:Fin k,({ω:Omega|j.val%2≠k%2}∩{ω:Omega|ω j.val=ω k}):=by
    ext ω; simp only [matchAt,mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨j,hj,H⟩=>⟨⟨j,hj⟩,H⟩,fun ⟨j,H⟩=>⟨j,j.isLt,H⟩⟩
  rw [he]; apply MeasurableSet.iUnion; intro j
  refine MeasurableSet.inter ?_ (measurableSet_eq_fun (coordinate_meas _) (coordinate_meas _))
  by_cases H:j.val%2=k%2 <;> simp [H]
lemma firstAlt_meas (B:Set ℕ) : MeasurableSet (firstAlt B) := by
  have he : firstAlt B=⋃ k:ℕ,({ω:Omega|matchAt ω k}∩(⋂ j:Fin k,{ω:Omega|¬matchAt ω j.val}))∩{ω:Omega|ω k∈B}:=by
    ext ω; simp only [firstAlt,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨k,hmatch,hmin,hB⟩; exact ⟨k,⟨⟨hmatch,fun j=>hmin j j.isLt⟩,hB⟩⟩
    · rintro ⟨k,⟨⟨hmatch,hmin⟩,hB⟩⟩; exact ⟨k,hmatch,fun j hj=>hmin ⟨j,hj⟩,hB⟩
  rw [he]; apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.inter
  · apply MeasurableSet.inter (match_meas k); apply MeasurableSet.iInter; intro j; exact (match_meas j).compl
  · exact coordinate_meas k MeasurableSet.of_discrete
lemma edge_gives_match (ω:Omega) {i j:ℕ} (H:ω (2*i)=ω (2*j+1)) :
    matchAt ω (max (2*i) (2*j+1)) := by
  rcases le_total (2*i) (2*j+1) with h|h
  · rw [max_eq_right h]; exact ⟨2*i,by omega,by omega,H⟩
  · rw [max_eq_left h]; exact ⟨2*j+1,by omega,by omega,H.symm⟩
lemma first_in_block {ω:Omega} {B:Set ℕ} {m:ℕ} (hB:ω∈blockEvent B m) (hA:ω∉blockEvent Bᶜ m) : ω∈firstAlt B := by
  classical
  obtain ⟨i,hi,j,hj,he⟩:=hB
  have hmatch := edge_gives_match ω he.1
  let k := Nat.find (show ∃ k,matchAt ω k from ⟨_,hmatch⟩)
  have hk : matchAt ω k:=Nat.find_spec _
  have hkbound : k≤max (2*i) (2*j+1):=Nat.find_min' _ hmatch
  refine ⟨k,hk,fun j hj=>Nat.find_min _ hj,?_⟩
  by_contra hb
  obtain ⟨l,hl,hpar,heq⟩:=hk
  have hk2:k<2*m:=by omega
  have hl2:l<2*m:=by omega
  apply hA
  by_cases hp:k%2=0
  · refine ⟨k/2,by omega,l/2,by omega,?_⟩
    change ω (2*(k/2))=ω (2*(l/2)+1) ∧ ω (2*(k/2))∈Bᶜ
    rw [show 2*(k/2)=k by omega,show 2*(l/2)+1=l by omega]
    exact ⟨heq.symm,hb⟩
  · refine ⟨l/2,by omega,k/2,by omega,?_⟩
    change ω (2*(l/2))=ω (2*(k/2)+1) ∧ ω (2*(l/2))∈Bᶜ
    rw [show 2*(l/2)=l by omega,show 2*(k/2)+1=k by omega,heq]; exact ⟨rfl,hb⟩
lemma block_winner_bound {p y:Dist} {P:SamplingLaw} (h:AltSpec p y P) (B:Set ℕ) (m:ℕ) :
    P.real (blockEvent B m)-P.real (blockEvent Bᶜ m)≤mass y.p B := by
  letI : IsProbabilityMeasure P:=⟨h.1.1⟩
  rw [h.2 B]
  have H := measureReal_mono (μ:=P) (show blockEvent B m\blockEvent Bᶜ m⊆firstAlt B from fun ω hω=>first_in_block hω.1 hω.2)
  have H' := le_measureReal_sdiff (μ:=P) (s₁:=blockEvent B m) (s₂:=blockEvent Bᶜ m)
  linarith
end PairSampling
