module
public import Window
public import Spectral
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace TDBF
variable {B : Type*} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ]

theorem pathEvent_measurable {W : B×B→ℝ} (hW : Measurable W) (n : ℕ) :
    MeasurableSet {x | pathEvent W n x} := by
  change MeasurableSet {x : Fin (n+1)→B | ∀ i : Fin n,W (x i.castSucc,x i.succ)=1}
  rw [show {x : Fin (n+1)→B | ∀ i : Fin n,W (x i.castSucc,x i.succ)=1} =
    ⋂ i : Fin n, (fun x : Fin (n+1)→B=>W (x i.castSucc,x i.succ)) ⁻¹' {1} by ext x; simp]
  exact MeasurableSet.iInter fun i=>(hW.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    (measurableSet_singleton 1)

/-- Known Hilbert–Schmidt integral representation of a two-block binary
process (Meyer 2004 §2.9, Thm 2.9.2, arbitrary finite measure, and Polishchuk–Positselski
2005 ch. 7 Prop. 7.2, iterated Fubini). This input is independent of the
determinantal process and any chosen window lengths. -/
def KernelPath : Prop :=
  ∀ W : B×B→ℝ, Measurable W → (∀ z, W z=0 ∨ W z=1) →
    ∃ K : KernelOp ρ, K.W=W ∧ ∀ n : ℕ,
      K.moment n=((Measure.pi (fun _ : Fin (n+1)=>ρ)).real {x | pathEvent W n x}:ℂ)

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
variable {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

def runEvent (X : ℤ→Ω→Bool) (N : ℕ) : Set Ω := {ω | ∀ q : Fin N,X q.val ω=true}

def RunMatches (k : ℕ) (X : ℤ→Ω→Bool) : Prop :=
  ∀ n, (μ.real (runEvent X n):ℂ)=run k n

theorem block_run_measure (L : IIDLaw ν μ ℤ) {t : ℕ} (ht : 0<t)
    {g : (Fin t→A)→Bool} (hg : Measurable g) (n : ℕ) :
    μ.real (runEvent (fun i ω=>g (fun j=>L.U (i+j.val) ω)) (t*n)) =
    (Measure.pi (fun _ : Fin (n+1)=>Measure.pi (fun _ : Fin t=>ν))).real
      {x | pathEvent (edgeWeight g) n x} := by
  let f := fun ω (i : Fin (n+1))=>inputBlock (t:=t) (fun j=>L.U j ω) i.val
  have hf : Measurable f := measurable_pi_lambda _ fun i=>
    measurable_pi_lambda _ fun j=>L.measurableU _
  have law : Measure.map f μ =
      Measure.pi (fun _ : Fin (n+1)=>Measure.pi (fun _ : Fin t=>ν)) :=
    L.grouped (n+1) t site (site_injective ht)
  let E := {x : Fin (n+1)→(Fin t→A) | pathEvent (edgeWeight g) n x}
  have hE : MeasurableSet E := pathEvent_measurable (edgeWeight_measurable hg) n
  have hEq : runEvent (fun i ω=>g (fun j=>L.U (i+j.val) ω)) (t*n)=f ⁻¹' E := by
    ext ω
    change (∀ q : Fin (t*n),g (fun j=>L.U ((q.val:ℤ)+j.val) ω)=true) ↔ _
    simpa [f,E,Nat.cast_add] using block_event (n:=n) ht (fun j=>L.U j ω) g
  rw [hEq,←law,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
      Measure.map_apply hf hE]

/-- Every length s, including the empty/constant rule, is excluded by a
larger sample window divisible by k. The input alphabet is arbitrary. -/
theorem no_block_run (L : IIDLaw ν μ ℤ) (k s : ℕ)
    (g : (Fin s→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ t : ℕ, BoundaryResolvent (L2 (Measure.pi (fun _ : Fin t=>ν))))
    (hP : ∀ t : ℕ, CompactPeripheralRoots (Measure.pi (fun _ : Fin t=>ν)))
    (hK : ∀ t : ℕ, KernelPath (Measure.pi (fun _ : Fin t=>ν))) :
    ¬ RunMatches (μ:=μ) k (fun i ω=>g (fun j=>L.U (i+j.val) ω)) := by
  intro hrun
  obtain ⟨t,ht,hst,hdiv⟩ := padded_step s k
  let g' := paddedProbe hst g
  have hg' := padded_measurable hst hg
  have he : (fun i ω=>g' (fun j=>L.U (i+j.val) ω)) =
      (fun i ω=>g (fun j=>L.U (i+j.val) ω)) := rfl
  have hh (n : ℕ) : μ.real (runEvent (fun i ω=>g (fun j=>L.U (i+j.val) ω)) (t*n)) =
      (Measure.pi (fun _ : Fin (n+1)=>Measure.pi (fun _ : Fin t=>ν))).real
        {x | pathEvent (edgeWeight g') n x} := block_run_measure L ht hg' n
  obtain ⟨K,hW,hm⟩ := hK t (edgeWeight g') (edgeWeight_measurable hg') (by
    classical
    intro z; unfold edgeWeight; split <;> simp)
  apply no_kernel_moment _ hPF (hR t) (hP t) k t ht hdiv K
  intro n
  rw [hm,←hh n]
  exact hrun (t*n)

#print axioms TDBF.block_run_measure
#print axioms TDBF.no_block_run
end TDBF
