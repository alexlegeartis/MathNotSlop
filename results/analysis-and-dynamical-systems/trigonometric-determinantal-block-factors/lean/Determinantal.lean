module
public import Axis
@[expose] public section
open scoped ENNReal Matrix ComplexConjugate BigOperators
open MeasureTheory Set Matrix
namespace TDBF

def DPP {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : I→Ω→Bool) (K : I→I→ℂ) : Prop :=
  ∀ n : ℕ, ∀ e : Fin n→I, Function.Injective e →
    (μ.real {ω | ∀ i : Fin n,X (e i) ω=true}:ℂ)=
      (Matrix.of fun i j : Fin n=>K (e i) (e j)).det

noncomputable def axisKernel {J : Type*} (F : LC) (i j : ℤ×J) : ℂ := by
  classical
  exact if i.2=j.2 then F.coeff (j.1-i.1) else 0

def UnitSymbol (F : LC) : Prop :=
  ∀ z : ℂ, ‖z‖=1 → ∀ hn : z≠0, ∃ r : ℝ, 0≤r ∧ r≤1 ∧ evalL z hn F=(r:ℂ)

theorem trig_valid (k : ℕ) : UnitSymbol (trig k) := by
  intro z hz hn
  exact ⟨symbol k z,symbol_nonneg k z,symbol_le_one k hz,trig_eval k hz hn⟩

abbrev Grid (d : ℕ) := ℤ×(Fin d→ℤ)
def Stationary {I : Type*} [Add I] (μ : Measure (I→Bool)) : Prop :=
  ∀ a : I, Measure.map (fun x i=>x (i+a)) μ=μ

/-- Established determinantal existence/translation invariance theorem
for finite Fourier symbols (Lyons–Steif 2003 §2, equation (2.2),
Lemma 2.2, Theorem 2.3(ii), Lemma 2.4).
For a symbol depending only on the first coordinate, integrating the
other characters gives exactly the Kronecker factor in axisKernel. -/
def DPPExistence : Prop :=
  ∀ F : LC, UnitSymbol F → ∀ d : ℕ, ∃ μ : Measure (Grid d→Bool),
    IsProbabilityMeasure μ ∧ Stationary μ ∧
      DPP μ (fun i x=>x i) (axisKernel F)

theorem counterexample_exists (hE : DPPExistence) (k d : ℕ) :
    ∃ μ : Measure (Grid d→Bool),
      IsProbabilityMeasure μ ∧ Stationary μ ∧
      DPP μ (fun i x=>x i) (axisKernel (trig k)) :=
  hE (trig k) (trig_valid k) d

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {J : Type*} [Zero J]

theorem dpp_axis_matches (k : ℕ) (X : (ℤ×J)→Ω→Bool)
    (hX : DPP μ X (axisKernel (trig k))) :
    RunMatches (μ:=μ) k (fun i=>X (i,0)) := by
  intro n
  let e : Fin n→ℤ×J := fun i=>(i.val,0)
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Prod.fst h
    change (i.val:ℤ)=(j.val:ℤ) at hh
    exact_mod_cast hh
  have hh := hX n e he
  have hm : (Matrix.of fun i j : Fin n=>axisKernel (trig k) (e i) (e j)) =
      (Matrix.of fun i j : Fin n=>kernel k i.val j.val) := by
    ext i j
    simp [axisKernel,e,trig_coeff,kernel]
  rw [hm] at hh
  exact hh

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
variable [IsProbabilityMeasure μ]

/-- Every m=k+2, every dimension d+1, every alphabet, and every finite
window of arbitrary offsets. A finite-window realization would itself
have the DPP inclusion law, and is impossible. -/
theorem no_dpp_factor (k : ℕ) (L : IIDLaw ν μ (ℤ×J)) (q : ℕ)
    (a : Fin q→ℤ×J) (g : (Fin q→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ s t : ℕ, BoundaryResolvent
      (L2 (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν)))))
    (hP : ∀ s t : ℕ, CompactPeripheralRoots
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν))))
    (hK : ∀ s t : ℕ, KernelPath
      (Measure.pi (fun _ : Fin t=>Measure.pi (fun _ : Fin s=>ν))))
    (X : (ℤ×J)→Ω→Bool)
    (hX : ∀ i ω,X i ω=g (fun j=>L.U (i.1+(a j).1,(a j).2) ω) ∨ i.2≠0) :
    ¬ DPP μ X (axisKernel (trig k)) := by
  intro hd
  have hm := dpp_axis_matches k X hd
  have he : (fun i=>X (i,0)) = (fun i ω=>g (fun j=>L.U (i+(a j).1,(a j).2) ω)) := by
    funext i ω
    exact (hX (i,0) ω).resolve_right (by simp)
  rw [he] at hm
  exact no_axis_block L k q a g hg hPF hR hP hK hm

/-- The actual one-dimensional DPP, directly for a consecutive window. -/
theorem no_dpp_factor_oneD (k : ℕ) (L : IIDLaw ν μ ℤ) (s : ℕ)
    (g : (Fin s→A)→Bool) (hg : Measurable g)
    (hPF : PartialFractionPole)
    (hR : ∀ t : ℕ, BoundaryResolvent (L2 (Measure.pi (fun _ : Fin t=>ν))))
    (hP : ∀ t : ℕ, CompactPeripheralRoots (Measure.pi (fun _ : Fin t=>ν)))
    (hK : ∀ t : ℕ, KernelPath (Measure.pi (fun _ : Fin t=>ν))) :
    ¬ DPP μ (fun i ω=>g (fun j=>L.U (i+j.val) ω)) (kernel k) := by
  intro hd
  apply no_block_run L k s g hg hPF hR hP hK
  intro n
  have he : Function.Injective (fun i : Fin n=>(i.val:ℤ)) := by
    intro i j h
    change (i.val:ℤ)=(j.val:ℤ) at h
    exact Fin.ext (by exact_mod_cast h)
  exact hd n _ he

#print axioms TDBF.counterexample_exists
#print axioms TDBF.dpp_axis_matches
#print axioms TDBF.no_dpp_factor
#print axioms TDBF.no_dpp_factor_oneD
end TDBF
