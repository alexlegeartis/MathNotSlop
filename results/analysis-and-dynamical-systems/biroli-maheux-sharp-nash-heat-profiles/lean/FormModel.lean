import ScaleTransfer
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators ENNReal
noncomputable section
namespace BM
def L1OK {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : Prop :=
  Measurable f ∧ Integrable (fun x => |f x|) μ
def L2OK {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : Prop :=
  Measurable f ∧ Integrable (fun x => (f x)^2) μ
def L1N {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : ℝ := ∫ x, |f x| ∂μ
def L2Sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : ℝ := ∫ x, (f x)^2 ∂μ
def Pairing {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α→ℝ) : ℝ := ∫ x, f x*g x ∂μ

-- Actual measurable representatives of the real L² space, with a.e.
-- identified operations. The energy domain is exactly the finite quadratic
-- difference-quotient limit of the C₀ symmetric submarkovian semigroup.
structure FormModel (α : Type*) [MeasurableSpace α] where
  μ : Measure α
  sigma : SigmaFinite μ
  T : ℝ → (α→ℝ) → (α→ℝ)
  D : (α→ℝ) → Prop
  E : (α→ℝ) → ℝ
  T_l2 : ∀ t≥0, ∀ f, L2OK μ f → L2OK μ (T t f)
  T_congr : ∀ t≥0, ∀ f g, L2OK μ f → L2OK μ g → f =ᵐ[μ] g → T t f =ᵐ[μ] T t g
  T_zero : ∀ f, L2OK μ f → T 0 f =ᵐ[μ] f
  T_add : ∀ s≥0, ∀ t≥0, ∀ f, L2OK μ f → T (s+t) f =ᵐ[μ] T s (T t f)
  T_lin : ∀ t≥0, ∀ (c d : ℝ) f g, L2OK μ f → L2OK μ g →
    T t (fun x => c*f x+d*g x) =ᵐ[μ] (fun x => c*T t f x+d*T t g x)
  T_contraction : ∀ t≥0, ∀ f, L2OK μ f → L2Sq μ (T t f)≤L2Sq μ f
  T_sym : ∀ t≥0, ∀ f g, L2OK μ f → L2OK μ g → Pairing μ (T t f) g=Pairing μ f (T t g)
  T_C0 : ∀ f, L2OK μ f → Tendsto (fun t : ℝ => L2Sq μ (fun x => T t f x-f x)) (𝓝[>]0) (𝓝 0)
  T_submarkov : ∀ t≥0, ∀ f, L2OK μ f → (∀ᵐ x ∂μ, 0≤f x ∧ f x≤1) →
    ∀ᵐ x ∂μ, 0≤T t f x ∧ T t f x≤1
  D_exact : ∀ f, D f ↔ L2OK μ f ∧
    ∃ e : ℝ, Tendsto (fun t : ℝ => Pairing μ f (fun x => f x-T t f x)/t) (𝓝[>]0) (𝓝 e)
  E_exact : ∀ f, D f → Tendsto (fun t : ℝ => Pairing μ f (fun x => f x-T t f x)/t) (𝓝[>]0) (𝓝 (E f))
  E_nonneg : ∀ f, D f → 0≤E f

def ModelConservative {α : Type*} [MeasurableSpace α] (M : FormModel α) : Prop :=
  ∀ t≥0, M.T t (fun _ => 1)=ᵐ[M.μ] fun _ => 1
def modelNash {α : Type*} [MeasurableSpace α] (M : FormModel α) (x : ℝ) : ℝ :=
  sInf {e | ∃ f, M.D f ∧ L1OK M.μ f ∧ L1N M.μ f≤1 ∧ L2Sq M.μ f=x ∧ M.E f=e}
def modelHeatSet {α : Type*} [MeasurableSpace α] (M : FormModel α) (t : ℝ) : Set ℝ :=
  {z | ∃ f, L2OK M.μ f ∧ L1OK M.μ f ∧ L1N M.μ f≤1 ∧ Real.sqrt (L2Sq M.μ (M.T t f))=z}
def modelHeat {α : Type*} [MeasurableSpace α] (M : FormModel α) (t : ℝ) : ℝ :=
  sSup (modelHeatSet M t)

def Ultracontractive {α : Type*} [MeasurableSpace α] (M : FormModel α) : Prop :=
  ∀ t>0, BddAbove (modelHeatSet M t)

-- Standard diagonal multiplication semigroup on weighted counting measure.
-- The identities are stated before the heat/Nash optimization: its mass
-- coordinates give the usual exact integral and quadratic form formulas.
def atomMeasure : Measure ℕ := Measure.sum (fun i : ℕ => ENNReal.ofReal (mu i) • Measure.dirac i)
def toMass (f : ℕ→ℝ) (i : ℕ) : ℝ := mu i*f i
def fromMass (g : ℕ→ℝ) (i : ℕ) : ℝ := g i/mu i

theorem mass_inverse (g : ℕ→ℝ) : toMass (fromMass g)=g := by
  funext i; unfold toMass fromMass; field_simp [(mu_pos i).ne']
theorem mass_inverse' (f : ℕ→ℝ) : fromMass (toMass f)=f := by
  funext i; unfold fromMass toMass; field_simp [(mu_pos i).ne']

structure AtomicRealization (a : ℝ) where
  M : FormModel ℕ
  measure_eq : M.μ=atomMeasure
  action : ∀ t≥0, ∀ f i, M.T t f i=Real.exp (-t*lam a i)*f i
  L1_iff : ∀ f, L1OK M.μ f ↔ Summable (fun i => |toMass f i|)
  L2_iff : ∀ f, L2OK M.μ f ↔ Summable (sqMass (toMass f))
  norm1 : ∀ f, L1OK M.μ f → L1N M.μ f=absMass (toMass f)
  norm2 : ∀ f, L2OK M.μ f → L2Sq M.μ f=squareNorm (toMass f)
  domain : ∀ f, M.D f ↔ L2OK M.μ f ∧ Summable (energyTerm a (toMass f))
  energy : ∀ f, M.D f → M.E f=atomicEnergy a (toMass f)

theorem atomic_model_nash {a : ℝ} (A : AtomicRealization a) :
    modelNash A.M=atomicNash a := by
  funext x
  unfold modelNash atomicNash
  congr 1
  ext e
  constructor
  · rintro ⟨f,hd,h1,hb,hx,he⟩
    obtain ⟨h2,hE⟩ := (A.domain f).1 hd
    exact ⟨toMass f,⟨(A.L1_iff f).1 h1,(A.L2_iff f).1 h2,hE⟩,
      (A.norm1 f h1) ▸ hb,(A.norm2 f h2) ▸ hx, (A.energy f hd) ▸ he⟩
  · rintro ⟨g,hg,h1,h2,hE⟩
    let f := fromMass g
    have hm : toMass f=g := mass_inverse g
    have hf1 : L1OK A.M.μ f := (A.L1_iff f).2 (by rw [hm]; exact hg.1)
    have hf2 : L2OK A.M.μ f := (A.L2_iff f).2 (by rw [hm]; exact hg.2.1)
    have hd : A.M.D f := (A.domain f).2 ⟨hf2,by rw [hm]; exact hg.2.2⟩
    exact ⟨f,hd,hf1,by rw [A.norm1 f hf1,hm]; exact h1,by rw [A.norm2 f hf2,hm]; exact h2,
      by rw [A.energy f hd,hm]; exact hE⟩

theorem atomic_model_heat {a : ℝ} (ha : 0<a) (A : AtomicRealization a) {r : ℝ} (hr : 0<r) :
    BddAbove (modelHeatSet A.M (diagTime a r)) ∧ modelHeat A.M (diagTime a r)=diagHeat a (diagTime a r) := by
  let t := diagTime a r
  let S := modelHeatSet A.M t
  let B := Real.exp (diagLogHeat a t)
  have ht := (diagTime_pos a hr).le
  have act : ∀ f, toMass (A.M.T t f)=atomicAction a t (toMass f) := by
    intro f; funext i; unfold toMass atomicAction; rw [A.action t ht f i]; ring
  have hevery : ∀ z∈S,z≤B := by
    rintro z ⟨f,h2,h1,hb,rfl⟩
    have hg := (A.L1_iff f).1 h1
    rw [A.norm1 f h1] at hb
    have hh := (diag_action_summable a r ha hr (toMass f) hg hb).2
    rw [A.norm2 _ (A.M.T_l2 t ht f h2),act]
    have h := Real.sqrt_le_sqrt hh
    have he : Real.sqrt (Real.exp (2*diagLogHeat a t))=B := by
      unfold B; rw [Real.sqrt_eq_rpow,←Real.exp_mul]; ring_nf
    exact h.trans_eq he
  have hbb : BddAbove S := ⟨B,hevery⟩
  have htest : ∀ i, Real.exp (diagExp a t i)∈S := by
    intro i
    let g := atom i 1
    let f := fromMass g
    have hg := atom_domain a i 1
    have hm : toMass f=g := mass_inverse g
    have h1 : L1OK A.M.μ f := (A.L1_iff f).2 (by rw [hm]; exact hg.1)
    have h2 : L2OK A.M.μ f := (A.L2_iff f).2 (by rw [hm]; exact hg.2.1)
    refine ⟨f,h2,h1,by rw [A.norm1 f h1,hm]; simp [g,atom_abs],?_⟩
    rw [A.norm2 _ (A.M.T_l2 t ht f h2),act,hm]
    have hact : atomicAction a t g=atom i (Real.exp (-t*lam a i)) := by
      funext j
      by_cases h : j=i <;> simp [g,atomicAction,atom,h]
    rw [hact,atom_square,←diag_factor_sq,Real.sqrt_eq_rpow,←Real.exp_mul]
    ring_nf
  have hpos : 0<sSup S := (Real.exp_pos _).trans_le (le_csSup hbb (htest 0))
  have hl : diagLogHeat a t≤Real.log (sSup S) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (Real.le_log_iff_exp_le hpos).2 (le_csSup hbb (htest i))
  have hb : B≤sSup S := (Real.le_log_iff_exp_le hpos).1 hl
  have hsup := le_antisymm (csSup_le ⟨_,htest 0⟩ hevery) hb
  refine ⟨hbb,?_⟩
  change sSup S=_
  rw [hsup,diag_heat_exact a r ha hr]
end BM

