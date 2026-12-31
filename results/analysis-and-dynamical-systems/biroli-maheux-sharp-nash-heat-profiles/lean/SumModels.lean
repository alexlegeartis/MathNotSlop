import ExactExamples
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
def leftF {α β : Type*} (f : Sum α β→ℝ) : α→ℝ := fun x => f (Sum.inl x)
def rightF {α β : Type*} (f : Sum α β→ℝ) : β→ℝ := fun x => f (Sum.inr x)

-- Standard disjoint-union/direct orthogonal sum of actual measure spaces
-- and Dirichlet forms. All identities are before profile optimization.
structure SumRealization {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (A : FormModel α) (B : FormModel β) where
  M : FormModel (Sum α β)
  dom : ∀ f, M.D f ↔ A.D (leftF f) ∧ B.D (rightF f)
  l1 : ∀ f, L1OK M.μ f ↔ L1OK A.μ (leftF f) ∧ L1OK B.μ (rightF f)
  l2 : ∀ f, L2OK M.μ f ↔ L2OK A.μ (leftF f) ∧ L2OK B.μ (rightF f)
  n1 : ∀ f, L1OK M.μ f → L1N M.μ f=L1N A.μ (leftF f)+L1N B.μ (rightF f)
  n2 : ∀ f, L2OK M.μ f → L2Sq M.μ f=L2Sq A.μ (leftF f)+L2Sq B.μ (rightF f)
  energy : ∀ f, M.D f → M.E f=A.E (leftF f)+B.E (rightF f)
  action2 : ∀ t≥0, ∀ f, L2OK M.μ f →
    L2Sq M.μ (M.T t f)=L2Sq A.μ (A.T t (leftF f))+L2Sq B.μ (B.T t (rightF f))
  zeroDomA : A.D (fun _ => 0)
  zeroDomB : B.D (fun _ => 0)
  zeroEA : A.E (fun _ => 0)=0
  zeroEB : B.E (fun _ => 0)=0

theorem form_l2 {α : Type*} [MeasurableSpace α] (M : FormModel α) {f} (hf : M.D f) : L2OK M.μ f :=
  ((M.D_exact f).1 hf).1
theorem L1_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : 0≤L1N μ f :=
  integral_nonneg (fun _ => abs_nonneg _)
theorem L2_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) : 0≤L2Sq μ f :=
  integral_nonneg (fun _ => sq_nonneg _)
theorem L1_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) : L1OK μ (fun _ => 0) := by
  refine ⟨measurable_const,?_⟩
  simp
theorem L2_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) : L2OK μ (fun _ => 0) := by
  refine ⟨measurable_const,?_⟩
  simp
theorem T_zero_norm {α : Type*} [MeasurableSpace α] (M : FormModel α) (t : ℝ) (ht : 0≤t) :
    L2Sq M.μ (M.T t (fun _ => 0))=0 := by
  have hh := M.T_contraction t ht _ (L2_zero M.μ)
  have he : L2Sq M.μ (fun _ => 0)=0 := by simp [L2Sq]
  rw [he] at hh
  exact le_antisymm hh (L2_nonneg _ _)

theorem scale_L1 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) (h : L1OK μ f) (c : ℝ) :
    L1OK μ (fun x => c*f x) ∧ L1N μ (fun x => c*f x)=|c| *L1N μ f := by
  refine ⟨⟨h.1.const_mul c,?_⟩,?_⟩
  · simpa only [abs_mul] using h.2.const_mul |c|
  · unfold L1N
    simp_rw [abs_mul,integral_const_mul]

theorem scale_L2 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ) (h : L2OK μ f) (c : ℝ) :
    L2OK μ (fun x => c*f x) ∧ L2Sq μ (fun x => c*f x)=c^2*L2Sq μ f := by
  refine ⟨⟨h.1.const_mul c,?_⟩,?_⟩
  · simpa only [mul_pow] using h.2.const_mul (c^2)
  · unfold L2Sq
    simp_rw [mul_pow,integral_const_mul]

theorem T_scale_norm {α : Type*} [MeasurableSpace α] (M : FormModel α) (t : ℝ) (ht : 0≤t)
    (f : α→ℝ) (hf : L2OK M.μ f) (c : ℝ) :
    L2Sq M.μ (M.T t (fun x => c*f x))=c^2*L2Sq M.μ (M.T t f) := by
  have h := M.T_lin t ht c 0 f f hf hf
  simp only [zero_mul,add_zero] at h
  have h2 : (fun x => (M.T t (fun y => c*f y) x)^2)=ᵐ[M.μ] fun x => (c*M.T t f x)^2 := by
    filter_upwards [h] with x hx; rw [hx]
  unfold L2Sq
  rw [integral_congr_ae h2]
  simp_rw [mul_pow,integral_const_mul]

theorem model_heat_scaled {α : Type*} [MeasurableSpace α] (M : FormModel α) (t : ℝ) (ht : 0≤t)
    (hb : BddAbove (modelHeatSet M t)) (f : α→ℝ) (h1 : L1OK M.μ f) (h2 : L2OK M.μ f) :
    Real.sqrt (L2Sq M.μ (M.T t f))≤L1N M.μ f*modelHeat M t := by
  let m := L1N M.μ f
  let z := Real.sqrt (L2Sq M.μ (M.T t f))
  let C := modelHeat M t
  have hm : 0≤m := L1_nonneg _ _
  have hC : 0≤C := by
    have hzero : (0:ℝ)∈modelHeatSet M t := ⟨fun _ => 0,L2_zero _,L1_zero _,
      by simp [L1N],by rw [T_zero_norm M t ht,Real.sqrt_zero]⟩
    exact le_csSup hb hzero
  have hε : ∀ ε>0, z≤(m+ε)*C := by
    intro ε hε
    let s := (m+ε)⁻¹
    have hmp : 0<m+ε := by linarith
    have hs : 0<s := inv_pos.mpr hmp
    have hf1 := scale_L1 M.μ f h1 s
    have hf2 := scale_L2 M.μ f h2 s
    have hn : L1N M.μ (fun x => s*f x)≤1 := by
      rw [hf1.2,abs_of_nonneg hs.le]
      change (m+ε)⁻¹*m≤1
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_le_one hmp).2 (by linarith)
    have hval : Real.sqrt (L2Sq M.μ (M.T t (fun x => s*f x)))=s*z := by
      rw [T_scale_norm M t ht f h2 s,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
    have hmem : s*z∈modelHeatSet M t := ⟨_,hf2.1,hf1.1,hn,hval⟩
    have hh := le_csSup hb hmem
    change s*z≤C at hh
    change (m+ε)⁻¹*z≤C at hh
    rw [mul_comm,←div_eq_mul_inv] at hh
    exact (div_le_iff₀ hmp).1 hh |>.trans_eq (by ring)
  change z≤m*C
  by_contra hn
  have hgap : 0<z-m*C := sub_pos.mpr (lt_of_not_ge hn)
  let ε := (z-m*C)/(2*(C+1))
  have he : 0<ε := div_pos hgap (by linarith)
  have h := hε ε he
  have hεeq : ε*(2*(C+1))=z-m*C := by unfold ε; field_simp (disch := linarith)
  nlinarith [mul_nonneg he.le hC]

theorem sum_heat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : FormModel α} {B : FormModel β} (S : SumRealization A B) (t : ℝ) (ht : 0≤t)
    (ha : BddAbove (modelHeatSet A t)) (hb : BddAbove (modelHeatSet B t)) :
    BddAbove (modelHeatSet S.M t) ∧ modelHeat S.M t=max (modelHeat A t) (modelHeat B t) := by
  let C := max (modelHeat A t) (modelHeat B t)
  have hevery : ∀ z∈modelHeatSet S.M t,z≤C := by
    rintro z ⟨f,h2,h1,hb1,rfl⟩
    obtain ⟨ha2,hb2⟩ := (S.l2 f).1 h2
    obtain ⟨ha1,hb_1⟩ := (S.l1 f).1 h1
    rw [S.n1 f h1] at hb1
    have hA := model_heat_scaled A t ht ha _ ha1 ha2
    have hB := model_heat_scaled B t ht hb _ hb_1 hb2
    have h1A := L1_nonneg A.μ (leftF f)
    have h1B := L1_nonneg B.μ (rightF f)
    have hA' := hA.trans (mul_le_mul_of_nonneg_left (le_max_left (modelHeat A t) (modelHeat B t)) h1A)
    have hB' := hB.trans (mul_le_mul_of_nonneg_left (le_max_right (modelHeat A t) (modelHeat B t)) h1B)
    have hzero : (0:ℝ)∈modelHeatSet A t := ⟨fun _ => 0,L2_zero _,L1_zero _,by simp [L1N],
      by rw [T_zero_norm A t ht,Real.sqrt_zero]⟩
    have hc : 0≤C := (le_csSup ha hzero).trans (le_max_left _ _)
    have haq : L2Sq A.μ (A.T t (leftF f))≤(L1N A.μ (leftF f)*C)^2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA' 2
      rwa [Real.sq_sqrt (L2_nonneg _ _)] at hh
    have hbq : L2Sq B.μ (B.T t (rightF f))≤(L1N B.μ (rightF f)*C)^2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB' 2
      rwa [Real.sq_sqrt (L2_nonneg _ _)] at hh
    have hsum : L2Sq S.M.μ (S.M.T t f)≤C^2 := by
      rw [S.action2 t ht f h2]
      have hsum1 : (L1N A.μ (leftF f)*C)^2+(L1N B.μ (rightF f)*C)^2≤((L1N A.μ (leftF f)+L1N B.μ (rightF f))*C)^2 := by
        nlinarith [mul_nonneg (mul_nonneg h1A h1B) (sq_nonneg C)]
      have hsum2 : ((L1N A.μ (leftF f)+L1N B.μ (rightF f))*C)^2≤C^2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hc) (by nlinarith [mul_le_mul_of_nonneg_right hb1 hc]) _
      linarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hc)
  have hbb : BddAbove (modelHeatSet S.M t) := ⟨_,hevery⟩
  have hsubA : modelHeatSet A t⊆modelHeatSet S.M t := by
    rintro z ⟨f,h2,h1,hb,hz⟩
    let F : Sum α β→ℝ := Sum.elim f (fun _ => 0)
    have hF2 : L2OK S.M.μ F := (S.l2 F).2 ⟨h2,L2_zero _⟩
    have hF1 : L1OK S.M.μ F := (S.l1 F).2 ⟨h1,L1_zero _⟩
    refine ⟨F,hF2,hF1,?_,?_⟩
    · rw [S.n1 F hF1]; change L1N A.μ f+L1N B.μ (fun _ => 0)≤1
      simpa [L1N] using hb
    · rw [S.action2 t ht F hF2]
      change Real.sqrt (L2Sq A.μ (A.T t f)+L2Sq B.μ (B.T t (fun _ => 0)))=z
      rwa [T_zero_norm B t ht,add_zero]
  have hsubB : modelHeatSet B t⊆modelHeatSet S.M t := by
    rintro z ⟨f,h2,h1,hb,hz⟩
    let F : Sum α β→ℝ := Sum.elim (fun _ => 0) f
    have hF2 : L2OK S.M.μ F := (S.l2 F).2 ⟨L2_zero _,h2⟩
    have hF1 : L1OK S.M.μ F := (S.l1 F).2 ⟨L1_zero _,h1⟩
    refine ⟨F,hF2,hF1,?_,?_⟩
    · rw [S.n1 F hF1]; change L1N A.μ (fun _ => 0)+L1N B.μ f≤1
      simpa [L1N] using hb
    · rw [S.action2 t ht F hF2]
      change Real.sqrt (L2Sq A.μ (A.T t (fun _ => 0))+L2Sq B.μ (B.T t f))=z
      rwa [T_zero_norm A t ht,zero_add]
  have hneA : (modelHeatSet A t).Nonempty := ⟨0,fun _ => 0,L2_zero _,L1_zero _,by simp [L1N],
    by rw [T_zero_norm A t ht,Real.sqrt_zero]⟩
  have hneB : (modelHeatSet B t).Nonempty := ⟨0,fun _ => 0,L2_zero _,L1_zero _,by simp [L1N],
    by rw [T_zero_norm B t ht,Real.sqrt_zero]⟩
  refine ⟨hbb,le_antisymm (csSup_le (hneA.mono hsubA) hevery) ?_⟩
  exact max_le (csSup_le hneA (fun x hx => le_csSup hbb (hsubA hx))) (csSup_le hneB (fun x hx => le_csSup hbb (hsubB hx)))
end BM

