import Norms
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

def Admissible (p q r : ℝ) : Prop :=
  1<p ∧ 1<q ∧ 1<r ∧ p⁻¹+q⁻¹+r⁻¹=2

theorem admissible_rr {p q : ℝ} (hp : 1<p) (hq : 1<q) (hs : 1<p⁻¹+q⁻¹) :
    Admissible p q (rr p q) :=
  ⟨hp,hq,rr_range hp hq hs,triple_relation p q⟩

noncomputable def D (p q r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C p*C q*C r)

def Gaussian (h : ℝ → ℝ≥0∞) : Prop :=
  ∃ A a b : ℝ, 0<A ∧ 0<a ∧
    h =ᵐ[volume] (fun t => ENNReal.ofReal (A*Real.exp (-a*(t-b)^2)))

-- Precise classical external inputs: sharp Young inequality and its equality
-- theorem (Beckner 1975; Brascamp–Lieb 1976; Lieb–Loss Analysis Thm 4.2).
-- The orientation v-u merely reflects one function.
structure SharpYoungTheorem : Prop where
  bound : ∀ p q r : ℝ, Admissible p q r →
    ∀ k f g, Good volume r k → Unit volume p f → Unit volume q g →
      tri k f g ≤ D p q r * lp volume r k
  only_gaussian : ∀ p q r : ℝ, Admissible p q r →
    ∀ k f g, Good volume r k → lp volume r k ≠ 0 →
      Unit volume p f → Unit volume q g →
      tri k f g = D p q r * lp volume r k → Gaussian k
  gaussian_achieves : ∀ p q r : ℝ, Admissible p q r →
    ∀ k, Good volume r k → lp volume r k ≠ 0 → Gaussian k →
      ∃ f g, Unit volume p f ∧ Unit volume q g ∧
        tri k f g = D p q r * lp volume r k

-- Standard convolution boundedness (Young) and Kalachev–Sadov Theorem 1
-- (arXiv:1712.08836 p.2) with input exponent p, kernel exponent r and
-- target exponent conjugate q. The theorem on complex functions applies
-- to nonnegative functions by replacing a maximizer by its modulus.
structure ConvolutionTheorem : Prop where
  closure : ∀ p q r : ℝ, Admissible p q r →
    ∀ k f, Good volume r k → Unit volume p f →
      Good volume (conj q) (conv k f)
  maximizer : ∀ p q r : ℝ, Admissible p q r →
    ∀ k, Good volume r k →
      ∃ f, Unit volume p f ∧
        ∀ f', Unit volume p f' → lp volume (conj q) (conv k f') ≤ lp volume (conj q) (conv k f)

noncomputable def best (p q : ℝ) (k : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {z | ∃ f g, Unit volume p f ∧ Unit volume q g ∧ z=tri k f g}

theorem tri_le_best {p q : ℝ} {k f g : ℝ → ℝ≥0∞}
    (hf : Unit volume p f) (hg : Unit volume q g) : tri k f g ≤ best p q k :=
  le_sSup ⟨f,g,hf,hg,rfl⟩

theorem best_sharp_bound (Y : SharpYoungTheorem) {p q r : ℝ} (hpar : Admissible p q r)
    {k : ℝ → ℝ≥0∞} (hk : Good volume r k) :
    best p q k ≤ D p q r * lp volume r k := by
  apply sSup_le
  rintro z ⟨f,g,hf,hg,rfl⟩
  exact Y.bound p q r hpar k f g hk hf hg

theorem best_global {p q : ℝ} (hp : 0<p) (hq : 0<q) (k : ℝ → ℝ≥0∞)
    {f g : ℝ → ℝ≥0∞} (hf : Good volume p f) (hg : Good volume q g) :
    tri k f g ≤ best p q k * lp volume p f * lp volume q g := by
  by_cases hn : lp volume p f=0
  · rw [tri_zero_f k g (lp_zero_ae hp hf.1 hn),hn]
    simp
  by_cases hm : lp volume q g=0
  · rw [tri_zero_g k f (lp_zero_ae hq hg.1 hm),hm]
    simp
  have hfn := normal_unit hp hf hn
  have hgn := normal_unit hq hg hm
  have hh := tri_le_best (k:=k) hfn hgn
  have he : tri k f g =
      (lp volume p f)*(lp volume q g)*tri k (normal volume p f) (normal volume q g) := by
    rw [← tri_scale k (normal volume p f) (normal volume q g) hf.2 hg.2]
    congr 1 <;> funext x
    · exact (unnormal hn hf.2 x).symm
    · exact (unnormal hm hg.2 x).symm
  rw [he]
  calc
    _ ≤ (lp volume p f)*(lp volume q g)*best p q k := by gcongr
    _ = _ := by ac_rfl

theorem best_attained (KS : ConvolutionTheorem) {p q r : ℝ} (hpar : Admissible p q r)
    {k : ℝ → ℝ≥0∞} (hk : Good volume r k) :
    ∃ f g, Unit volume p f ∧ Unit volume q g ∧ tri k f g = best p q k := by
  obtain ⟨f,hf,hm⟩ := KS.maximizer p q r hpar k hk
  have hv := KS.closure p q r hpar k f hk hf
  obtain ⟨g,hg,hdual⟩ := norming_dual hpar.2.1 hv
  have hq0 : 0<q := by have := hpar.2.1;linarith
  have he : tri k f g = lp volume (conj q) (conv k f) := by
    rw [tri_conv (finite_ae hq0 hg.good),hdual]
  refine ⟨f,g,hf,hg,le_antisymm (tri_le_best hf hg) ?_⟩
  rw [he]
  apply sSup_le
  rintro z ⟨f',g',hf',hg',rfl⟩
  rw [tri_conv (finite_ae hq0 hg'.good)]
  exact (dual_bound hpar.2.1 (KS.closure p q r hpar k f' hk hf').1 hg').trans (hm f' hf')

theorem best_gaussian_iff (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q r : ℝ} (hpar : Admissible p q r) {k : ℝ → ℝ≥0∞}
    (hk : Good volume r k) (hn : lp volume r k ≠ 0) :
    best p q k = D p q r * lp volume r k ↔ Gaussian k := by
  constructor
  · intro he
    obtain ⟨f,g,hf,hg,hm⟩ := best_attained KS hpar hk
    exact Y.only_gaussian p q r hpar k f g hk hn hf hg (hm.trans he)
  · intro hgauss
    obtain ⟨f,g,hf,hg,hm⟩ := Y.gaussian_achieves p q r hpar k hk hn hgauss
    exact le_antisymm (best_sharp_bound Y hpar hk) (hm ▸ tri_le_best hf hg)

theorem best_rr_strict (Y : SharpYoungTheorem) {p q : ℝ} (hp : 1<p) (hq : 1<q)
    (hs : 1<p⁻¹+q⁻¹) {k : ℝ → ℝ≥0∞} (hk : Good volume (rr p q) k)
    (hn : lp volume (rr p q) k ≠ 0) :
    best p q k ≤ ENNReal.ofReal (factor p q)*lp volume (rr p q) k ∧
      ENNReal.ofReal (factor p q)*lp volume (rr p q) k < lp volume (rr p q) k := by
  refine ⟨best_sharp_bound Y (admissible_rr hp hq hs) hk,?_⟩
  have hfac := factor_strict hp hq hs
  have hh : ENNReal.ofReal (factor p q) < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr hfac.2
  calc
    _ < 1 * lp volume (rr p q) k := ENNReal.mul_lt_mul_left hn hk.2 hh
    _ = _ := one_mul _

end PV
