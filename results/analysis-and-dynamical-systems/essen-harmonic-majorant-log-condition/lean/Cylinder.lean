import Growth
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal
namespace Essen

abbrev E (m:ℕ):=EuclideanSpace ℝ (Fin (m+2))
def firstCoord {m:ℕ} (x:E m):ℝ:=x 0
def plane {m:ℕ} (x:E m):ℂ:=(x 0:ℂ)+(x 1:ℂ)*Complex.I
def embed (m:ℕ) (z:ℂ):E m :=
  WithLp.toLp 2 (Fin.cases z.re (Fin.cases z.im (fun _=>0)))
def cylinder (m:ℕ) (U:Set ℂ):Set (E m):=plane ⁻¹' U

lemma plane_re {m:ℕ} (x:E m) : (plane x).re=firstCoord x:=by simp [plane,firstCoord,Complex.mul_re]
lemma plane_embed (m:ℕ) (z:ℂ):plane (embed m z)=z:=by
  apply Complex.ext <;> simp [plane,embed,PiLp.toLp_apply,Complex.mul_re,Complex.mul_im]
  rw [←Fin.succ_zero_eq_one,Fin.cases_succ,Fin.cases_zero]

lemma embed_norm (m:ℕ) (z:ℂ):‖embed m z‖=‖z‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [embed,PiLp.toLp_apply,Fin.sum_univ_succ,pow_two]

lemma plane_cont (m:ℕ):Continuous (@plane m):=by
  unfold plane
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

lemma cylinder_open {m:ℕ} {U:Set ℂ} (hU:IsOpen U):IsOpen (cylinder m U):=hU.preimage (plane_cont m)
lemma embed_mem {m:ℕ} {U:Set ℂ} {z:ℂ} (hz:z∈U):embed m z∈cylinder m U:=by
  simpa [cylinder,plane_embed] using hz
lemma cyl_unbounded {m:ℕ} {U:Set ℂ} (hu:UnboundedNorm U):UnboundedNorm (cylinder m U):=by
  intro R
  obtain ⟨z,hz,hR⟩:=hu R
  exact ⟨embed m z,embed_mem hz,by simpa [embed_norm] using hR⟩

/-- Elementary Euclidean product facts, for arbitrary planar open sets
and arbitrary harmonic functions: connectedness of a product with a
Euclidean factor, and a harmonic function independent of that factor
has the same Laplacian. No existence/least-majorant claim is assumed. -/
structure KnownCylinderGeometry where
  connected : ∀ (m:ℕ) (U:Set ℂ),IsConnected U→IsConnected (cylinder m U)
  lift : ∀ (m:ℕ) (U:Set ℂ) (v:ℂ→ℝ),IsOpen U→HarmonicOnNhd v U→
    HarmonicOnNhd (v∘(@plane m)) (cylinder m U)

def diskPoisson (z:ℂ) (r:ℝ) (v:ℂ→ℝ):ℝ :=
  circleAverage (fun ζ=>(r^2-‖z‖^2)/‖ζ-z‖^2*v ζ) 0 r

def rad (f:ℂ→ℂ) (Conf:ConformalImage f) {m:ℕ} (X:E m) (r:ℝ) (φ:ℝ→ℝ):ℝ :=
  diskPoisson (Conf.inv (plane X)) r (fun ζ=>φ (f ζ).re)

/-- The established Brownian inputs, kept separate and general in
the conformal map, dimension and arbitrary nonnegative harmonic function.
The law is the n-dimensional Brownian exit distribution; the moments
are those of its exit time and the stopped-path maximum. The named
premises encode Burkholder (1977), BDG p=1, uniform integrability of
stopped Brownian motion, strong Markov mean value, positive harmonic
optional sampling, planar exit harmonic measure, and classical H1
radial L1 convergence/Fatou. They are explicitly typed hypotheses, not
axioms or the rank-23 majorant conclusions. -/
structure BrownianData (f:ℂ→ℂ) (b:ℝ→ℂ) (Conf:ConformalImage f) (m:ℕ) where
  exitLaw : E m→Measure (E m)
  prob : ∀ X∈cylinder m (f '' disk),IsProbabilityMeasure (exitLaw X)
  sqrtMoment : E m→ℝ≥0∞
  supMoment : E m→ℝ≥0∞
  burkholder : H1 f→∀ X∈cylinder m (f '' disk),sqrtMoment X<⊤
  bdg : ∀ X∈cylinder m (f '' disk),sqrtMoment X<⊤→supMoment X<⊤
  ui : ∀ X∈cylinder m (f '' disk),supMoment X<⊤→
    Integrable (fun Z:E m=>Z) (exitLaw X) ∧ (∫ Z:E m,Z ∂exitLaw X)=X
  markov_harmonic : ∀ v:E m→ℝ, Measurable v→(∀ Z,0≤v Z)→
    (∀ X∈cylinder m (f '' disk),Integrable v (exitLaw X))→
    HarmonicOnNhd (fun X=>∫ Z:E m,v Z ∂exitLaw X) (cylinder m (f '' disk))
  optional : ∀ (H:E m→ℝ) (φ:ℝ→ℝ),
    HarmonicOnNhd H (cylinder m (f '' disk))→Continuous φ→(∀ t,0≤φ t)→
    (∀ X∈cylinder m (f '' disk),φ (firstCoord X) ≤ H X)→
    ∀ X ∈ cylinder m (f '' disk), ∀ r : ℝ, ‖Conf.inv (plane X)‖ < r → r < 1 → rad f Conf X r φ ≤ H X
  radial_abs : H1 f→HalfTrace f b→∀ X∈cylinder m (f '' disk),
    Tendsto (fun r:ℝ=>rad f Conf X r abs) (𝓝[<] 1)
      (𝓝 (poissonCoord f b Conf abs (plane X)))
  radial_fatou : H1 f→HalfTrace f b→f 0=0→
    ∀ (φ:ℝ→ℝ),Continuous φ→(∀ t,0≤φ t)→
    (∃ M:ℝ,∀ r:ℝ,0 < r → r < 1 → rad f Conf (embed m 0) r φ≤M)→
    Integrable (fun t=>cauchy 1 t*φ (b t).re)

def KnownBrownian : Prop := ∀ f b (Conf:ConformalImage f) m,
  Nonempty (BrownianData f b Conf m)

theorem cylinder_norm (f b) (Conf:ConformalImage f) {m:ℕ}
    (B:BrownianData f b Conf m) (hf:H1 f) :
    HarmonicMajorant (cylinder m (f '' disk)) norm := by
  have hi:∀ X∈cylinder m (f '' disk),
    Integrable (fun Z:E m=>Z) (B.exitLaw X) ∧ (∫ Z:E m,Z ∂B.exitLaw X)=X:=
    fun X hX=>B.ui X hX (B.bdg X hX (B.burkholder hf X hX))
  refine ⟨fun X=>∫ Z:E m,‖Z‖ ∂B.exitLaw X,?_,?_⟩
  · exact B.markov_harmonic norm continuous_norm.measurable norm_nonneg (fun X hX=>(hi X hX).1.norm)
  · intro X hX
    have ht:=norm_integral_le_integral_norm (μ:=B.exitLaw X) (fun Z:E m=>Z)
    rwa [(hi X hX).2] at ht

def cylψ (p C:ℝ) (Conf:ConformalImage (F p C)) {m:ℕ} (X:E m):ℝ :=
  ψ p C Conf (plane X)

theorem cyl_least (J:KnownCylinderGeometry) (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) {m:ℕ} (B:BrownianData (F p C) (boundary p C) Conf m) :
    LeastMajorant (cylinder m (D p C)) (fun X=>|firstCoord X|) (cylψ p C Conf) := by
  let L:=planar_least K h Conf
  refine ⟨J.lift m (D p C) (ψ p C Conf) Conf.op L.harmonic,?_,?_⟩
  · intro X hX
    simpa [cylψ,absRe,plane_re] using L.majorizes (plane X) (show plane X∈D p C from hX)
  · intro H hH hMaj X hX
    have hlim:=B.radial_abs (F_H1 h) (family_trace h) X hX
    have hbound:‖Conf.inv (plane X)‖<1:=disk_norm (Conf.inv_maps hX)
    have hev:∀ᶠ r:ℝ in 𝓝[<] 1,rad (F p C) Conf X r abs≤H X:=by
      filter_upwards [(@self_mem_nhdsWithin ℝ _ 1 (Iio 1)),(eventually_gt_nhds hbound).filter_mono nhdsWithin_le_nhds] with r hr1 hr0
      exact B.optional H abs hH continuous_abs abs_nonneg hMaj X hX r hr0 hr1
    exact le_of_tendsto hlim hev

theorem cyl_log_threshold (J:KnownCylinderGeometry) (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) {m:ℕ} (B:BrownianData (F p C) (boundary p C) Conf m) :
    HarmonicMajorant (cylinder m (D p C)) (fun X=>Phi (firstCoord X)) ↔ 2<p := by
  constructor
  · rintro ⟨H,hH,hMaj⟩
    have hZero:embed m 0∈cylinder m (D p C):=embed_mem (D_zero p C)
    have hinv:Conf.inv (plane (embed m 0))=0:=by
      rw [plane_embed]
      have hi:=Conf.left_inv disk_zero
      simpa only [F_zero] using hi
    exact (weighted_integrable_iff h).mp (B.radial_fatou (F_H1 h) (family_trace h) (F_zero p C) Phi Phi_cont Phi_nonneg
      ⟨H (embed m 0),fun r hr hr1=>B.optional H Phi hH Phi_cont Phi_nonneg hMaj _ hZero r
        (by simpa [hinv] using hr) hr1⟩)
  · intro hp2
    obtain ⟨H,hH,hMaj⟩:=(planar_log_threshold K h Conf).mpr hp2
    refine ⟨H∘plane,J.lift m _ H Conf.op hH,?_⟩
    intro X hX
    simpa [Function.comp_def,logRe,plane_re] using hMaj (plane X) hX

theorem cyl_not_linear (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) (m:ℕ) :
    ¬LinearGrowth (cylinder m (D p C)) (cylψ p C Conf) := by
  rintro ⟨M,S,hM,hS,hb⟩
  apply XR_not_linear K h Conf
  refine ⟨M,S,hM,hS,?_⟩
  intro z hz hs
  simpa [cylψ,plane_embed,embed_norm] using hb (embed m z) (embed_mem hz) (by simpa [embed_norm] using hs)

#print axioms cylinder_norm
#print axioms cyl_least
#print axioms cyl_log_threshold
#print axioms cyl_not_linear
end Essen
