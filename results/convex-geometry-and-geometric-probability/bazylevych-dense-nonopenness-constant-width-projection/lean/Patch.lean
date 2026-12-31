import JetRules
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordinary second-order Taylor polynomial in translated affine coordinates. -/
noncomputable def taylor2 (H : E→ℝ) (u w : E) : ℝ :=
  H u+fderiv ℝ H u w+(1/2:ℝ)*D2 H u w w
noncomputable def terr (H : E→ℝ) (u w : E) : ℝ := taylor2 H u w-H (u+w)

/-- Classical multivariate Taylor estimates with bounded third derivative:
the error and its first two derivatives are O(norm^3), O(norm^2), O(norm).
No support functions or particular tangent directions in this input. -/
def TaylorPrior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (H : E→ℝ) (u : E), ContDiffAt ℝ 3 H u →
    ∃ K : ℝ, 0<K ∧ ∃ r : ℝ, 0<r ∧ ∀ w : E, ‖w‖≤r →
      ContDiffAt ℝ 2 (terr H u) w ∧
      JetBound (terr H u) w (K*‖w‖^3) (K*‖w‖^2) (K*‖w‖)

/-- Classical scaled smooth cutoff: take a fixed smooth bump on the unit
and double ball, scale its argument by b⁻¹, and use compactness to bound
its derivatives. Typed for arbitrary finite-dimensional Euclidean functions. -/
def BumpPrior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ M : ℝ, 1≤M ∧ ∀ b : ℝ, 0<b →
    ∃ χ : E→ℝ, ContDiff ℝ 2 χ ∧ (∀ w, ‖w‖≤b → χ w=1) ∧
      (∀ w, 2*b≤‖w‖ → χ w=0) ∧
      (∀ w, JetBound χ w 1 (M/b) (M/b^2))

noncomputable def mixQuad (κ : ℝ) (v z w : E) : ℝ :=
  κ*(⟪v,w⟫_ℝ*⟪z,w⟫_ℝ)

lemma mixQuad_smooth (κ : ℝ) (v z : E) : ContDiff ℝ 2 (mixQuad κ v z) := by
  unfold mixQuad
  exact contDiff_const.mul ((innerSL ℝ v).contDiff.mul (innerSL ℝ z).contDiff)

lemma unitLin_jet {v : E} (hv : ‖v‖=1) (w : E) :
    JetBound (fun x=>⟪v,x⟫_ℝ) w ‖w‖ 1 0 := by
  simpa [innerSL_apply_apply,innerSL_apply_norm,hv] using clm_jet (innerSL ℝ v) w

lemma mixQuad_jet (κ : ℝ) {v z : E} (hv : ‖v‖=1) (hz : ‖z‖=1) (w : E) :
    JetBound (mixQuad κ v z) w (|κ| * ‖w‖^2) (2*|κ| * ‖w‖) (2*|κ|) := by
  have h1 := (innerSL ℝ v).contDiff (n:=2) |>.contDiffAt (x:=w)
  have h2 := (innerSL ℝ z).contDiff (n:=2) |>.contDiffAt (x:=w)
  have h := jet_mul h1 h2 (unitLin_jet hv w) (unitLin_jet hz w)
  have h' := jet_mul (contDiffAt_const (c:=κ) (x:=w) (n:=2)) (h1.mul h2) (const_jet κ w) h
  convert h' using 1 <;> try ring
  funext w
  simp [mixQuad,innerSL_apply_apply] <;> ring

lemma zero_jet_of_eventual {f : E→ℝ} {w : E} (he : f =ᶠ[𝓝 w] (fun _=>0)) :
    ContDiffAt ℝ 2 f w ∧ JetBound f w 0 0 0 := by
  have h1 : fderiv ℝ f w=0 := by rw [he.fderiv_eq,fderiv_const_apply]
  have h2 : D2 f w=0 := by rw [D2,he.fderiv.fderiv_eq]; simp [fderiv_const_apply]
  have h0 := he.eq_of_nhds
  refine ⟨(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he,?_⟩
  exact ⟨by rw [h0]; norm_num,by rw [h1]; exact le_of_eq ContinuousLinearMap.opNorm_zero,by rw [h2]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩

/-- Genuine Taylor-cutoff construction. The only analytic inputs are the
generic Taylor remainder estimate and scaled smooth bump. In particular
the local mixed Hessian coefficient is chosen rather than assumed. -/
theorem localized_jet (PT : TaylorPrior E) (PB : BumpPrior E)
    {H : E→ℝ} {u v z : E} (hH : ContDiffAt ℝ 3 H u)
    (hv : ‖v‖=1) (hz : ‖z‖=1) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ b κ : ℝ, 0<b ∧ b≤1/4 ∧ D2 H u v z+κ≠0 ∧
      ∃ f : E→ℝ, ContDiff ℝ 2 f ∧ (∀w, JetBound f w ρ ρ ρ) ∧
        (∀ w, 2*b≤‖w‖ → f w=0) ∧
        (∀ w, ‖w‖≤b → f w=terr H u w+mixQuad κ v z w) := by
  obtain ⟨K,hK,r,hr,hT⟩ := PT H u hH
  obtain ⟨M,hM,hB⟩ := PB
  let τ := ρ/(100*(M+1))
  have hτ : 0<τ := div_pos hρ (by positivity)
  let κ := if D2 H u v z+τ=0 then -τ else τ
  have hκ : |κ|=τ := by dsimp [κ]; split <;> simp [hτ.le]
  have hκne : D2 H u v z+κ≠0 := by
    dsimp [κ]
    split
    · rename_i h; intro he; linarith
    · rename_i h; exact h
  let b := min (min (1/4:ℝ) (r/4)) (τ/(K+1))
  have hb : 0<b := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hb1 : b≤1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hb1' : b≤1 := hb1.trans (by norm_num)
  have hbr : 2*b≤r := by
    have hh : b≤r/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hKb : K*b≤τ := by
    have hh : b≤τ/(K+1) := min_le_right _ _
    have hi := (le_div_iff₀ (show 0<K+1 by positivity)).mp hh
    nlinarith
  obtain ⟨χ,hχ,hone,hzero,hχjet⟩ := hB b hb
  let f : E→ℝ := fun w=>χ w*(terr H u w+mixQuad κ v z w)
  let S := K*b+|κ|
  have hS : 0≤S := by dsimp [S]; positivity
  have hSle : S≤2*τ := by dsimp [S]; linarith
  have hfinal : 20*(M+1)*S≤ρ := by
    have h := mul_le_mul_of_nonneg_left hSle (show 0≤20*(M+1) by positivity)
    have ht : 100*(M+1)*τ=ρ := by dsimp [τ]; field_simp
    nlinarith
  have inside (w : E) (hw : ‖w‖≤2*b) : ContDiffAt ℝ 2 f w ∧ JetBound f w ρ ρ ρ := by
    obtain ⟨hs,hj⟩ := hT w (hw.trans hbr)
    have hq := (mixQuad_smooth κ v z).contDiffAt (x:=w)
    have hqj := mixQuad_jet κ hv hz w
    have hsum : JetBound (fun w=>terr H u w+mixQuad κ v z w) w
        (8*S*b^2) (4*S*b) (2*S) := by
      have hpow2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
      have hpow3 := pow_le_pow_left₀ (norm_nonneg w) hw 3
      refine (jet_add hs hq hj hqj).mono ?_ ?_ ?_
      · have h1 := mul_le_mul_of_nonneg_left hpow3 hK.le
        have h2 := mul_le_mul_of_nonneg_left hpow2 (abs_nonneg κ)
        dsimp [S]
        nlinarith [mul_nonneg (abs_nonneg κ) (sq_nonneg b)]
      · have h1 := mul_le_mul_of_nonneg_left hpow2 hK.le
        have h2 := mul_le_mul_of_nonneg_left hw (show 0≤2*|κ| by positivity)
        dsimp [S]
        nlinarith
      · have h1 := mul_le_mul_of_nonneg_left hw hK.le
        dsimp [S]
        nlinarith
    have hfj := jet_mul (hχ.contDiffAt (x:=w)) (hs.add hq) (hχjet w) hsum
    have h1eq : 1*(4*S*b)+(8*S*b^2)*(M/b)=(4+8*M)*S*b := by field_simp [hb.ne'] <;> ring
    -- The product rule uses the same two cross terms with the opposite order.
    have h1eq' : 1*(4*S*b)+(8*S*b^2)*(M/b)=(4+8*M)*S*b := h1eq
    have h2eq : 1*(2*S)+2*(M/b)*(4*S*b)+(8*S*b^2)*(M/b^2)=(2+16*M)*S := by
      field_simp [hb.ne'] <;> ring
    have hfj' : JetBound f w (8*S*b^2) ((4+8*M)*S*b) ((2+16*M)*S) := by
      change JetBound f w (1*(8*S*b^2)) (1*(4*S*b)+(8*S*b^2)*(M/b))
        (1*(2*S)+2*(M/b)*(4*S*b)+(8*S*b^2)*(M/b^2)) at hfj
      rwa [one_mul (8*S*b^2),h1eq,h2eq] at hfj
    refine ⟨hχ.contDiffAt.mul (hs.add hq),hfj'.mono ?_ ?_ ?_⟩
    · apply le_trans _ hfinal
      have hh := pow_le_pow_left₀ hb.le hb1' 2
      have h1 := mul_le_mul_of_nonneg_left hh (show 0≤8*S by positivity)
      nlinarith [mul_nonneg (show 0≤M by linarith) hS]
    · apply le_trans _ hfinal
      have h1 := mul_le_mul_of_nonneg_left hb1' (show 0≤(4+8*M)*S by positivity)
      nlinarith [mul_nonneg (show 0≤M by linarith) hS]
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hS) hfinal
  have allgood (w : E) : ContDiffAt ℝ 2 f w ∧ JetBound f w ρ ρ ρ := by
    by_cases hw : ‖w‖≤2*b
    · exact inside w hw
    · have he : f =ᶠ[𝓝 w] (fun _=>0) := by
        have hn : {x : E | 2*b<‖x‖}∈𝓝 w :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hw)
        filter_upwards [hn] with y hy
        change 2*b<‖y‖ at hy
        simp [f,hzero y hy.le]
      obtain ⟨hs,hj⟩ := zero_jet_of_eventual he
      exact ⟨hs,hj.mono hρ.le hρ.le hρ.le⟩
  refine ⟨b,κ,hb,hb1,hκne,f,contDiff_iff_contDiffAt.mpr (fun w=>(allgood w).1),
    fun w=>(allgood w).2,?_,?_⟩
  · intro w hw
    simp [f,hzero w hw]
  · intro w hw
    simp [f,hone w hw]

end Baz
