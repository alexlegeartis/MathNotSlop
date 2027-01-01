import HardyNorm
open scoped ENNReal
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

def intervalMeasure (R : ℝ) : Measure ℝ := volume.restrict (Icc (-R) R)

/-- Standard Rellich compact embedding in one dimension: a bounded subset of
W^{1,p} on a compact nondegenerate interval is totally bounded in L^p, also
for p=1 and p=infinity. Locally AC representatives are used. -/
def IntervalRellichInput : Prop :=
  ∀ (p : ℝ≥0∞) (R : ℝ) (s : Set (ℝ → ℝ)) (B : ℝ),
    1≤p → 0<R →
    (∀ f ∈ s, AbsolutelyContinuousOnInterval f (-R) R ∧
      MemLp f p (intervalMeasure R) ∧ MemLp (deriv f) p (intervalMeasure R) ∧
      pn p (intervalMeasure R) f≤B ∧ pn p (intervalMeasure R) (deriv f)≤B) →
    ∀ ε : ℝ, 0<ε → ∃ n : ℕ, ∃ u : Fin n → ℝ → ℝ,
      (∀ i, u i ∈ s) ∧ ∀ f ∈ s, ∃ i, pn p (intervalMeasure R) (f-u i)<ε

theorem pn_mono_ae {p : ℝ≥0∞} {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, |f x|≤|g x|) :
    pn p μ f≤pn p μ g := by
  apply ENNReal.toReal_mono hg.eLpNorm_ne_top
  exact eLpNorm_mono_ae (by simpa only [Real.norm_eq_abs] using h)

theorem local_weight_comparison {p : ℝ≥0∞} {W f : ℝ → ℝ}
    {R m : ℝ} (hm : 0<m) (hW : ∀ x ∈ Icc (-R) R, m≤W x)
    (hf : Measurable f) (hfm : MemLp (wn W f) p volume) :
    MemLp f p (intervalMeasure R) ∧
      pn p (intervalMeasure R) f ≤ m⁻¹*pw p W f := by
  let μ := intervalMeasure R
  let g := fun x => m⁻¹*wn W f x
  have hg : MemLp g p μ := (hfm.restrict (Icc (-R) R)).const_smul (m⁻¹)
  have he : ∀ᵐ x ∂μ, |f x|≤|g x| := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (-R) R) measurableSet_Icc] with x hx
    have hh := hW x hx
    have hpos : 0<W x := hm.trans_le hh
    simp [g,wn,abs_mul,abs_of_pos (inv_pos.mpr hm),abs_of_pos hpos]
    have h1 : (1:ℝ)≤m⁻¹*W x := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hm).mpr (by simpa)
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (f x))]
  have hh : MemLp f p μ := hg.of_le hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using he)
  refine ⟨hh,(pn_mono_ae hg he).trans ?_⟩
  unfold g
  rw [pn_scale,abs_of_pos (inv_pos.mpr hm)]
  exact mul_le_mul_of_nonneg_left (pn_restrict hfm _) (by positivity)

theorem cutoff_comparison {p : ℝ≥0∞} {W χ f : ℝ → ℝ}
    {R M : ℝ} (hM : 0<M) (hχ : Function.support χ ⊆ Icc (-R) R)
    (hW : ∀ x ∈ Icc (-R) R, |χ x*W x|≤M)
    (hf : MemLp f p (intervalMeasure R)) :
    pw p W (fun x => χ x*f x)≤M*pn p (intervalMeasure R) f := by
  let F := wn W (fun x => χ x*f x)
  have hs : Function.support F ⊆ Icc (-R) R := by
    intro x hx
    apply hχ
    change χ x ≠ 0
    intro he
    exact hx (by simp [F,wn,he])
  have he : ∀ᵐ x ∂(intervalMeasure R), |F x|≤|M*f x| := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (-R) R) measurableSet_Icc] with x hx
    have hh : F x=(χ x*W x)*f x := by simp [F,wn]; ring
    calc
      |F x| = |χ x*W x| * |f x| := by rw [hh,abs_mul]
      _ ≤ M*|f x| := mul_le_mul_of_nonneg_right (hW x hx) (abs_nonneg _)
      _ = |M*f x| := by rw [abs_mul,abs_of_pos hM]
  have hmf : MemLp (fun x => M*f x) p (intervalMeasure R) := hf.const_smul M
  have hh := pn_mono_ae hmf he
  unfold pw
  change pn p volume F ≤ _
  have hr : pn p volume F = pn p (intervalMeasure R) F := by
    unfold pn intervalMeasure
    rw [eLpNorm_restrict_eq_of_support_subset hs]
  rw [hr]
  rwa [pn_scale,abs_of_pos hM] at hh

theorem compact_cutoff_of_rellich (rellich : IntervalRellichInput) : CompactCutoffInput := by
  intro p W χ s B hp hW hWp hχ hχs hs ε hε
  obtain ⟨R,hR,hr⟩ := hχs.isBounded.exists_pos_norm_le
  have hχR : Function.support χ ⊆ Icc (-R) R := by
    intro x hx
    have hh := hr x (subset_closure hx)
    simpa [Real.norm_eq_abs,abs_le] using hh
  have hI : (Icc (-R) R).Nonempty := ⟨0,by constructor <;> linarith⟩
  obtain ⟨m,hm0,hm⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_forall_le' hW.continuousOn
    (fun x _ => hWp x)
  have hcont : Continuous (fun x => |χ x*W x|) := (hχ.mul hW).abs
  obtain ⟨y,hy,hym⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_isMaxOn hI hcont.continuousOn
  let M := 1+|χ y*W y|
  have hM : 0<M := by unfold M; positivity
  have hMb : ∀ x ∈ Icc (-R) R, |χ x*W x|≤M := by
    intro x hx
    have hh := hym hx
    change |χ x*W x|≤|χ y*W y| at hh
    unfold M; linarith
  have hb : ∀ f ∈ s, AbsolutelyContinuousOnInterval f (-R) R ∧
      MemLp f p (intervalMeasure R) ∧ MemLp (deriv f) p (intervalMeasure R) ∧
      pn p (intervalMeasure R) f≤m⁻¹*B ∧
      pn p (intervalMeasure R) (deriv f)≤m⁻¹*B := by
    intro f hf
    obtain ⟨ha,hfm,hdm,hfn,hdn⟩ := hs f hf
    obtain ⟨hfl,hfln⟩ := local_weight_comparison hm0 hm ha.cont.measurable hfm
    obtain ⟨hdl,hdln⟩ := local_weight_comparison hm0 hm (measurable_deriv f) hdm
    exact ⟨ha _ _,hfl,hdl,hfln.trans (mul_le_mul_of_nonneg_left hfn (by positivity)),
      hdln.trans (mul_le_mul_of_nonneg_left hdn (by positivity))⟩
  obtain ⟨n,u,hu,hnet⟩ := rellich p R s (m⁻¹*B) hp hR hb (ε/M) (by positivity)
  refine ⟨n,u,hu,?_⟩
  intro f hf
  obtain ⟨i,hi⟩ := hnet f hf
  have hmf : MemLp (f-u i) p (intervalMeasure R) :=
    (hb f hf).2.1.sub ((hb _ (hu i)).2.1)
  have hc := cutoff_comparison hM hχR hMb hmf
  refine ⟨i,hc.trans_lt ?_⟩
  have hh := (lt_div_iff₀ hM).mp hi
  rwa [mul_comm] at hh

end
end Jackson
