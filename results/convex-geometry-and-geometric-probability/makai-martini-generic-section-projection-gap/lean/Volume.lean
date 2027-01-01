import Closed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
open scoped Topology BigOperators ENNReal
open Set Metric Filter TopologicalSpace MeasureTheory
namespace MM
noncomputable section
/-- Schneider, Convex Bodies, 1993, Theorem 1.8.16 (including lower-dimensional
    compact convex sets). Norm-equivalent Hausdorff metrics have the same limits. -/
def VolumeContinuity : Prop :=
  ∀ (k : ℕ) (Qn : ℕ → HC k) (Q : HC k),
    (∀ n, Convex ℝ (Qn n : Set (V k))) → Convex ℝ (Q : Set (V k)) →
    Tendsto Qn atTop (𝓝 Q) →
    Tendsto (fun n => vol (Qn n : Set (V k))) atTop (𝓝 (vol (Q : Set (V k))))
lemma vol_mono {d} {s t : Set (V d)} (h : s ⊆ t) (ht : IsCompact t) : vol s ≤ vol t :=
  measureReal_mono h ht.measure_lt_top.ne
lemma vol_open_pos {d} {s t : Set (V d)} (hs : IsOpen s) (hne : s.Nonempty)
    (ht : IsCompact t) (hsub : s ⊆ t) : 0 < vol s := by
  unfold vol Measure.real
  exact ENNReal.toReal_pos (hs.measure_ne_zero volume hne)
    (measure_ne_top_of_subset hsub ht.measure_lt_top.ne)
lemma body_vol_pos {d} {Q : HC d} (hQ : Body Q) : 0 < vol (Q : Set (V d)) :=
  (vol_open_pos isOpen_interior hQ.2.2 Q.isCompact interior_subset).trans_le
    (vol_mono interior_subset Q.isCompact)
lemma vol_strict {d} {C : Set (V d)} {Q : HC d} (hC : IsCompact C)
    (hQ : Body Q) (hsub : C ⊆ (Q : Set (V d))) (hne : C ≠ (Q : Set (V d))) :
    vol C < vol (Q : Set (V d)) := by
  let U := interior (Q : Set (V d)) \ C
  have hopen : IsOpen U := isOpen_interior.sdiff hC.isClosed
  have hneU : U.Nonempty := by
    by_contra hn
    have hh : interior (Q : Set (V d)) ⊆ C := by
      intro x hx
      by_contra hxc
      exact hn ⟨x,hx,hxc⟩
    have hc := closure_minimal hh hC.isClosed
    rw [hQ.2.1.closure_interior_eq_closure_of_nonempty_interior hQ.2.2,
      Q.isCompact.isClosed.closure_eq] at hc
    exact hne (Subset.antisymm hsub hc)
  have hUQ : U ⊆ (Q : Set (V d)) := fun _ hx => interior_subset hx.1
  have hpos := vol_open_pos hopen hneU Q.isCompact hUQ
  have ht : (volume : Measure (V d)) ((Q : Set (V d)) \ C) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset Q.isCompact.measure_lt_top.ne
  have hmono : vol U ≤ vol ((Q : Set (V d)) \ C) :=
    measureReal_mono (fun _ hx => ⟨interior_subset hx.1,hx.2⟩) ht
  have he : vol ((Q : Set (V d)) \ C) = vol (Q : Set (V d)) - vol C :=
    measureReal_sdiff hsub hC.isClosed.measurableSet Q.isCompact.measure_lt_top.ne
  linarith
lemma vol_ne_imp_nonempty {d} {C : Set (V d)} (h : 0 < vol C) : C.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
  simp [vol] at h
def cutProjC {d k} (K : HC d) (f : Fin k → V d) (η : V d) (b : ℝ)
    (hne : (project f '' cut (K : Set (V d)) η b).Nonempty) : HC k :=
  ⟨⟨_,proj_cut_compact K f η b⟩,hne⟩
@[simp] lemma cutProjC_set {d k} (K : HC d) (f : Fin k → V d) (η : V d) (b : ℝ)
    (hne : (project f '' cut (K : Set (V d)) η b).Nonempty) :
    (cutProjC K f η b hne : Set (V k)) = project f '' cut (K : Set (V d)) η b := rfl
def comparison (n : ℕ) : ℝ := (n:ℝ)/((n:ℝ)+1)
lemma comp_nonneg (n : ℕ) : 0 ≤ comparison n := by unfold comparison; positivity
lemma comp_lt (n : ℕ) : comparison n < 1 := by
  unfold comparison
  apply (div_lt_iff₀ (by positivity)).2
  linarith
lemma comp_limit : Tendsto comparison atTop (𝓝 1) := by
  exact tendsto_natCast_div_add_atTop (1:ℝ)
lemma uniform_gap {d k} (vol_cont : VolumeContinuity) {K : HC d}
    (hK : Body K) (hgood : Good K) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ (f : Fin k → V d) (η : V d) (b : ℝ), onFrame f → unit η →
        vol (project f '' cut (K : Set (V d)) η b) ≤ c*vol (project f '' (K : Set (V d))) := by
  by_contra h
  have hfails : ∀ n : ℕ, ∃ (f : Fin k → V d) (η : V d) (b : ℝ),
      onFrame f ∧ unit η ∧
      comparison n * vol (project f '' (K : Set (V d))) <
        vol (project f '' cut (K : Set (V d)) η b) := by
    intro n
    by_contra hh
    push Not at hh
    exact h ⟨comparison n, comp_nonneg n,comp_lt n,hh⟩
  choose fn ηn bn hf hη hgap using hfails
  have hpos : ∀ n, 0 < vol (project (fn n) '' cut (K : Set (V d)) (ηn n) (bn n)) :=
    fun n => (mul_nonneg (comp_nonneg n) (vol_nonneg _)).trans_lt (hgap n)
  have hne : ∀ n, (project (fn n) '' cut (K : Set (V d)) (ηn n) (bn n)).Nonempty :=
    fun n => vol_ne_imp_nonempty (hpos n)
  let An : ℕ → HC k := fun n => cutProjC K (fn n) (ηn n) (bn n) (hne n)
  have hoff : ∀ n, ∃ y ∈ (K : Set (V d)), dot (ηn n) y = bn n := by
    intro n
    obtain ⟨z,⟨y,hy,_⟩⟩ := hne n
    exact ⟨y,hy.1,hy.2⟩
  obtain ⟨f,η,b,ψ,hframe,hunit,hψ,hflim,hηlim,hblim⟩ :=
    params_subseq K.isCompact fn ηn bn hf hη hoff
  let box : Set (V k) := (fun p : (Fin k → V d) × V d => project p.1 p.2) ''
      ({f : Fin k → V d | onFrame f} ×ˢ (K : Set (V d)))
  have hbox : IsCompact box := (compact_frame.prod K.isCompact).image continuous_project
  have hsub : ∀ n, (An n : Set (V k)) ⊆ box := by
    intro n z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨(fn n,y),⟨hf n,hy.1⟩,rfl⟩
  obtain ⟨A,hA,χ,hχ,hAlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hbox).tendsto_subseq
    (x:=An ∘ ψ) (fun n => hsub (ψ n))
  let θ := ψ ∘ χ
  have hθ : StrictMono θ := hψ.comp hχ
  have hf' : Tendsto (fn ∘ θ) atTop (𝓝 f) := hflim.comp hχ.tendsto_atTop
  have hη' : Tendsto (ηn ∘ θ) atTop (𝓝 η) := hηlim.comp hχ.tendsto_atTop
  have hb' : Tendsto (bn ∘ θ) atTop (𝓝 b) := hblim.comp hχ.tendsto_atTop
  have hA' : Tendsto (An ∘ θ) atTop (𝓝 A) := hAlim
  let Q := projC f K
  have hQ : Body Q := proj_body hK hframe
  have hQlim := tend_projC_fixed K hf'
  have hsubA : (A : Set (V k)) ⊆ project f '' cut (K : Set (V d)) η b := by
    intro z hz
    obtain ⟨zn,hzn,hzlim⟩ := approx hA' hz
    exact proj_cut_limit tendsto_const_nhds hf' hη' hb' hzlim hzn
  have hAnconv : ∀ n, Convex ℝ (An (θ n) : Set (V k)) :=
    fun n => proj_cut_convex hK _ _ _
  have hAconv := convex_limit hA' hAnconv
  have hvA := vol_cont k (An ∘ θ) A hAnconv hAconv hA'
  have hvQ := vol_cont k (fun n => projC (fn (θ n)) K) Q
    (fun n => (proj_body hK (hf (θ n))).2.1) hQ.2.1 hQlim
  have hleft := (comp_limit.comp hθ.tendsto_atTop).mul hvQ
  have hle : vol (Q : Set (V k)) ≤ vol (A : Set (V k)) := by
    have hh : ∀ n, comparison (θ n) * vol (projC (fn (θ n)) K : Set (V k)) ≤
        vol (An (θ n) : Set (V k)) := fun n => (hgap (θ n)).le
    simpa using le_of_tendsto_of_tendsto' hleft hvA hh
  have hAQ : (A : Set (V k)) ⊆ (Q : Set (V k)) :=
    hsubA.trans (proj_cut_subset K f η b)
  have hEq : (A : Set (V k)) = (Q : Set (V k)) := by
    by_contra hn
    exact (not_lt_of_ge hle) (vol_strict A.isCompact hQ hAQ hn)
  have he : Equality (K : Set (V d)) f η b := by
    apply Subset.antisymm
    · exact proj_cut_subset K f η b
    · rw [← projC_set,← hEq]
      exact hsubA
  exact (good_no_bad hgood hk) ⟨f,η,b,hframe,hunit,he⟩
end
end MM
