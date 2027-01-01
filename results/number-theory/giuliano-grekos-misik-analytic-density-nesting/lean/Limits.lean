import Core

open Filter Set Real
open scoped Topology
namespace Density

noncomputable section

def Upper {ι : Type*} (l : Filter ι) (f : ι→ℝ) (x : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ i in l, f i≤x+ε
def Lower {ι : Type*} (l : Filter ι) (f : ι→ℝ) (x : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ i in l, x-ε≤f i

theorem upper_iff {ι : Type*} {l : Filter ι} [NeBot l] {f : ι→ℝ} {x : ℝ}
    (h : ∀ᶠ i in l, 0≤f i ∧ f i≤1) :
    Upper l f x ↔ limsup f l≤x := by
  rw [limsup_le_iff' (isCoboundedUnder_le_of_eventually_le l (h.mono fun _ h => h.1))
    (show l.IsBoundedUnder (· ≤ ·) f from ⟨1,h.mono fun _ h => h.2⟩)]
  unfold Upper
  constructor
  · intro hu y hy
    simpa using hu (y-x) (sub_pos.mpr hy)
  · intro hu ε hε
    exact hu (x+ε) (by linarith)

theorem lower_iff {ι : Type*} {l : Filter ι} [NeBot l] {f : ι→ℝ} {x : ℝ}
    (h : ∀ᶠ i in l, 0≤f i ∧ f i≤1) :
    Lower l f x ↔ x≤liminf f l := by
  rw [le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le l (h.mono fun _ h => h.2))
    (show l.IsBoundedUnder (· ≥ ·) f from ⟨0,h.mono fun _ h => h.1⟩)]
  unfold Lower
  constructor
  · intro hl y hy
    have hh := hl (x-y) (sub_pos.mpr hy)
    convert hh using 1 <;> ring
  · intro hl ε hε
    exact hl (x-ε) (by linarith)

theorem pos_eventually : ∀ᶠ t : ℝ in posZero, 0<t := self_mem_nhdsWithin

theorem mul_posZero (c : ℝ) (hc : 0<c) :
    Tendsto (fun t : ℝ => c*t) posZero posZero := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,pos_eventually.mono (fun t ht => mul_pos hc ht)⟩
  have hh : Tendsto (fun t : ℝ => c*t) (𝓝 (0:ℝ)) (𝓝 (c*0)) :=
    (continuous_const.mul continuous_id).continuousAt
  rw [mul_zero] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem constant_mul_zero (c : ℝ) : Tendsto (fun t : ℝ => c*t) posZero (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => c*t) (𝓝 (0:ℝ)) (𝓝 (c*0)) :=
    (continuous_const.mul continuous_id).continuousAt
  rw [mul_zero] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem eventually_pos_radius {p : ℝ→Prop} (h : ∀ᶠ t in posZero, p t) :
    ∃ δ>0, ∀ t, 0<t → t<δ → p t := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨δ,hδ,fun t ht htd => hh ⟨?_,ht⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact htd

theorem pos_small (δ : ℝ) (hδ : 0<δ) : ∀ᶠ t in posZero, t<δ :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)

def SmallUpper (f g : ℝ→ℝ) : Prop :=
  ∀ ε>0, ∃ c>0, ∀ᶠ t in posZero, f t≤g (c*t)+ε

theorem SmallUpper.transfer {f g : ℝ→ℝ} (hfg : SmallUpper f g) {x : ℝ}
    (hu : Upper posZero g x) : Upper posZero f x := by
  intro ε hε
  obtain ⟨c,hc,hh⟩ := hfg (ε/2) (by positivity)
  have hg := (mul_posZero c hc).eventually (hu (ε/2) (by positivity))
  filter_upwards [hh,hg] with t ht ht'
  linarith

theorem upper_Q {C : Clock} {a : ℕ→ℝ} (ha : UnitSeq a) :
    Upper posZero (Q C a) (limsup (Q C a) posZero) :=
  (upper_iff (pos_eventually.mono fun t ht =>
    ⟨(Q_bounds C a ha t ht).1,
      (Q_bounds C a ha t ht).2.trans (survival_le_one C t ht.le 0)⟩)).mpr le_rfl

theorem upper_Delta {C : Clock} {a : ℕ→ℝ} (ha : UnitSeq a) :
    Upper posZero (Delta C a) (limsup (Delta C a) posZero) :=
  (upper_iff (pos_eventually.mono fun t ht => Delta_bounds C a ha t ht)).mpr le_rfl

theorem lower_Delta {C : Clock} {a : ℕ→ℝ} (ha : UnitSeq a) :
    Lower posZero (Delta C a) (liminf (Delta C a) posZero) :=
  (lower_iff (pos_eventually.mono fun t ht => Delta_bounds C a ha t ht)).mpr le_rfl

theorem Q_one_tendsto (C : Clock) : Tendsto (Q C oneSeq) posZero (𝓝 1) := by
  have hh : Tendsto (fun t : ℝ => exp (-t*C.H 0)) (𝓝 0)
      (𝓝 (exp (-(0:ℝ)*C.H 0))) := (by fun_prop : Continuous (fun t : ℝ => exp (-t*C.H 0))).continuousAt
  simp at hh
  apply (hh.mono_left (show posZero≤𝓝 0 from nhdsWithin_le_nhds)).congr'
  filter_upwards [pos_eventually] with t ht
  simpa only [survival,neg_mul] using (Q_one C t ht).symm

/-- Convert an eventual upper bound of a complementary density into a
    lower bound of the original density, when their sum tends to one. -/
theorem upper_compl_to_lower {ι : Type*} {l : Filter ι} {f g : ι→ℝ}
    (h : Tendsto (fun i => f i+g i) l (𝓝 1)) (x : ℝ) (hu : Upper l g (1-x)) :
    Lower l f x := by
  intro ε hε
  have hsum : ∀ᶠ i in l, 1-ε/2 < f i+g i := h.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hsum,hu (ε/2) (by positivity)] with i hi hi'
  linarith

theorem lower_to_upper_compl {ι : Type*} {l : Filter ι} {f g : ι→ℝ}
    (h : Tendsto (fun i => f i+g i) l (𝓝 1)) (x : ℝ) (hl : Lower l f x) :
    Upper l g (1-x) := by
  intro ε hε
  have hsum : ∀ᶠ i in l, f i+g i < 1+ε/2 := h.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hsum,hl (ε/2) (by positivity)] with i hi hi'
  linarith

end
end Density
