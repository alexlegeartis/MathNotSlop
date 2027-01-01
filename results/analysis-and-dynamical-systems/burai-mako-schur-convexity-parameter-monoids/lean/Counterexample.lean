import Realization
open Set Filter Topology
open scoped ContDiff
namespace BM
noncomputable section

/-- The example in the note, including a=0 where it is precisely {0,1}. -/
def geometricMonoid (a : ℝ) : Set ℝ := insert 0 (range (fun n : ℕ=>a^n))

lemma geometric_monoid {a : ℝ} (ha : 0≤a) (ha1 : a<1) : Monoid01 (geometricMonoid a) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    rcases (mem_insert_iff.mp hq) with h|h
    · rw [h]; exact ⟨le_rfl,zero_le_one⟩
    · obtain ⟨n,rfl⟩ := h
      exact ⟨pow_nonneg ha _,pow_le_one₀ ha ha1.le⟩
  · apply mem_insert_of_mem
    exact ⟨0,pow_zero _⟩
  · intro q hq r hr
    rcases (mem_insert_iff.mp hq) with rfl|hq
    · rw [zero_mul]; exact mem_insert _ _
    · rcases (mem_insert_iff.mp hr) with rfl|hr
      · rw [mul_zero]; exact mem_insert _ _
      · obtain ⟨n,rfl⟩ := hq
        obtain ⟨m,rfl⟩ := hr
        exact mem_insert_of_mem _ ⟨n+m,pow_add _ _ _⟩
lemma geometric_closed {a : ℝ} (ha : 0≤a) (ha1 : a<1) : IsClosed (geometricMonoid a) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).isCompact_insert_range.isClosed
lemma geometric_a (a : ℝ) : a∈geometricMonoid a := mem_insert_of_mem _ ⟨1,pow_one _⟩

lemma geometric_omits {a : ℝ} (ha : 0≤a) (ha1 : a<1) :
    (1+a)/2∉geometricMonoid a := by
  intro h
  rcases mem_insert_iff.mp h with he|he
  · linarith
  · obtain ⟨n,hn⟩ := he
    change a^n = (1+a)/2 at hn
    cases n with
    | zero => rw [pow_zero] at hn; linarith
    | succ n =>
      have H : a^(n+1)≤a := by
        rw [pow_succ]
        exact mul_le_of_le_one_left ha (pow_le_one₀ ha ha1.le)
      rw [hn] at H
      linarith

lemma weights_closed {f : Pair→ℝ} (hf : Sym f) (hcl : IsClosed (params f)) :
    IsClosed (weightSet f) := by
  have E : weightSet f=Icc 0 1 ∩ (fun t : ℝ=>|2*t-1|) ⁻¹' params f := by
    ext t
    exact weight_exact hf
  rw [E]
  exact isClosed_Icc.inter (hcl.preimage (by fun_prop))

lemma weight_abs_lt_one {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : |2*t-1|<1 := by
  exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

lemma geometric_weight_failure {f : Pair→ℝ} (hf : Sym f) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (he : params f=geometricMonoid |2*t-1|) :
    t∈weightSet f ∧ ¬ Icc (0:ℝ) 1⊆closure (weightSet f) := by
  let a := |2*t-1|
  have ha : 0≤a := abs_nonneg _
  have ha1 : a<1 := weight_abs_lt_one ht
  have hclosed : IsClosed (weightSet f) := weights_closed hf (he ▸ geometric_closed ha ha1)
  refine ⟨(weight_exact hf).2 ⟨⟨ht.1.le,ht.2.le⟩,?_⟩,?_⟩
  · rw [he]; exact geometric_a _
  · intro H
    let q := (1+a)/2
    let s := (1+q)/2
    have hq : 0<q := by unfold q; linarith
    have hq1 : q<1 := by unfold q; linarith
    have hs : s∈Icc (0:ℝ) 1 := ⟨by unfold s; linarith,by unfold s; linarith⟩
    have Hs := H hs
    rw [hclosed.closure_eq] at Hs
    have H' := ((weight_exact hf).mp Hs).2
    have E : |2*s-1|=q := by
      rw [show 2*s-1=q by unfold s; ring,abs_of_pos hq]
    rw [E,he] at H'
    exact geometric_omits ha ha1 H'

/-- The original density question is false at every interior weight, even for
bounded smooth symmetric functions on the real line squared. -/
theorem density_counterexample (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ ContDiff ℝ ∞ f ∧
      t∈weightSet f ∧ ¬ Icc (0:ℝ) 1⊆closure (weightSet f) := by
  obtain ⟨f,hs,hb,hsm,he⟩ := smooth_realization
    (geometric_monoid (abs_nonneg _) (weight_abs_lt_one ht))
    (geometric_closed (abs_nonneg _) (weight_abs_lt_one ht))
  exact ⟨f,hs,hb,hsm,geometric_weight_failure hs ht he⟩

theorem density_counterexample_lipschitz (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ LipschitzWith 2 f ∧
      t∈weightSet f ∧ ¬ Icc (0:ℝ) 1⊆closure (weightSet f) := by
  obtain ⟨f,hs,hb,hsm,he⟩ := lipschitz_realization
    (geometric_monoid (abs_nonneg _) (weight_abs_lt_one ht))
    (geometric_closed (abs_nonneg _) (weight_abs_lt_one ht))
  exact ⟨f,hs,hb,hsm,geometric_weight_failure hs ht he⟩
end
end BM
