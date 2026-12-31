import CompactEnlargement

noncomputable section
namespace MaximalNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sphere_nonempty (p : EqNorm E) (hinf : ¬FiniteDimensional ℝ E) :
    (Sphere p).Nonempty := by
  have he : ∃ x : E, x ≠ 0 := by
    by_contra! h
    apply hinf
    haveI : Subsingleton E := ⟨fun x y => (h x).trans (h y).symm⟩
    infer_instance
  obtain ⟨x,hx⟩ := he
  have hp := eqNorm_pos p hx
  refine ⟨(p.val x)⁻¹ • x, ?_⟩
  change p.val ((p.val x)⁻¹ • x) = 1
  rw [p.smul, abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma not_compact_sphere (p : EqNorm E) (hinf : ¬FiniteDimensional ℝ E) :
    ¬IsCompact (Sphere p) := by
  intro hc
  obtain ⟨u,hu⟩ := sphere_nonempty p hinf
  let S : Set (ℝ × E) := Set.Icc 0 1 ×ˢ Sphere p
  have hS : IsCompact S := isCompact_Icc.prod hc
  have hm : Continuous (fun z : ℝ × E => z.1 • z.2) :=
    continuous_fst.smul continuous_snd
  have hball : {x : E | p.val x ≤ 1} = (fun z : ℝ × E => z.1 • z.2) '' S := by
    ext x; constructor
    · intro hx
      change p.val x ≤ 1 at hx
      by_cases h0 : x = 0
      · refine ⟨(0,u), ⟨⟨by norm_num,by norm_num⟩,hu⟩, ?_⟩
        simp [h0]
      · have hp := eqNorm_pos p h0
        refine ⟨(p.val x,(p.val x)⁻¹ • x),⟨⟨hp.le,hx⟩,?_⟩,?_⟩
        · change p.val ((p.val x)⁻¹ • x) = 1
          rw [p.smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
        · simp [smul_smul,mul_inv_cancel₀ hp.ne']
    · rintro ⟨⟨r,y⟩,⟨⟨hr0,hr1⟩,hy⟩,rfl⟩
      change p.val (r • y) ≤ 1
      change p.val y = 1 at hy
      rw [p.smul,abs_of_nonneg hr0,hy,mul_one]
      exact hr1
  have hcball : IsCompact {x : E | p.val x ≤ 1} := by rw [hball]; exact hS.image hm
  obtain ⟨C,hC,h⟩ := p.upper
  have hsmall : Metric.closedBall (0:E) C⁻¹ ⊆ {x : E | p.val x ≤ 1} := by
    intro x hx
    change p.val x ≤ 1
    have hnorm : ‖x‖ ≤ C⁻¹ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    exact (h x).trans (by simpa [mul_inv_cancel₀ hC.ne'] using mul_le_mul_of_nonneg_left hnorm hC.le)
  exact hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ (inv_pos.mpr hC)
    (hcball.of_isClosed_subset Metric.isClosed_closedBall hsmall))

lemma orbit_compact (p : EqNorm E) (hc : IsCompact (Isometries p)) (x : E) :
    IsCompact ((fun g : Op E => g x) '' Isometries p) := by
  apply hc.image
  apply Metric.continuous_iff.mpr
  intro g ε hε
  refine ⟨ε / (‖x‖+1), div_pos hε (by positivity), ?_⟩
  intro f hf
  rw [dist_eq_norm]
  rw [dist_eq_norm] at hf
  have h := (f-g).le_opNorm x
  change ‖f x - g x‖ ≤ ‖f-g‖ * ‖x‖ at h
  exact h.trans_lt (by nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖x‖+1)).mp hf, norm_nonneg (f-g)])

theorem compact_not_almost_transitive (p : EqNorm E) (hc : IsCompact (Isometries p))
    (hinf : ¬FiniteDimensional ℝ E) : ¬ IsAlmostTransitive p := by
  intro hat
  obtain ⟨x,hx⟩ := sphere_nonempty p hinf
  have hcomp := orbit_compact p hc x
  have heq : Sphere p = (fun g : Op E => g x) '' Isometries p := by
    ext y; constructor
    · intro hy
      have hcl : y ∈ closure ((fun g : Op E => g x) '' Isometries p) := by
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨g,hg,hnear⟩ := hat x hx y hy ε hε
        exact ⟨g x,⟨g,hg,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hnear⟩
      simpa [hcomp.isClosed.closure_eq] using hcl
    · rintro ⟨g,hg,rfl⟩
      change p.val (g x) = 1
      rw [hg.2 x]
      exact hx
  exact not_compact_sphere p hinf (heq ▸ hcomp)

theorem compact_excludes_both (p : EqNorm E) (hc : IsCompact (Isometries p))
    (hinf : ¬FiniteDimensional ℝ E) (hv : FiniteInvariantLaw (Isometries p))
    (hp : HaarProjectionLaw (Isometries p)) :
    ¬IsMaximal p ∧ ¬IsAlmostTransitive p := by
  refine ⟨?_,compact_not_almost_transitive p hc hinf⟩
  intro hm
  obtain ⟨r,hr⟩ := compact_not_maximal p hc hinf hv hp
  exact hr.ne (hm r hr.subset)

end MaximalNorm

