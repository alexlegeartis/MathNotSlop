import SafeOpen

namespace EMS
open Set Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hTan (n : ℕ) : ℝ := Real.sqrt (1-(t n)^2)
lemma hTan_sq (n : ℕ) : (hTan n)^2=1-(t n)^2 := by
  have ht := t_bound n
  have ht2 : (t n)^2≤(1/8:ℝ)^2 := (sq_le_sq).mpr (by simpa using ht)
  exact Real.sq_sqrt (by nlinarith)
lemma hTan_pos_sq (n : ℕ) : 0<(hTan n)^2 := by
  have ht := t_bound n
  have ht2 : (t n)^2≤(1/8:ℝ)^2 := (sq_le_sq).mpr (by simpa using ht)
  rw [hTan_sq]; nlinarith

namespace Axes
variable (A : Axes ι)

/-- Explicit mutually distinct tangent centres, without selection of
uncountably many unit directions. The second-coordinate gap is exactly
one and the fourth-coordinate component is positive. -/
noncomputable def lowerTan (u : ℝ) (n : ℕ) : E ι := A.v (t n) 0 u (hTan n)
noncomputable def upperTan (u : ℝ) (n : ℕ) : E ι := A.v u 1 (t n) (hTan n)

lemma lowerTan_p (u s : ℝ) (n : ℕ) : dist (A.lowerTan u n) (A.p s)^2=1+(u-s)^2 := by
  rw [lowerTan,p,A.v_dist_sq]
  nlinarith [hTan_sq n]
lemma upperTan_q (u s : ℝ) (n : ℕ) : dist (A.upperTan u n) (A.q s)^2=1+(u-s)^2 := by
  rw [upperTan,q,A.v_dist_sq]
  nlinarith [hTan_sq n]
lemma lowerTan_other (u s : ℝ) (n : ℕ) : 1<dist (A.q s) (A.lowerTan u n) := by
  apply (sq_lt_sq₀ (by norm_num) dist_nonneg).mp
  rw [lowerTan,q,A.v_dist_sq]
  nlinarith [hTan_pos_sq n,sq_nonneg (s-t n),sq_nonneg u]
lemma upperTan_other (u s : ℝ) (n : ℕ) : 1<dist (A.p s) (A.upperTan u n) := by
  apply (sq_lt_sq₀ (by norm_num) dist_nonneg).mp
  rw [upperTan,p,A.v_dist_sq]
  nlinarith [hTan_pos_sq n,sq_nonneg u,sq_nonneg (s-t n)]
lemma lowerTan_self (u : ℝ) (n : ℕ) : A.p u∈Metric.closedBall (A.lowerTan u n) 1 := by
  rw [Metric.mem_closedBall,dist_comm (A.p u)]
  apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
  rw [A.lowerTan_p]; ring_nf; norm_num
lemma upperTan_self (u : ℝ) (n : ℕ) : A.q u∈Metric.closedBall (A.upperTan u n) 1 := by
  rw [Metric.mem_closedBall,dist_comm (A.q u)]
  apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
  rw [A.upperTan_q]; ring_nf; norm_num
lemma lowerTan_inj (u : ℝ) : Function.Injective (A.lowerTan u) := by
  intro m n h
  have he := congrArg (fun z : E ι=>z A.i0) h
  exact t_injective (by simpa [lowerTan] using he)
lemma upperTan_inj (u : ℝ) : Function.Injective (A.upperTan u) := by
  intro m n h
  have he := congrArg (fun z : E ι=>z A.i2) h
  exact t_injective (by simpa [upperTan] using he)
lemma lowerTan_safe {u : ℝ} (hu : A.p u∉A.witness) (n : ℕ) : A.Safe (A.lowerTan u n) := by
  intro a ha
  rcases ha with ⟨s,rfl⟩|⟨s,hs,rfl⟩
  · have hne : u≠nodeT s := fun h=>hu (h ▸ A.lower_mem_witness s)
    apply (sq_lt_sq₀ (by norm_num) dist_nonneg).mp
    rw [dist_comm (A.p (nodeT s)),A.lowerTan_p]
    have hp : 0<(u-nodeT s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  · exact A.lowerTan_other u s n
lemma upperTan_safe {u : ℝ} (hu : A.q u∉A.witness) (n : ℕ) : A.Safe (A.upperTan u n) := by
  intro a ha
  rcases ha with ⟨s,rfl⟩|⟨s,hs,rfl⟩
  · exact A.upperTan_other u (nodeT s) n
  · have hne : u≠s := fun h=>hu (h ▸ A.upper_mem_witness hs)
    apply (sq_lt_sq₀ (by norm_num) dist_nonneg).mp
    rw [dist_comm (A.q s),A.upperTan_q]
    have hp : 0<(u-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith

noncomputable def lowerSpecial : Set (E ι) :=
  range (fun z : ℕ×ℕ=>A.lowerTan (t z.1) z.2) ∪ range (A.lowerTan 0)
noncomputable def upperSpecial : Set (E ι) := range (fun z : Word×ℕ=>A.upperTan (lo z.1) z.2)
noncomputable def special : Set (E ι) := A.lowerSpecial∪A.upperSpecial
lemma special_countable : A.special.Countable :=
  ((countable_range _).union (countable_range _)).union (countable_range _)
lemma lowerTan_special {u : ℝ} (hu : u∈lowerCompact) (n : ℕ) : A.lowerTan u n∈A.special := by
  change u=0 ∨ u∈range t at hu
  rcases hu with rfl|⟨k,rfl⟩
  · exact Or.inl (Or.inr (mem_range_self n))
  · exact Or.inl (Or.inl ⟨(k,n),rfl⟩)
lemma upperTan_special {u : ℝ} (hu : u∈range lo) (n : ℕ) : A.upperTan u n∈A.special := by
  obtain ⟨w,rfl⟩ := hu
  exact Or.inr ⟨(w,n),rfl⟩

/-- All exceptional compact-envelope points have infinitely many safe
centres from the same countable special family. -/
theorem extra_infinite {x : E ι} (hx : x∈A.wholeCompact\A.witness) :
    (At (A.special∩{c | A.Safe c}) x).Infinite := by
  rcases A.extra_subset hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · exact (infinite_range_of_injective (A.lowerTan_inj u)).mono (by
      rintro c ⟨n,rfl⟩
      exact ⟨⟨A.lowerTan_special hu n,A.lowerTan_safe hx.2 n⟩,A.lowerTan_self u n⟩)
  · exact (infinite_range_of_injective (A.upperTan_inj u)).mono (by
      rintro c ⟨n,rfl⟩
      exact ⟨⟨A.upperTan_special hu n,A.upperTan_safe hx.2 n⟩,A.upperTan_self u n⟩)

end Axes
end EMS
