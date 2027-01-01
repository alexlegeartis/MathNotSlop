import TransportBound
namespace BM
open Finset
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem frob_bridge {ι : Type} [Fintype ι] (b : ι → V) (hb : ∀ i, ‖b i‖ = 1)
    (A B : End V) :
    Real.sqrt (∑ i, ‖A (b i) - B (b i)‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι : ℝ) * dist A B := by
  have h : (∑ i, ‖A (b i) - B (b i)‖ ^ 2) ≤
      ∑ _i : ι, ‖A - B‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [ContinuousLinearMap.sub_apply, hb i, mul_one] using
      (A-B).le_opNorm (b i)
  apply (Real.sqrt_le_sqrt h).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

end BM
namespace BM
open MeasureTheory Metric
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem frob_gap {ι : Type} [Fintype ι] (b : ι → V) (hb : ∀ i, ‖b i‖ = 1)
    {μ : Measure V} [IsFiniteMeasure μ] (hc : CompactCarrier μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ (Orth : Set (End V)), ∃ B ∈ symGroup μ,
      c * Real.sqrt (∑ i, ‖A (b i) - B (b i)‖ ^ 2) ≤ p μ A := by
  obtain ⟨c, hc0, h⟩ := symmetry_bound hc
  have hg : IsCompact (symGroup μ) := by
    rw [symGroup_zero hc]
    exact orth_compact.inter_right (isClosed_eq (p_cont hc) continuous_const)
  have hn : (symGroup μ).Nonempty := by
    rw [symGroup_zero hc]
    exact ⟨1,one_orth,p_one μ⟩
  let d := Real.sqrt (Fintype.card ι : ℝ)
  have hd : 0 < d + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  refine ⟨c / (d+1), div_pos hc0 hd, ?_⟩
  intro A hA
  obtain ⟨B,hB,hAB⟩ := hg.exists_infDist_eq_dist hn A
  refine ⟨B,hB,?_⟩
  have he := h A hA
  rw [hAB] at he
  have hf := frob_bridge b hb A B
  apply le_trans _ he
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc0.le
  exact hf.trans (by dsimp [d]; nlinarith [dist_nonneg (x := A) (y := B)])
end BM
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

abbrev Rn (n:ℕ) := EuclideanSpace ℝ (Fin n)

def matrixFrob {n:ℕ} (A B:End (Rn n)) : ℝ :=
  Real.sqrt (∑i:Fin n,∑j:Fin n,
    ((A (EuclideanSpace.basisFun (Fin n) ℝ i)) j-(B (EuclideanSpace.basisFun (Fin n) ℝ i)) j)^2)

theorem matrixFrob_eq {n:ℕ} (A B:End (Rn n)) :
    matrixFrob A B=Real.sqrt (∑i:Fin n,
      ‖A (EuclideanSpace.basisFun (Fin n) ℝ i)-B (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2) := by
  unfold matrixFrob
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

def matrixFrobDist {n:ℕ} (A:End (Rn n)) (G:Set (End (Rn n))):ℝ:=
  sInf (Set.range fun B:G=>matrixFrob A B.val)

/-- Literally the Frobenius norm of the matrix in the standard
Euclidean coordinate basis, as in the pinned paper's statement. -/
theorem euclidean_wasserstein_separation (n:ℕ) (μ:Measure (Rn n)) [IsProbabilityMeasure μ]
    (hc:CompactCarrier μ) :
    ∃c:ℝ,0<c ∧ ∀A∈(Orth:Set (End (Rn n))),
      c*matrixFrobDist A (symGroup μ)≤W1 (Measure.map A μ) μ := by
  let b:=EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨c,hc0,h⟩:=frob_gap b (fun i=>b.orthonormal.norm_eq_one i) hc
  refine ⟨c,hc0,?_⟩
  intro A hA
  obtain ⟨B,hB,hAB⟩:=h A hA
  have hb:BddBelow (Set.range fun B:symGroup μ=>matrixFrob A B.val):=
    ⟨0,by rintro _ ⟨x,rfl⟩; exact Real.sqrt_nonneg _⟩
  have hfd:matrixFrobDist A (symGroup μ)≤matrixFrob A B:=
    csInf_le hb (mem_range_self (⟨B,hB⟩:symGroup μ))
  rw [W1_symm]
  refine (mul_le_mul_of_nonneg_left hfd hc0.le).trans ?_
  rw [matrixFrob_eq]
  exact hAB.trans (p_le_W1 hc A)

/-- Exact ambient dimension statement for the note. -/
theorem euclidean_heart (n:ℕ) (K:Set (Rn n))
    (hK:IsCompact K) (hconv:Convex ℝ K) (hi:(interior K).Nonempty) :
    affineSpan ℝ (heart K)=AffineSubspace.mk' (center K) (mirrorSpan K)ᗮ ∧
    (∃r:ℝ,0<r ∧ ∀x∈(mirrorSpan K)ᗮ,‖x‖≤r→center K+x∈heart K) ∧
    n-Module.finrank ℝ (affineSpan ℝ (heart K)).direction=Module.finrank ℝ (mirrorSpan K) := by
  exact ⟨(heart_affine_hull K hK hconv hi).1,(heart_affine_hull K hK hconv hi).2,
          by simpa [Rn] using heart_codimension K hK hconv hi⟩

/-- Remark 2.5 in the precise finite-dimensional Euclidean formulation:
given codimension m, there are m independent unit mirror directions,
with the required folding each equal to the centroid coordinate. -/
theorem euclidean_remark2_5 (n m:ℕ) (K:Set (Rn n))
    (hK:IsCompact K) (hconv:Convex ℝ K) (hi:(interior K).Nonempty)
    (hm:n-Module.finrank ℝ (affineSpan ℝ (heart K)).direction=m) :
    ∃f:Fin m→Rn n,LinearIndependent ℝ f ∧∀i,
      f i∈mirrorNormals K ∧ threshold K (f i)=⟪f i,center K⟫ := by
  have hm':Module.finrank ℝ (Rn n)-Module.finrank ℝ (affineSpan ℝ (heart K)).direction=m:=by
    simpa [Rn] using hm
  rw [←hm']
  exact brasco_magnanini_remark2_5 K hK hconv hi

end
end BM
