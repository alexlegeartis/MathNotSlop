import RangeLemma
open scoped ComplexConjugate InnerProductSpace NNReal
open ContinuousLinearMap InnerProductSpace
namespace BD
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem star_op_norm (T : Op H) : ‖star T‖=‖T‖ := by
  rw [star_eq_adjoint]
  exact LinearIsometryEquiv.norm_map _ _
/-- Identity in the self-adjoint Jordan range gives a uniform lower
bound on V, directly from the inner product of that identity with x. -/
theorem V_bounded_below (T V : Op H) (hV : star V=V)
    (h : Complex.I • (T*V-V*star T)=1) (x : H) :
    ‖x‖≤2*‖T‖*‖V x‖ := by
  have he := DFunLike.congr_fun h x
  have he' : Complex.I • (T (V x)-V (star T x))=x := he
  have hinner := congrArg (inner ℂ x) he'
  rw [inner_smul_right,inner_sub_right] at hinner
  have hs : inner ℂ x (V (star T x))=inner ℂ (V x) (star T x) := by
    rw [← adjoint_inner_right V x (star T x),← star_eq_adjoint,hV]
  rw [hs] at hinner
  have hsq : ‖x‖^2≤‖x‖*(2*‖T‖*‖V x‖) := by
    calc
      ‖x‖^2 = ‖inner ℂ x x‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖Complex.I*(inner ℂ x (T (V x))-inner ℂ (V x) (star T x))‖ := by rw [hinner]
      _ ≤ ‖inner ℂ x (T (V x))‖+‖inner ℂ (V x) (star T x)‖ := by
        rw [norm_mul,Complex.norm_I,one_mul]; exact norm_sub_le _ _
      _ ≤ ‖x‖*‖T (V x)‖+‖V x‖*‖star T x‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖x‖*(‖T‖*‖V x‖)+‖V x‖*(‖star T‖*‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_opNorm T (V x)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (le_opNorm (star T) x) (norm_nonneg _))
      _ = _ := by rw [star_op_norm]; ring
  by_cases hx : x=0
  · simp [hx]
  · by_contra! hlt
    have H := mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hx)
    rw [pow_two] at hsq
    exact (not_lt_of_ge hsq) H

/-- A self-adjoint bounded below operator is a bounded invertible
operator: closed range, trivial orthogonal complement, surjectivity,
then the Banach inverse theorem already formalized in Mathlib. -/
theorem selfAdjoint_bounded_below_unit (V : Op H) (hV : star V=V) (K : ℝ≥0)
    (h : ∀x,‖x‖≤K*‖V x‖) : IsUnit V := by
  have ha : AntilipschitzWith K V := AntilipschitzWith.of_le_mul_dist fun x y=>by
    simpa only [dist_eq_norm,map_sub] using h (x-y)
  have hinj : Function.Injective V := ha.injective
  have hcl : IsClosed (Set.range V) := ha.isClosed_range V.uniformContinuous
  have hrcl : IsClosed (V.range : Set H) := hcl
  letI : CompleteSpace V.range := hrcl.completeSpace_coe
  have hk : V.ker=⊥ := LinearMap.ker_eq_bot.mpr hinj
  have ho : V.rangeᗮ=⊥ := by
    rw [ContinuousLinearMap.orthogonal_range,← star_eq_adjoint,hV,hk]
  have hr : V.range=⊤ := Submodule.orthogonal_eq_bot_iff.mp ho
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj,LinearMap.range_eq_top.mp hr⟩

theorem V_invertible (T V : Op H) (hV : star V=V)
    (h : Complex.I • (T*V-V*star T)=1) : IsUnit V := by
  let K : ℝ≥0 := ⟨2*‖T‖,by positivity⟩
  apply selfAdjoint_bounded_below_unit V hV K
  intro x
  exact V_bounded_below T V hV h x
end
end BD
