import Sharp

noncomputable section
namespace Lassak

/-- All triples in the Euclidean unit disk have perimeter at most
3√3 by the exact three-point sum-of-squares identity. -/
theorem euclid_perimeter_upper (v:Vertices 2)(hv:∀ i,euclidGauge.length (v i)≤1):
    perimeter euclidGauge v≤3*Real.sqrt 3:=by
  have Hsq (i:Fin 3):ell euclidGauge v i^2=(edge v i 0)^2+(edge v i 1)^2:=by
    exact Real.sq_sqrt (by positivity)
  have h0: v 0 0^2+v 0 1^2≤1:=(euclid_ball_iff _).mp (hv 0)
  have h1: v 1 0^2+v 1 1^2≤1:=(euclid_ball_iff _).mp (hv 1)
  have h2: v 2 0^2+v 2 1^2≤1:=(euclid_ball_iff _).mp (hv 2)
  have Hsum:ell euclidGauge v 0^2+ell euclidGauge v 1^2+ell euclidGauge v 2^2≤9:=by
    rw [Hsq,Hsq,Hsq]
    change ((v 0 0-v 2 0)^2+(v 0 1-v 2 1)^2)+
      ((v 1 0-v 0 0)^2+(v 1 1-v 0 1)^2)+
      ((v 2 0-v 1 0)^2+(v 2 1-v 1 1)^2)≤9
    nlinarith [sq_nonneg (v 0 0+v 1 0+v 2 0),sq_nonneg (v 0 1+v 1 1+v 2 1)]
  let a:=ell euclidGauge v 0
  let b:=ell euclidGauge v 1
  let c:=ell euclidGauge v 2
  have H : (a+b+c)^2≤27:=by
    change a^2+b^2+c^2≤9 at Hsum
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have he:(3*Real.sqrt 3)^2=27:=by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have hnon:0≤a+b+c:=add_nonneg (add_nonneg (gauge_nonneg euclidGauge _) (gauge_nonneg euclidGauge _))
    (gauge_nonneg euclidGauge _)
  have H' : (a+b+c)^2≤(3*Real.sqrt 3)^2:=by rwa [he]
  have H'' := (pow_le_pow_iff_left₀ hnon (by positivity) (by norm_num : (2:ℕ)≠0)).mp H'
  rw [perimeter,Fin.sum_univ_three]
  exact H''

theorem every_euclid_maximum_equilateral {v:Vertices 2}(hv:Maximal euclidGauge v):
    perimeter euclidGauge v=3*Real.sqrt 3 ∧ ∀ i,ell euclidGauge v i=Real.sqrt 3:=by
  have he:=le_antisymm (euclid_perimeter_upper v hv.1) (planar_lower hv)
  refine ⟨he,?_⟩
  have hq:perimeter euclidGauge v=cycleBound 2:=by rwa [planar_bound_value]
  have H:=(cycle_equality (by norm_num:0<2) hv).mp hq
  simpa [planar_edge_value] using H.1

#print axioms every_euclid_maximum_equilateral
end Lassak
