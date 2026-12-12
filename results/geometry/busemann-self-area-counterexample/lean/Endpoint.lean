import Physical

namespace BusemannCertificate
open Set intervalIntegral

/-- Independently standard three-dimensional facts: polar support-function
criterion, cosine-moment evaluation of a central plane section, and the
Busemann radial-graph area formula. The data are not specific to this example. -/
structure ZonalGeometry (Body : Type*) where
  good : Body → Prop
  radial : Body → ℝ → ℝ
  sectionFactor : Body → ℝ → ℝ
  normalizedArea : Body → ℝ
  polarSupport :
    ∀ p pd pdd : ℝ → ℝ, (∀ x, p (-x) = p x) →
      (∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt p (pd x) x ∧ HasDerivAt pd (pdd x) x ∧
        0 < p x ∧ 0 < p x-x*pd x ∧ 0 < p x+(1-x^2)*pdd x-x*pd x) →
      ∃ K, good K ∧ ∀ x ∈ Icc (-1:ℝ) 1, radial K x = (p x)⁻¹
  cosineSection :
    ∀ K (p : QPoly), good K → p.length ≤ 13 →
      (∀ z ∈ Icc (-1:ℝ) 1, (radial K z)^2 = value p z) →
      ∀ ξ ∈ Icc (-1:ℝ) 1, sectionFactor K ξ =
        ((List.range 7).map (fun j =>
           ((p[2*j]?.getD 0 * cosMom[j]?.getD 0 : ℚ) : ℝ) * (1-ξ^2)^j)).sum
  radialArea :
    ∀ K (r d : ℝ → ℝ), good K → (∀ x, r (-x)=r x) →
      (∀ x ∈ Icc (-1:ℝ) 1, radial K x = r x ∧ HasDerivAt r (d x) x) →
      normalizedArea K =
        ∫ x in (0:ℝ)..1, r x * Real.sqrt (r x^2+(1-x^2)*d x^2) /
          sectionFactor K (normalZ (r x) (d x) x)

theorem busemann_counterexample {Body : Type*} (geom : ZonalGeometry Body) :
    ∃ K, geom.good K ∧ (∀ x ∈ Icc (-1:ℝ) 1,
      geom.radial K x = (405-105*x^2+315*x^4-231*x^6)/400) ∧
      geom.normalizedArea K < 9997/10000 := by
  obtain ⟨K,hK,hr⟩ := geom.polarSupport ph dh ddh support_even
    (fun x hx => ⟨support_first x hx,support_second x hx,support_curvature x hx⟩)
  have he (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : geom.radial K x = value R x := by
    simpa [ph] using hr x hx
  refine ⟨K,hK,?_,?_⟩
  · intro x hx
    rw [he x hx,r_formula]
  have areaEq := geom.radialArea K (value R) (value R₁) hK r_even
    (fun x hx => ⟨he x hx,first_derivative x⟩)
  rw [areaEq]
  have integEq :
      (∫ x in (0:ℝ)..1, value R x * Real.sqrt ((value R x)^2+(1-x^2)*(value R₁ x)^2) /
          geom.sectionFactor K (normalZ (value R x) (value R₁ x) x)) =
      ∫ x in (0:ℝ)..1, areaF x := by
    apply integral_congr
    intro x hx
    have hu : x ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx
    have hS := geom.cosineSection K sqCoeffs hK sqCoeffs_len
      (fun z hz => (congrArg (fun y : ℝ => y^2) (he z hz)).trans (square_radius z))
      _ (normal_in x hu)
    have hS' : geom.sectionFactor K (normalZ (value R x) (value R₁ x) x) = sect x := by
      rw [hS,normal_square x hu,sect]
      congr 1
    dsimp only [areaF]
    rw [hS',U_value,G_value]
  rw [integEq]
  exact normalized_radial_area_lt

end BusemannCertificate

#print axioms BusemannCertificate.busemann_counterexample
