import SupportFamily
import Corollaries
open scoped Topology
open Set Metric TopologicalSpace
namespace MM
abbrev Bodies (d : ℕ) := {K : HC d // Body K}
abbrev SymBodies (d : ℕ) := {K : Bodies d // symmetric (K.1 : Set (V d))}
def goodBodies (d : ℕ) : Set (Bodies d) := {K | Good K.1}
theorem good_bodies_open (d : ℕ) : IsOpen (goodBodies d) :=
  open_good.preimage continuous_subtype_val
theorem good_bodies_dense (support : SmoothSupportFamily) (Sard : RegularAvoidance)
    {d : ℕ} (hd : 3 ≤ d) : Dense (goodBodies d) := by
  apply Metric.dense_iff.mpr
  intro K r hr
  obtain ⟨L,hL,hnear,_,hg⟩ := density_no_bad support Sard hd K.2 hr
  exact ⟨⟨L,hL⟩,hnear,hg 2 le_rfl⟩
theorem good_sym_open (d : ℕ) : IsOpen {K : SymBodies d | K.1 ∈ goodBodies d} :=
  (good_bodies_open d).preimage continuous_subtype_val
theorem good_sym_dense (support : SmoothSupportFamily) (Sard : RegularAvoidance)
    {d : ℕ} (hd : 3 ≤ d) : Dense {K : SymBodies d | K.1 ∈ goodBodies d} := by
  apply Metric.dense_iff.mpr
  intro K r hr
  obtain ⟨L,hL,hnear,hs,hg⟩ := density_no_bad support Sard hd K.1.2 hr
  exact ⟨⟨⟨L,hL⟩,hs K.2⟩,hnear,hg 2 le_rfl⟩
/-- Simultaneous generic uniform strict projection gap, also for origin-symmetric
    bodies. Orthogonal projections are expressed in arbitrary orthonormal coordinates. -/
theorem makai_martini (smooth : SmoothApproximation) (realize : CurvatureRealization)
    (metric : SupportMetric) (null : RegularZeroImageNull) (vc : VolumeContinuity) (d : ℕ) (hd : 3 ≤ d) :
    ∃ G : Set (Bodies d), IsOpen G ∧ Dense G ∧
      IsOpen {K : SymBodies d | K.1 ∈ G} ∧ Dense {K : SymBodies d | K.1 ∈ G} ∧
      ∀ K ∈ G, ∀ k : ℕ, 2 ≤ k → k < d →
        ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
          ∀ (f : Fin k → V d) (η : V d) (b : ℝ), onFrame f → unit η →
            vol (project f '' cut (K.1 : Set (V d)) η b) ≤
              c*vol (project f '' (K.1 : Set (V d))) := by
  let support := supportFamily_of_classical smooth realize metric
  let Sard := regularAvoidance_of_null null
  refine ⟨goodBodies d,good_bodies_open d,good_bodies_dense support Sard hd,
    good_sym_open d,good_sym_dense support Sard hd,?_⟩
  intro K hK k hk _
  exact uniform_gap vc K.2 hK hk
/-- Original numerical conjecture: affine k-sections and arbitrary k-projections. -/
theorem section_projection (vc : VolumeContinuity) {d} {K : Bodies d}
    (h : K ∈ goodBodies d) {k : ℕ} (hk : 2 ≤ k) (hkd : k < d) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (f g : Fin k → V d) (x : V d), onFrame f →
        vol (project f '' ((K.1 : Set (V d)) ∩ flat x g)) ≤
          c * vol (project f '' (K.1 : Set (V d))) :=
  flat_gap vc K.2 h hk hkd
/-- The corrected ratio in the 1996 announcement, with a strictly larger bound below one. -/
theorem original_ratio (vc : VolumeContinuity) {d} {K : Bodies d}
    (h : K ∈ goodBodies d) {k : ℕ} (hk : 2 ≤ k) (hkd : k < d) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (f g : Fin k → V d) (x : V d), onFrame f →
        vol (project f '' ((K.1 : Set (V d)) ∩ flat x g)) /
          vol (project f '' (K.1 : Set (V d))) < c := by
  obtain ⟨c,hc,hc',hgap⟩ := section_projection vc h hk hkd
  refine ⟨(1+c)/2,by linarith, by linarith,?_⟩
  intro f g x hf
  have hpos : 0 < vol (project f '' (K.1 : Set (V d))) := body_vol_pos (proj_body K.2 hf)
  exact ((div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hgap f g x hf)).trans_lt (by linarith)
/-- The boundary-fiber form refutes every generalized plane shadow boundary:
    in each affine k-flat at least one boundary projection fiber is missed. -/
theorem generalized_shadow_absent {d} {K : Bodies d} (h : K ∈ goodBodies d)
    {k : ℕ} (hk : 2 ≤ k) (hkd : k < d) (f g : Fin k → V d) (hf : onFrame f) (x : V d) :
    ∃ q ∈ frontier (project f '' (K.1 : Set (V d))),
      q ∉ project f '' ((K.1 : Set (V d)) ∩ flat x g) :=
  no_full_boundary_fibers K.2 h hk hf g x hkd
/-- The two original formulations on the same dense open set and on its
    dense open intersection with the origin-symmetric subspace. -/
theorem original_complete (smooth : SmoothApproximation) (realize : CurvatureRealization)
    (metric : SupportMetric) (null : RegularZeroImageNull) (vc : VolumeContinuity)
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ G : Set (Bodies d), IsOpen G ∧ Dense G ∧
      IsOpen {K : SymBodies d | K.1 ∈ G} ∧ Dense {K : SymBodies d | K.1 ∈ G} ∧
      ∀ K ∈ G, ∀ k : ℕ, 2 ≤ k → k < d →
        (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (f g : Fin k → V d) (x : V d), onFrame f →
          vol (project f '' ((K.1 : Set (V d)) ∩ flat x g)) /
            vol (project f '' (K.1 : Set (V d))) < c) ∧
        (∀ (f g : Fin k → V d) (x : V d), onFrame f →
          ∃ q ∈ frontier (project f '' (K.1 : Set (V d))),
            q ∉ project f '' ((K.1 : Set (V d)) ∩ flat x g)) := by
  let support := supportFamily_of_classical smooth realize metric
  let Sard := regularAvoidance_of_null null
  refine ⟨goodBodies d,good_bodies_open d,good_bodies_dense support Sard hd,
    good_sym_open d,good_sym_dense support Sard hd,?_⟩
  intro K hK k hk hkd
  exact ⟨original_ratio vc hK hk hkd,fun f g x hf => generalized_shadow_absent hK hk hkd f g hf x⟩
#print axioms MM.original_complete
#print axioms MM.makai_martini
#print axioms MM.section_projection
#print axioms MM.original_ratio
#print axioms MM.supportFamily_of_classical
#print axioms MM.regularAvoidance_of_null
#print axioms MM.affineF_deriv_onto
#print axioms MM.positive_tube
#print axioms MM.curve_mix
#print axioms MM.jet_mix
#print axioms MM.grad_symval
#print axioms MM.body_vol_pos
#print axioms MM.flat_in_hyperplane
#print axioms MM.generalized_shadow_absent
#print axioms MM.good_bodies_open
#print axioms MM.good_bodies_dense
#print axioms MM.good_sym_open
#print axioms MM.good_sym_dense
#print axioms MM.even_interpolate
#print axioms MM.interpolate
#print axioms MM.fields_onto
#print axioms MM.density_no_bad
#print axioms MM.uniform_gap
#print axioms MM.closed_bad
#print axioms MM.frontier_subset_forces
end MM
