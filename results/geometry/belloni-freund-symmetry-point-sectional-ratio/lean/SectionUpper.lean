import Coupling
import SectionBase
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

def exponent (m d : ℕ) : ℝ := (d:ℝ)/((m+d:ℕ):ℝ)

theorem slice0_subset {α ε : ℝ} (hα : 0<α) (hε : 0≤ε) (m d : ℕ) :
    slice (K α ε m d) 0⊆A α m ×ˢ cube d (width0 α) := by
  intro z hz
  have hp := K_subset_product hε m d hz
  have h1 : z.1∈A α m := hp.1
  have h2 : (z.2,0)∈B α d := hp.2
  have hh := (B_mem_iff hα d (z.2,0)).mp h2
  exact ⟨h1,⟨fun i=>by simpa only [width_zero] using (hh.2.2 i).1,
    fun i=>by simpa only [width_zero] using (hh.2.2 i).2⟩⟩

theorem top_slice_contains {α ε : ℝ} (hα : 0<α) (hε : 0<ε) (m d : ℕ) :
    scaleC ε • (A α m ×ˢ cube d 1)⊆slice (K α ε m d) (scaleC ε) := by
  rintro p ⟨q,hq,rfl⟩
  have hB : (q.2,1)∈B α d := by
    apply (B_mem_iff hα d _).mpr
    refine ⟨by linarith,le_rfl,?_⟩
    intro i
    rw [show (q.2,(1:ℝ)).2=1 from rfl,width_one hα]
    exact ⟨hq.2.1 i,hq.2.2 i⟩
  have hh : (q,1)∈productAB α m d := ⟨hq.1,hB⟩
  have hsc : scaleC ε • (q,1)∈scaleC ε • productAB α m d := ⟨(q,1),hh,rfl⟩
  have hk := scaled_product_subset hε m d hsc
  have he : scaleC ε • (q,(1:ℝ))=(scaleC ε • q,scaleC ε) := by apply Prod.ext <;> simp
  rw [he] at hk
  exact hk

theorem section_upper_bound {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε)
    {m d : ℕ} (hD : 0<m+d) :
    ratio m d (K α ε m d) 0≤(1+ε)*(width0 α)^(exponent m d) := by
  let V := vol (A α m)
  let W := V*(2:ℝ)^d
  let D := ((m+d:ℕ):ℝ)
  let c := scaleC ε
  let w := width0 α
  have hD' : 0<D := by unfold D; exact_mod_cast hD
  have hw : 0<w := width0_pos hα
  have hc : 0<c := scaleC_pos hε
  have hV : 0<V := vol_pos_of_body (A_body hα m)
  have hW : 0<W := mul_pos hV (by positivity)
  have hWroot : 0<W^(1/D) := Real.rpow_pos_of_pos hW _
  have hbody : Body (K α ε m d) := K_body hα hα1 hε m d
  have hupper : rootSection m d (K α ε m d) 0≤W^(1/D)*w^(exponent m d) := by
    have hh := root_mono (slice0_subset hα hε.le m d) ((A_body hα m).1.prod (cube_compact d w))
    change rootSection m d (K α ε m d) 0≤(vol (A α m ×ˢ cube d w))^(1/D) at hh
    rw [vol_prod_cube hw.le] at hh
    have he : vol (A α m)*(2*w)^d=W*w^d := by unfold W V; rw [mul_pow]; ring
    rw [he,Real.mul_rpow hW.le (pow_nonneg hw.le _),←Real.rpow_natCast_mul hw.le] at hh
    have hExp : (d:ℝ)*(1/D)=exponent m d := by unfold exponent D; ring
    rwa [hExp] at hh
  have hlower : c*W^(1/D)≤rootMax m d (K α ε m d) := by
    have h := root_mono (top_slice_contains hα hε m d) (section_compact hbody.1 c)
    change (vol (c • (A α m ×ˢ cube d 1)))^(1/D)≤rootSection m d (K α ε m d) c at h
    rw [scale_vol hc.le,vol_prod_cube zero_le_one] at h
    simp only [mul_one] at h
    have htmp : vol (A α m)*(2:ℝ)^d=W := rfl
    rw [htmp,Real.mul_rpow (pow_nonneg hc.le _) hW.le,←Real.rpow_natCast_mul hc.le] at h
    have hv : ((m+d:ℕ):ℝ)*(1/D)=1 := by unfold D; field_simp [hD'.ne']
    rw [hv,Real.rpow_one] at h
    exact h.trans (root_le_max hbody.1 c)
  have hMax : 0<rootMax m d (K α ε m d) := rootMax_pos hbody
  unfold ratio
  change rootSection m d (K α ε m d) 0/rootMax m d (K α ε m d)≤(1+ε)*w^(exponent m d)
  apply (div_le_iff₀ hMax).mpr
  calc
    _ ≤ W^(1/D)*w^(exponent m d) := hupper
    _ = ((1+ε)*w^(exponent m d))*(c*W^(1/D)) := by
      have hh : (1+ε)*c=1 := by rw [mul_comm]; exact scaleC_mul hε
      rw [show ((1+ε)*w^(exponent m d))*(c*W^(1/D))=
        ((1+ε)*c)*(W^(1/D)*w^(exponent m d)) by ring,hh,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (mul_nonneg (by linarith) (Real.rpow_nonneg hw.le _))

-- The note's theorem holds for every epsilon>0. To avoid the projection
-- overstatement at epsilon>1, use epsilon'=min epsilon 1 for the construction.
theorem polytope_section_bound {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε)
    {m d : ℕ} (hm : 2≤m) (hd : 1≤d) (hma : 1≤(m:ℝ)*α) :
    ∃ S : Set (Space m d),Body S ∧ Polytope S ∧ ExactUnique S α ∧
      ratio m d S 0≤(1+ε)*(width0 α)^(exponent m d) := by
  let e := min ε 1
  have he : 0<e := lt_min hε zero_lt_one
  have he1 : e≤1 := min_le_right _ _
  have hele : e≤ε := min_le_left _ _
  refine ⟨K α e m d,K_body hα hα1 he m d,K_polytope hα hα1 he m d,
    K_exact hα hα1 he he1 (show 0<m by omega) hma,?_⟩
  exact (section_upper_bound hα hα1 he (show 0<m+d by omega)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (width0_pos hα).le _))

theorem rational_polytope_section_bound {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε)
    (hra : RatReal α) (hre : RatReal ε) {m d : ℕ} (hm : 2≤m) (hd : 1≤d) (hma : 1≤(m:ℝ)*α) :
    ∃ S : Set (Space m d),Body S ∧ RationalPolytope S ∧ ExactUnique S α ∧
      ratio m d S 0≤(1+ε)*(width0 α)^(exponent m d) := by
  let e := min ε 1
  have he : 0<e := lt_min hε zero_lt_one
  have he1 : e≤1 := min_le_right _ _
  have hele : e≤ε := min_le_left _ _
  have hre' : RatReal e := by
    unfold e
    rcases min_choice ε 1 with h|h
    · rwa [h]
    · rw [h]; exact rat_one
  refine ⟨K α e m d,K_body hα hα1 he m d,K_rational hα hα1 he hra hre' m d,
    K_exact hα hα1 he he1 (show 0<m by omega) hma,?_⟩
  exact (section_upper_bound hα hα1 he (show 0<m+d by omega)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (width0_pos hα).le _))

#print axioms section_upper_bound
#print axioms polytope_section_bound
#print axioms rational_polytope_section_bound
end
end BF
