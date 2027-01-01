import Base
open scoped BigOperators
namespace Borsuk8

abbrev Wgt := I → I → ℝ
def DS (w : Wgt) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧ (∀ j, ∑ i, w i j = 1)

noncomputable def mass (a b : Spec) (w : Wgt) : ℝ :=
  ∑ i, ∑ j, a i * b j * w i j
noncomputable def energy (a : Spec) : ℝ := ∑ i, (a i)^2
noncomputable def revMass (a b : Spec) : ℝ := a 0*b 2 + a 1*b 1 + a 2*b 0
noncomputable def revD (a b : Spec) : ℝ := energy a + energy b - 2*revMass a b
noncomputable def wDist (a b : Spec) (w : Wgt) : ℝ := energy a + energy b - 2*mass a b w

theorem ds_decomp {w : Wgt} (hw : DS w) (a b : Spec) :
    mass a b w - revMass a b =
    (a 0-a 1)*(b 0-b 1)*w 0 0 +
    (a 0-a 1)*(b 1-b 2)*(w 0 0+w 0 1) +
    (a 1-a 2)*(b 0-b 1)*(w 0 0+w 1 0) +
    (a 1-a 2)*(b 1-b 2)*w 2 2 := by
  have hr0 := hw.2.1 0
  have hr1 := hw.2.1 1
  have hr2 := hw.2.1 2
  have hc0 := hw.2.2 0
  have hc1 := hw.2.2 1
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1
  have e02 : w 0 2 = 1 - w 0 0 - w 0 1 := by linarith
  have e12 : w 1 2 = 1 - w 1 0 - w 1 1 := by linarith
  have e20 : w 2 0 = 1 - w 0 0 - w 1 0 := by linarith
  have e21 : w 2 1 = 1 - w 0 1 - w 1 1 := by linarith
  have e22 : w 2 2 = w 0 0+w 0 1+w 1 0+w 1 1-1 := by linarith
  simp only [mass, revMass, Fin.sum_univ_three]
  rw [e02,e12,e20,e21,e22]
  ring

theorem mass_ge_rev {a b : Spec} {w : Wgt} (ha : Sorted a) (hb : Sorted b) (hw : DS w) :
    revMass a b ≤ mass a b w := by
  have h00 := hw.1 0 0
  have h01 := hw.1 0 1
  have h10 := hw.1 1 0
  have h22 := hw.1 2 2
  have ha0 := sub_nonneg.mpr ha.1
  have ha1 := sub_nonneg.mpr ha.2.1
  have hb0 := sub_nonneg.mpr hb.1
  have hb1 := sub_nonneg.mpr hb.2.1
  have e := ds_decomp hw a b
  have hn : 0 ≤ mass a b w - revMass a b := by rw [e]; positivity
  linarith

theorem wDist_le {a b : Spec} {w : Wgt} (ha : Sorted a) (hb : Sorted b) (hw : DS w) :
    wDist a b w ≤ revD a b := by
  unfold wDist revD
  linarith [mass_ge_rev ha hb hw]

theorem equality_terms {a b : Spec} {w : Wgt} (ha : Sorted a) (hb : Sorted b) (hw : DS w)
    (he : wDist a b w = revD a b) :
    (a 0-a 1)*(b 0-b 1)*w 0 0 = 0 ∧
    (a 0-a 1)*(b 1-b 2)*(w 0 0+w 0 1) = 0 ∧
    (a 1-a 2)*(b 0-b 1)*(w 0 0+w 1 0) = 0 ∧
    (a 1-a 2)*(b 1-b 2)*w 2 2 = 0 := by
  unfold wDist revD at he
  have e := ds_decomp hw a b
  have h00 := hw.1 0 0
  have h01 := hw.1 0 1
  have h10 := hw.1 1 0
  have h22 := hw.1 2 2
  have ha0 := sub_nonneg.mpr ha.1
  have ha1 := sub_nonneg.mpr ha.2.1
  have hb0 := sub_nonneg.mpr hb.1
  have hb1 := sub_nonneg.mpr hb.2.1
  have n0 : 0 ≤ (a 0-a 1)*(b 0-b 1)*w 0 0 := by positivity
  have n1 : 0 ≤ (a 0-a 1)*(b 1-b 2)*(w 0 0+w 0 1) := by positivity
  have n2 : 0 ≤ (a 1-a 2)*(b 0-b 1)*(w 0 0+w 1 0) := by positivity
  have n3 : 0 ≤ (a 1-a 2)*(b 1-b 2)*w 2 2 := by positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem top_zero {a b : Spec} {w : Wgt} (ha : Sorted a) (hb : Sorted b) (hw : DS w)
    (he : wDist a b w = revD a b) (hsa : a 1 < a 0) (hsb : b 2 < b 0) :
    w 0 0 = 0 := by
  have h := equality_terms ha hb hw he
  by_cases hb0 : b 1 < b 0
  · have hp : 0 < (a 0-a 1)*(b 0-b 1) := mul_pos (sub_pos.mpr hsa) (sub_pos.mpr hb0)
    exact (mul_eq_zero.mp h.1).resolve_left hp.ne'
  · have hb1 : b 2 < b 1 := by linarith [hb.1]
    have hp : 0 < (a 0-a 1)*(b 1-b 2) := mul_pos (sub_pos.mpr hsa) (sub_pos.mpr hb1)
    have hz := (mul_eq_zero.mp h.2.1).resolve_left hp.ne'
    linarith [hw.1 0 0, hw.1 0 1]

-- The opposite-end zero overlap is also forced by the equality decomposition.
-- Reverse and negate the spectra, and reverse rows and columns of the weights.
def rev (i : I) : I := ⟨2-i.val, by omega⟩
theorem rev0 : rev 0 = 2 := by decide
theorem rev1 : rev 1 = 1 := by decide
theorem rev2 : rev 2 = 0 := by decide
theorem rev_rev (i : I) : rev (rev i) = i := by
  fin_cases i <;> decide

def revW (w : Wgt) : Wgt := fun i j => w (rev i) (rev j)
def negRev (a : Spec) : Spec := fun i => -a (rev i)

theorem revDS {w : Wgt} (hw : DS w) : DS (revW w) := by
  refine ⟨fun i j => hw.1 _ _, ?_, ?_⟩
  · intro i
    have e := hw.2.1 (rev i)
    simp only [Fin.sum_univ_three, revW, rev0,rev1,rev2] at e ⊢
    linarith
  · intro j
    have e := hw.2.2 (rev j)
    simp only [Fin.sum_univ_three, revW, rev0,rev1,rev2] at e ⊢
    linarith

theorem negRevSorted {a : Spec} (ha : Sorted a) : Sorted (negRev a) := by
  unfold Sorted negRev
  simp only [rev0,rev1,rev2]
  exact ⟨by linarith [ha.2.1], by linarith [ha.1], by linarith [ha.2.2]⟩

theorem revD_negRev (a b : Spec) : revD (negRev a) (negRev b) = revD a b := by
  simp [revD,energy,revMass,negRev,Fin.sum_univ_three,rev0,rev1,rev2]
  ring

theorem wDist_negRev (a b : Spec) (w : Wgt) :
    wDist (negRev a) (negRev b) (revW w) = wDist a b w := by
  simp [wDist,energy,mass,negRev,revW,Fin.sum_univ_three,rev0,rev1,rev2]
  ring

theorem bottom_zero {a b : Spec} {w : Wgt} (ha : Sorted a) (hb : Sorted b) (hw : DS w)
    (he : wDist a b w = revD a b) (hsa : a 2 < a 1) (hsb : b 2 < b 0) :
    w 2 2 = 0 := by
  have e : wDist (negRev a) (negRev b) (revW w) = revD (negRev a) (negRev b) := by
    rwa [wDist_negRev,revD_negRev]
  have z := top_zero (negRevSorted ha) (negRevSorted hb) (revDS hw) e
    (by simpa [negRev,rev1,rev0] using neg_lt_neg hsa)
    (by simpa [negRev,rev2,rev0] using neg_lt_neg hsb)
  simpa [revW,rev0] using z

noncomputable def z (a : Spec) : ℝ := (a 0-a 2)/2
noncomputable def y (a : Spec) : ℝ := -a 1/2
theorem spec_param {a : Spec} (ha : Sorted a) :
    a 0 = z a+y a ∧ a 1 = -2*y a ∧ a 2 = -z a+y a ∧
    0 ≤ z a ∧ 3*y a ≤ z a ∧ -(z a) ≤ 3*y a := by
  unfold z y
  have h := ha.2.2
  have h0 := ha.1
  have h1 := ha.2.1
  exact ⟨by linarith, by ring, by linarith, by linarith, by linarith, by linarith⟩

theorem energy_param {a : Spec} (ha : Sorted a) :
    energy a = 2*(z a)^2+6*(y a)^2 := by
  have h := spec_param ha
  simp only [energy,Fin.sum_univ_three]
  rw [h.1,h.2.1,h.2.2.1]
  ring

theorem revD_param {a b : Spec} (ha : Sorted a) (hb : Sorted b) :
    revD a b = 2*(z a+z b)^2+6*(y a-y b)^2 := by
  have h := spec_param ha
  have k := spec_param hb
  rw [revD,energy_param ha, energy_param hb,revMass,h.1,h.2.1,h.2.2.1,k.1,k.2.1,k.2.2.1]
  ring

theorem internal_diam {a : Spec} (ha : Sorted a) : revD a a = 8*(z a)^2 := by
  rw [revD_param ha ha]
  ring

theorem positive_z {a : Spec} (ha : Sorted a) (hn : a ≠ 0) : 0 < z a := by
  have h := spec_param ha
  by_contra! hz
  have ez : z a = 0 := le_antisymm hz h.2.2.2.1
  have ey : y a = 0 := by linarith [h.2.2.2.2.1, h.2.2.2.2.2]
  apply hn
  funext i
  fin_cases i <;> simp_all

theorem energy_lt_internal {a : Spec} (ha : Sorted a) (hn : a ≠ 0) :
    energy a < revD a a := by
  have hz := positive_z ha hn
  have h := spec_param ha
  have h1 : 0 ≤ z a-3*y a := by linarith [h.2.2.2.2.1]
  have h2 : 0 ≤ z a+3*y a := by linarith [h.2.2.2.2.2]
  have h3 := mul_nonneg h1 h2
  rw [energy_param ha, internal_diam ha]
  nlinarith [sq_pos_of_pos hz]

theorem equal_internal_unique {a b : Spec} (ha : Sorted a) (hb : Sorted b)
    {d : ℝ} (hA : revD a a = d) (hB : revD b b = d) (hAB : revD a b ≤ d) : a = b := by
  have h := spec_param ha
  have k := spec_param hb
  rw [internal_diam ha] at hA
  rw [internal_diam hb] at hB
  have zz : z a = z b := by
    have hh : (z a)^2 = (z b)^2 := by linarith
    exact (sq_eq_sq₀ h.2.2.2.1 k.2.2.2.1).mp hh
  rw [revD_param ha hb, ← zz, ← hA] at hAB
  have yy : y a = y b := by nlinarith [_root_.sq_nonneg (y a-y b)]
  funext i
  fin_cases i <;> simp_all

theorem top_repeated {a : Spec} (ha : Sorted a) (h : a 0 = a 1) : 3*y a = -z a := by
  have e := spec_param ha
  linarith [e.1,e.2.1]

theorem bottom_repeated {a : Spec} (ha : Sorted a) (h : a 1 = a 2) : 3*y a = z a := by
  have e := spec_param ha
  linarith [e.2.1,e.2.2.1]

theorem repeats_same_bound {a b : Spec} (ha : Sorted a) (hb : Sorted b)
    (h : (3*y a = -z a ∧ 3*y b = -z b) ∨ (3*y a = z a ∧ 3*y b = z b))
    (hz : z a < z b) :
    revD a b < revD b b := by
  have hza := (spec_param ha).2.2.2.1
  have hzb := (spec_param hb).2.2.2.1
  have hprod := mul_pos (sub_pos.mpr hz) (show 0 < z a+2*z b by linarith)
  rw [revD_param ha hb, internal_diam hb]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [show y a = -(z a)/3 by linarith, show y b = -(z b)/3 by linarith]
    nlinarith
  · rw [show y a = z a/3 by linarith, show y b = z b/3 by linarith]
    nlinarith

end Borsuk8
