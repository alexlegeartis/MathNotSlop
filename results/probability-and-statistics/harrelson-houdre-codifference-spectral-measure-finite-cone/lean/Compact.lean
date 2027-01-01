import Core
open scoped BigOperators ComplexConjugate
open Set
namespace Codiff
noncomputable section

def radius {m : ℕ} (u : Vec m) : ℝ := -2 * ∑ k, (u k).re

def Extended {m : ℕ} (u : Vec m) : Prop :=
  mass u=1 ∧ 0≤radius u ∧ ∀ k, 2*(u k).re + radius u * Complex.normSq (u k)=0

def UnitReal {m : ℕ} (u : Vec m) : Prop := mass u=1 ∧ RealVec u
def UnitSet (m : ℕ) : Set (Vec m) := {u | UnitReal u ∨ Extended u}

def K (m : ℕ) : Set (Data m) := dat '' UnitSet m

theorem continuous_radius {m : ℕ} : Continuous (radius : Vec m → ℝ) := by
  unfold radius
  fun_prop

theorem closed_unitReal (m : ℕ) : IsClosed {u : Vec m | UnitReal u} := by
  have he : IsClosed {u : Vec m | mass u=1} :=
    isClosed_eq continuous_mass continuous_const
  have hr : IsClosed {u : Vec m | RealVec u} := by
    have H : {u : Vec m | RealVec u} = ⋂ k : Fin (m+1), {u : Vec m | (u k).im=0} := by
      ext u; simp [RealVec]
    rw [H]
    exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
  exact he.inter hr

theorem closed_extended (m : ℕ) : IsClosed {u : Vec m | Extended u} := by
  have he : IsClosed {u : Vec m | mass u=1} :=
    isClosed_eq continuous_mass continuous_const
  have hr : IsClosed {u : Vec m | 0 ≤ radius u} :=
    isClosed_le continuous_const continuous_radius
  have hk : IsClosed (⋂ k : Fin (m+1),
      {u : Vec m | 2*(u k).re+radius u*Complex.normSq (u k)=0}) := by
    apply isClosed_iInter
    intro k
    apply isClosed_eq _ continuous_const
    simp only [Complex.normSq_apply]
    have H := (continuous_radius : Continuous (radius : Vec m → ℝ))
    unfold radius
    fun_prop
  have H : {u : Vec m | Extended u} =
    {u : Vec m | mass u=1} ∩ ({u : Vec m | 0≤radius u} ∩ ⋂ k : Fin (m+1),
      {u : Vec m | 2*(u k).re+radius u*Complex.normSq (u k)=0}) := by
    ext u; simp [Extended]
  rw [H]
  exact he.inter (hr.inter hk)

theorem compact_units (m : ℕ) : IsCompact (UnitSet m) := by
  have hc : IsClosed (UnitSet m) := (closed_unitReal m).union (closed_extended m)
  apply (isCompact_closedBall (0 : Vec m) 1).of_isClosed_subset hc
  intro u hu
  have hmass : mass u=1 := hu.elim And.left And.left
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have h := (coord_le_mass u k).trans_eq hmass
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (u k)]

theorem compact_K (m : ℕ) : IsCompact (K m) :=
  (compact_units m).image continuous_dat

/-- All actual rays with nonzero mass admit a unit representative in UnitSet. -/
theorem normalize_real {m : ℕ} {a : Vec m} (ha : RealVec a) (hn : a≠0) :
    let s := Real.sqrt (mass a)
    let u : Vec m := s⁻¹ • a
    UnitReal u ∧ a=s • u := by
  dsimp only
  have hp := mass_pos hn
  have hs : 0<Real.sqrt (mass a) := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt hp.le
  constructor
  · constructor
    · rw [mass_smul]
      field_simp
      nlinarith
    · intro k
      simp [Pi.smul_apply,Complex.real_smul,ha k]
  · rw [smul_smul, mul_inv_cancel₀ hs.ne',one_smul]

theorem normalize_circ {m : ℕ} {w : Vec m} (hw : Circ w) (hn : w≠0) :
    let s := Real.sqrt (mass w)
    let u : Vec m := s⁻¹ • w
    Extended u ∧ w=s • u := by
  dsimp only
  set s := Real.sqrt (mass w) with hsdef
  have hp := mass_pos hn
  have hs : 0<s := Real.sqrt_pos.2 hp
  have hs2 : s^2=mass w := Real.sq_sqrt hp.le
  have hrad : radius (s⁻¹ • w)=s := by
    unfold radius
    simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←Finset.mul_sum,circ_sum_re hw]
    rw [← hs2]
    field_simp
    <;> ring
  constructor
  · refine ⟨?_,hrad.symm ▸ hs.le,?_⟩
    · rw [mass_smul,←hs2]
      field_simp
    · intro k
      have h := hw k
      rw [hrad]
      simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_mul,Complex.normSq_ofReal]
      field_simp
      nlinarith
  · rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

/-- Every compactified ray is an actual real/circular squared polynomial,
    up to a nonnegative weighting. -/
theorem unit_actual {m : ℕ} {u : Vec m} (hu : u ∈ UnitSet m) :
    ∃ a : Vec m, (RealVec a ∨ Circ a) ∧ ∃ t : ℝ, 0≤t ∧
      t*mass a=1 ∧ t • dat a=dat u ∧
      (∀ z, t*sqpoly a z=sqpoly u z) := by
  rcases hu with ⟨hm,hr⟩ | ⟨hm,hr,hEq⟩
  · exact ⟨u,Or.inl hr,1,by norm_num,by simpa using hm,one_smul ℝ _,by intro; simp⟩
  · rcases eq_or_lt_of_le hr with hr0|hrpos
    · have hreal : RealVec ((-Complex.I) • u) := by
        intro k
        have H := hEq k
        rw [←hr0,zero_mul,add_zero] at H
        have H' : (u k).re=0 := by linarith
        simp [Pi.smul_apply,smul_eq_mul,Complex.mul_im,H']
      have he : Complex.I • ((-Complex.I) • u)=u := by
        rw [smul_smul, mul_neg, Complex.I_mul_I,neg_neg,one_smul]
      have hmass : mass ((-Complex.I) • u)=1 := by rw [←mass_I,he,hm]
      refine ⟨(-Complex.I) • u,Or.inl hreal,1,by norm_num,by simpa using hmass,?_,?_⟩
      · rw [one_smul,←dat_I,he]
      · intro z; rw [one_mul,←sqpoly_I,he]
    · let r := radius u
      have hinv : (r^2)⁻¹*r^2=1 := inv_mul_cancel₀ (pow_ne_zero _ hrpos.ne')
      refine ⟨r • u,Or.inr ?_,(r^2)⁻¹,by positivity,?_,?_,?_⟩
      · intro k
        have H := hEq k
        simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_mul,Complex.normSq_ofReal]
        dsimp [r] at *
        linear_combination radius u * H
      · rw [mass_smul,hm,mul_one,hinv]
      · rw [dat_smul,smul_smul,hinv,one_smul]
      · intro z; rw [sqpoly_smul,←mul_assoc,hinv,one_mul]

end
end Codiff
