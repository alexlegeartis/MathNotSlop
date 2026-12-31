import Atomic
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM
def diagExp (a t : ℝ) (i : ℕ) : ℝ := Real.log Z/2+index i/2-t*lam a i
def diagLogHeat (a t : ℝ) : ℝ := sSup (Set.range (diagExp a t))
def diagTime (a r : ℝ) : ℝ := 1/(2*r^a)
def diagHeat (a t : ℝ) : ℝ := sSup {c | ∃ g : ℕ→ℝ, Summable (fun i => |g i|) ∧ absMass g≤1 ∧ c=Real.sqrt (squareNorm (atomicAction a t g))}

theorem diagTime_pos (a : ℝ) {r : ℝ} (hr : 0<r) : 0<diagTime a r :=
  div_pos (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _))

theorem diagExp_bound (a r : ℝ) (ha : 0<a) (hr : 0<r) (i : ℕ) :
    diagExp a (diagTime a r) i≤Real.log Z/2+Real.exp r/2 := by
  by_cases h : Real.log (index i+Real.exp 1)≤r
  · have hh := (Real.log_le_iff_le_exp (show 0< index i+Real.exp 1 by linarith [index_pos i,Real.exp_pos 1])).1 h
    have hp : 0≤diagTime a r*lam a i := mul_nonneg (le_of_lt (diagTime_pos a hr)) (le_of_lt (lam_pos a i))
    unfold diagExp
    linarith [Real.exp_pos 1]
  · have hrate : r^a≤rate a i := Real.rpow_le_rpow hr.le (le_of_lt (lt_of_not_ge h)) ha.le
    have hpos : 0<r^a := Real.rpow_pos_of_pos hr _
    have hq : index i/2≤diagTime a r*lam a i := by
      unfold diagTime lam
      rw [one_div]
      apply (mul_le_mul_iff_right₀ (show 0<2*r^a by positivity)).1
      field_simp [hpos.ne']
      nlinarith [mul_nonneg (show 0≤ index i by exact (index_pos i).le) (show 0≤rate a i-r^a by linarith)]
    unfold diagExp
    linarith [Real.exp_pos r]

theorem diagExp_bdd (a r : ℝ) (ha : 0<a) (hr : 0<r) : BddAbove (Set.range (diagExp a (diagTime a r))) :=
  ⟨_, by rintro _ ⟨i,rfl⟩; exact diagExp_bound a r ha hr i⟩

theorem diagExp_le (a r : ℝ) (ha : 0<a) (hr : 0<r) (i : ℕ) :
    diagExp a (diagTime a r) i≤diagLogHeat a (diagTime a r) :=
  le_csSup (diagExp_bdd a r ha hr) ⟨i,rfl⟩

theorem diagLog_upper (a r : ℝ) (ha : 0<a) (hr : 0<r) :
    diagLogHeat a (diagTime a r)≤Real.log Z/2+Real.exp r/2 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact diagExp_bound a r ha hr i)

theorem diag_factor_sq (a t : ℝ) (i : ℕ) :
    Real.exp (2*diagExp a t i)=Real.exp (-t*lam a i)^2/mu i := by
  unfold diagExp
  rw [show 2*(Real.log Z/2+index i/2-t*lam a i)= Real.log Z+index i+(-t*lam a i)+(-t*lam a i) by ring]
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log Z_pos]
  have hi := inv_mu i
  rw [div_eq_mul_inv,←one_div,hi]
  ring

theorem diag_action_point (a t : ℝ) (g : ℕ→ℝ) (i : ℕ) :
    sqMass (atomicAction a t g) i=Real.exp (2*diagExp a t i)*(g i)^2 := by
  unfold sqMass atomicAction
  rw [diag_factor_sq]
  ring

theorem diag_action_summable (a r : ℝ) (ha : 0<a) (hr : 0<r)
    (g : ℕ→ℝ) (hg : Summable (fun i => |g i|)) (h1 : absMass g≤1) :
    Summable (sqMass (atomicAction a (diagTime a r) g)) ∧
    squareNorm (atomicAction a (diagTime a r) g)≤Real.exp (2*diagLogHeat a (diagTime a r)) := by
  let t := diagTime a r
  let B := Real.exp (2*diagLogHeat a t)
  have hpt : ∀ i, sqMass (atomicAction a t g) i≤B*|g i| := by
    intro i
    rw [diag_action_point]
    have h := (abs_le_total g hg i).trans h1
    have h2 : (g i)^2≤|g i| := by nlinarith [sq_abs (g i),mul_nonneg (abs_nonneg (g i)) (show 0≤1-|g i| by linarith)]
    have hb : Real.exp (2*diagExp a t i)≤B := Real.exp_le_exp.mpr (by linarith [diagExp_le a r ha hr i])
    exact mul_le_mul hb h2 (sq_nonneg _) (Real.exp_nonneg _)
  have hs : Summable (sqMass (atomicAction a t g)) :=
    Summable.of_nonneg_of_le (sqMass_nonneg _) hpt (hg.mul_left _)
  refine ⟨hs,?_⟩
  have hh := hs.tsum_le_tsum hpt (hg.mul_left B)
  rw [tsum_mul_left] at hh
  have hB := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (2*diagLogHeat a t))
  rw [mul_one] at hB
  exact hh.trans hB

theorem diag_heat_exact (a r : ℝ) (ha : 0<a) (hr : 0<r) :
    diagHeat a (diagTime a r)=Real.exp (diagLogHeat a (diagTime a r)) := by
  let t := diagTime a r
  let S := {c | ∃ g : ℕ→ℝ, Summable (fun i => |g i|) ∧ absMass g≤1 ∧ c=Real.sqrt (squareNorm (atomicAction a t g))}
  have htest : ∀ i, Real.exp (diagExp a t i)∈S := by
    intro i
    refine ⟨atom i 1,(atom_domain a i 1).1,?_,?_⟩
    · simp [atom_abs]
    · have hact : atomicAction a t (atom i 1)=atom i (Real.exp (-t*lam a i)) := by
        funext j
        by_cases h : j=i <;> simp [atomicAction,atom,h]
      rw [hact,atom_square,←diag_factor_sq,show 2*diagExp a t i=diagExp a t i+diagExp a t i by ring,Real.exp_add,←sq]
      rw [Real.sqrt_sq (Real.exp_nonneg _)]
  have hevery : ∀ c∈S, c≤Real.exp (diagLogHeat a t) := by
    rintro c ⟨g,hg,h1,rfl⟩
    have hb := (diag_action_summable a r ha hr g hg h1).2
    have heq : Real.exp (2*diagLogHeat a t)=(Real.exp (diagLogHeat a t))^2 := by
      rw [show 2*diagLogHeat a t=diagLogHeat a t+diagLogHeat a t by ring,Real.exp_add,pow_two]
    have hh := Real.sqrt_le_sqrt (hb.trans_eq heq)
    rwa [Real.sqrt_sq (Real.exp_nonneg _)] at hh
  have hbb : BddAbove S := ⟨_,hevery⟩
  have hne : S.Nonempty := ⟨_,htest 0⟩
  have hpos : 0<sSup S := (Real.exp_pos _).trans_le (le_csSup hbb (htest 0))
  have hl : diagLogHeat a t≤Real.log (sSup S) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (Real.le_log_iff_exp_le hpos).2 (le_csSup hbb (htest i))
  have hls := Real.exp_le_exp.mpr hl
  rw [Real.exp_log hpos] at hls
  change sSup S=_
  exact le_antisymm (csSup_le hne hevery) hls
end BM

