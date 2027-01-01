import Geometry
import Block
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
namespace LowerAssouad
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Full support of a finite Borel measure: every nonempty open metric ball has positive mass. -/
def FullSupport (μ : Measure F) : Prop :=
  ∀ x : F, ∀ r>0, 0<μ.real (Metric.ball x r)

def mass (μ : Measure F) (v : Word) : ℝ := μ.real (cyl v)

/-- Source closed-ball regularity inequality, multiplied by the positive denominator. -/
def regExp (μ : Measure F) (t : ℝ) : Prop :=
  0≤t ∧ ∃ C≥1, ∀ (x : F) (r R : ℝ), 0<r → r<R → R<Metric.diam F →
    μ.real (Metric.closedBall x r)≤C*(r/R)^t*μ.real (Metric.closedBall x R)

theorem reg_zero (μ : Measure F) [IsFiniteMeasure μ] : regExp μ 0 := by
  refine ⟨le_rfl,1,le_rfl,?_⟩
  intro x r R hr hrr hR
  simp only [Real.rpow_zero,mul_one,one_mul]
  exact measureReal_mono (Metric.closedBall_subset_closedBall hrr.le)

theorem mass_pos (μ : Measure F) [IsFiniteMeasure μ] (hμ : FullSupport μ)
    {v : Word} (hv : valid root v) : 0<mass μ v := by
  obtain ⟨x,hx⟩ := cyl_nonempty hv
  have hr : 0<scale v.length/2 := by positivity [scale_pos v.length]
  have H := hμ x (scale v.length/2) hr
  exact H.trans_le (measureReal_mono (Metric.ball_subset_closedBall.trans (ball_inside_cyl hx)))

theorem mass_nonneg (μ : Measure F) (v : Word) : 0≤mass μ v := measureReal_nonneg

theorem mass_partition (μ : Measure F) [IsFiniteMeasure μ] {v : Word} (hv : valid root v) (L : ℕ) :
    mass μ v = ∑ w∈desc (walk root v) L,mass μ (v++w) := by
  unfold mass
  rw [cyl_partition hv L]
  apply measureReal_biUnion_finset
  · intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have hla := (mem_desc.mp ha).1
    have hlb := (mem_desc.mp hb).1
    have hne : v++a≠v++b := by intro e; apply hab; simpa using e
    have H := cyl_sep (by simp [hla,hlb] : (v++a).length=(v++b).length) hne hxa hxb
    rw [dist_self] at H
    exact (not_lt_of_ge H (scale_pos _)).elim
  · intro w hw
    exact (cyl_closed _).measurableSet
  · intro w hw
    exact measure_ne_top μ _

theorem child_mass_bound (μ : Measure F) [IsFiniteMeasure μ]
    {t C : ℝ} (ht : 0≤t) (hC : 1≤C)
    (H : ∀ (x : F) (r R : ℝ), 0<r → r<R → R<Metric.diam F →
      μ.real (Metric.closedBall x r)≤C*(r/R)^t*μ.real (Metric.closedBall x R))
    {v w : Word} (hv : valid root v) (hw : valid (walk root v) w)
    (hvn : 0<v.length) (hwn : 0<w.length) :
    mass μ (v++w)≤C*(2*scale w.length)^t*mass μ v := by
  have hvw := (valid_append root v w).mpr ⟨hv,hw⟩
  obtain ⟨x,hx⟩ := cyl_nonempty hvw
  have hxv := cyl_nested v w hx
  let r := scale (v++w).length
  let R := scale v.length/2
  have hr : 0<r := scale_pos _
  have hR : 0<R := by dsimp [R]; positivity [scale_pos v.length]
  have hwsmall : scale w.length≤1/5 := by
    have hh := scale_mono (show 1≤w.length by omega)
    simpa [scale] using hh
  have hvsmall : scale v.length≤1/5 := by
    have hh := scale_mono (show 1≤v.length by omega)
    simpa [scale] using hh
  have hrr : r<R := by
    dsimp [r,R]
    rw [List.length_append,scale_add]
    have hp := scale_pos v.length
    nlinarith
  have hRf : R<Metric.diam F := by
    have hh := F_diam_lower
    dsimp [R]
    linarith
  have he : r/R=2*scale w.length := by
    dsimp [r,R]
    rw [List.length_append,scale_add]
    field_simp [scale_nonzero v.length]
  have hcoef : 0≤C*(2*scale w.length)^t := by
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity [scale_pos w.length]) _)
  calc
    _ ≤ μ.real (Metric.closedBall x r) := measureReal_mono (cyl_inside_ball hx)
    _ ≤ C*(r/R)^t*μ.real (Metric.closedBall x R) := H x r R hr hrr hRf
    _ = C*(2*scale w.length)^t*μ.real (Metric.closedBall x R) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (ball_inside_cyl hxv)) hcoef

def fraction (n : ℕ) (q : ℝ) : ℝ := (1-q)/(blockCount n:ℝ)

theorem fraction_pos (n : ℕ) {q : ℝ} (hq : q<1) : 0<fraction n q := by
  unfold fraction
  have hD := blockCount_ge n
  positivity

theorem next_survivor (μ : Measure F) [IsFiniteMeasure μ] (n : ℕ) {q : ℝ}
    (hq : q<1) {v : Word} (hv : valid root v) (hvstate : walk root v=blockStart n)
    (hEscape : mass μ (v++escapeWord n)≤q*mass μ v) :
    ∃ w ∈ survivors n, fraction n q*mass μ v≤mass μ (v++w) := by
  have hp := mass_partition μ hv (n+1)
  rw [hvstate,← show blockWords n=desc (blockStart n) (n+1) from rfl] at hp
  have he : (∑ w∈survivors n,mass μ (v++w))+mass μ (v++escapeWord n)=mass μ v := by
    rw [survivors,Finset.sum_erase_add (blockWords n) (fun w => mass μ (v++w)) (escape_mem n),←hp]
  have hSum : (1-q)*mass μ v≤∑ w∈survivors n,mass μ (v++w) := by linarith
  have hD : 0<(blockCount n:ℝ) := by exact_mod_cast (show 0<blockCount n from (by have := blockCount_ge n; omega))
  have hFrac := fraction_pos n hq
  have hc : (↑(survivors n).card:ℝ)≤blockCount n := by
    exact_mod_cast (show (survivors n).card≤blockCount n from by rw [survivor_card]; omega)
  have hval : (blockCount n:ℝ)*(fraction n q*mass μ v)=(1-q)*mass μ v := by
    unfold fraction
    field_simp
  have hsumc : (∑ w∈survivors n,fraction n q*mass μ v)≤∑ w∈survivors n,mass μ (v++w) := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (blockCount n:ℝ)*(fraction n q*mass μ v) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hFrac.le (mass_nonneg μ v))
      _ = _ := hval
      _ ≤ _ := hSum
  exact Finset.exists_le_of_sum_le (survivors_nonempty n) hsumc

theorem iterate_surviving (μ : Measure F) [IsFiniteMeasure μ] (n : ℕ) {q : ℝ}
    (hq : q<1)
    (HE : ∀ v : Word, valid root v → walk root v=blockStart n → 0<v.length →
      mass μ (v++escapeWord n)≤q*mass μ v) (k : ℕ) :
    ∃ u : Word, valid (blockStart n) u ∧ walk (blockStart n) u=blockStart n ∧
      u.length=k*(n+1) ∧ (fraction n q)^k*mass μ (rootWord n)≤mass μ (rootWord n++u) := by
  induction k with
  | zero => exact ⟨[],by trivial,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,hust,hlen,hm⟩ := ih
    let v := rootWord n++u
    have hv : valid root v := (valid_append root (rootWord n) u).mpr
      ⟨rootWord_valid n,by simpa [rootWord_walk] using hu⟩
    have hvstate : walk root v=blockStart n := by
      simp [v,walk_append,rootWord_walk,hust]
    have hvn : 0<v.length := by simp [v,rootWord_length]
    obtain ⟨w,hw,hwmass⟩ := next_survivor μ n hq hv hvstate (HE v hv hvstate hvn)
    have hw' : w∈blockWords n := (Finset.mem_erase.mp hw).2
    have hwalk := survivor_walk hw
    obtain ⟨hwlen,hwvalid⟩ := mem_desc.mp hw'
    refine ⟨u++w,?_,?_,?_,?_⟩
    · exact (valid_append (blockStart n) u w).mpr ⟨hu,by simpa [hust] using hwvalid⟩
    · rw [walk_append,hust,hwalk]
    · simp [hlen,hwlen,Nat.succ_mul]
    · calc
        _ = fraction n q*((fraction n q)^k*mass μ (rootWord n)) := by rw [pow_succ]; ring
        _ ≤ fraction n q*mass μ v := mul_le_mul_of_nonneg_left hm (fraction_pos n hq).le
        _ ≤ mass μ (v++w) := hwmass
        _ = _ := by simp [v,List.append_assoc]

theorem scale_rpow_eq (k : ℕ) (t : ℝ) :
    (scale k)^t = ((5:ℝ)^t)⁻¹ ^ k := by
  unfold scale
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  congr 1
  rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,one_div]

theorem escape_small_parameter {t C : ℝ} (ht : 0<t) (hC : 1≤C) :
    ∃ n : ℕ, C*(2*scale (n+1))^t<1/3 := by
  let b : ℝ := ((5:ℝ)^t)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b<1 := (inv_lt_one₀ (by positivity)).mpr (Real.one_lt_rpow (by norm_num) ht)
  let K : ℝ := C*(2:ℝ)^t
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨n,hn⟩ : ∃ n : ℕ, b^n<(1/3)/K :=
    exists_pow_lt_of_lt_one (by positivity) hb1
  refine ⟨n,?_⟩
  rw [Real.mul_rpow (by norm_num) (by positivity [scale_pos (n+1)]),scale_rpow_eq,←mul_assoc]
  change K*b^(n+1)<1/3
  have hn' : b^(n+1)≤b^n := pow_le_pow_of_le_one hb.le hb1.le (by omega)
  exact (mul_lt_mul_of_pos_left (hn'.trans_lt hn) hK).trans_eq (by field_simp)

theorem admissible_bound (μ : Measure F) [IsFiniteMeasure μ] (hμ : FullSupport μ)
    (n : ℕ) {q : ℝ} (hq0 : 0≤q) (hq1 : q<1)
    (HE : ∀ v : Word, valid root v → walk root v=blockStart n → 0<v.length →
      mass μ (v++escapeWord n)≤q*mass μ v)
    {t : ℝ} (ht : regExp μ t) :
    fraction n q * ((5:ℝ)^t)^(n+1)≤1 := by
  obtain ⟨ht0,C,hC,HC⟩ := ht
  let rate : ℝ := (5:ℝ)^t
  let K : ℝ := C*(2:ℝ)^t
  have hrate : 0<rate := by dsimp [rate]; positivity
  have hK : 1≤K := by
    dsimp [K]
    have h := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) ht0
    nlinarith
  have hall (k : ℕ) : (fraction n q * rate^(n+1))^k≤K := by
    by_cases hk : k=0
    · simpa [hk] using hK
    · obtain ⟨u,hu,hust,hlen,hm⟩ := iterate_surviving μ n hq1 HE k
      have hroot := rootWord_valid n
      have hrootn : 0<(rootWord n).length := by simp [rootWord_length]
      have hun : 0<u.length := by rw [hlen]; positivity
      have HU := child_mass_bound μ ht0 hC HC hroot
        (by simpa [rootWord_walk] using hu) hrootn hun
      have Hp := mass_pos μ hμ hroot
      have hh := hm.trans HU
      have hh' := (le_of_mul_le_mul_right hh Hp : (fraction n q)^k ≤ C*(2*scale u.length)^t)
      rw [hlen,Real.mul_rpow (by norm_num) (by positivity [scale_pos (k*(n+1))]),
        scale_rpow_eq,←mul_assoc] at hh'
      change (fraction n q)^k≤K*(rate⁻¹)^(k*(n+1)) at hh'
      rw [mul_comm k (n+1),pow_mul,inv_pow,inv_pow] at hh'
      rw [mul_pow]
      exact (le_div_iff₀ (by positivity : 0<(rate^(n+1))^k)).mp (by
        simpa [div_eq_mul_inv] using hh')
  by_contra h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K (lt_of_not_ge h)
  exact (not_lt_of_ge (hall k)) hk

def gapCap (n : ℕ) (q : ℝ) : ℝ :=
  Real.log ((blockCount n:ℝ)/(1-q))/((n+1:ℕ):ℝ)/Real.log 5

theorem cap_lt {q : ℝ} (hq : q<1/3) (n : ℕ) :
    gapCap n q < Real.log 3/Real.log 5 := by
  have hq1 : 0<1-q := by linarith
  have hN : 0<(blockCount n:ℝ) := by have h := blockCount_ge n; exact_mod_cast (show 0<blockCount n by omega)
  have hD : (blockCount n:ℝ)=2*(3:ℝ)^n := by simp [blockCount]
  have hratio : (blockCount n:ℝ)/(1-q)<(3:ℝ)^(n+1) := by
    apply (div_lt_iff₀ hq1).mpr
    rw [hD,pow_succ]
    have hp : 0<(3:ℝ)^n := by positivity
    nlinarith
  have hl := Real.log_lt_log (by positivity : 0<(blockCount n:ℝ)/(1-q)) hratio
  rw [Real.log_pow] at hl
  unfold gapCap
  have h5 := Real.log_pos (by norm_num : 1<(5:ℝ))
  apply (div_lt_div_iff_of_pos_right h5).mpr
  apply (div_lt_iff₀ (by positivity : 0<((n+1:ℕ):ℝ))).mpr
  simpa [mul_comm] using hl

theorem t_le_cap (n : ℕ) {q t : ℝ} (hq : q<1)
    (H : fraction n q * ((5:ℝ)^t)^(n+1)≤1) : t≤gapCap n q := by
  have hD : 0<(blockCount n:ℝ) := by have h := blockCount_ge n; exact_mod_cast (show 0<blockCount n by omega)
  have hq1 : 0<1-q := by linarith
  have hratio : ((5:ℝ)^t)^(n+1)≤(blockCount n:ℝ)/(1-q) := by
    apply (le_div_iff₀ hq1).mpr
    unfold fraction at H
    have hh := (div_mul_eq_mul_div (1-q) ((blockCount n:ℝ)) (((5:ℝ)^t)^(n+1)))
    rw [hh] at H
    have H' := (div_le_iff₀ hD).mp H
    simpa [mul_comm] using H'
  have hl := Real.log_le_log (by positivity : 0<((5:ℝ)^t)^(n+1)) hratio
  rw [Real.log_pow,Real.log_rpow (by norm_num : 0<(5:ℝ))] at hl
  unfold gapCap
  have h5 := Real.log_pos (by norm_num : 1<(5:ℝ))
  apply (le_div_iff₀ h5).mpr
  apply (le_div_iff₀ (by positivity : 0<((n+1:ℕ):ℝ))).mpr
  calc
    _ = ((n+1:ℕ):ℝ)*(t*Real.log 5) := by ring
    _ ≤ _ := hl

theorem strict_reg_bound (μ : Measure F) [IsFiniteMeasure μ] (hμ : FullSupport μ) :
    ∃ cap : ℝ, cap<Real.log 3/Real.log 5 ∧ ∀ t, regExp μ t → t≤cap := by
  by_cases hp : ∃ t>0, regExp μ t
  · obtain ⟨t,ht,hreg⟩ := hp
    obtain ⟨ht0,C,hC,HC⟩ := hreg
    obtain ⟨n,hn⟩ := escape_small_parameter ht hC
    let q := C*(2*scale (n+1))^t
    have hq0 : 0≤q := by
      dsimp [q]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity [scale_pos (n+1)]) _)
    have hq : q<1/3 := hn
    have hq1 : q<1 := by linarith
    have HE (v : Word) (hv : valid root v) (hst : walk root v=blockStart n) (hvn : 0<v.length) :
        mass μ (v++escapeWord n)≤q*mass μ v := by
      have hw : valid (walk root v) (escapeWord n) := zeros_valid _ _
      have H := child_mass_bound μ ht0 hC HC hv hw hvn (by simp [escapeWord])
      simpa [q,escapeWord] using H
    refine ⟨gapCap n q,cap_lt hq n,?_⟩
    intro u hu
    exact t_le_cap n hq1 (admissible_bound μ hμ n hq0 hq1 HE hu)
  · refine ⟨0,div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)),?_⟩
    intro t ht
    by_contra h
    exact hp ⟨t,lt_of_not_ge h,ht⟩

#print axioms strict_reg_bound
#print axioms mass_partition
#print axioms iterate_surviving
end
end LowerAssouad
