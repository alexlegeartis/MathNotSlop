import WitnessAE
import Equality

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ} [Nonempty (Fin n)]
def mass : ℝ := (volume : Measure (V n)).real (active (Classical.arbitrary (Fin n)))
lemma mass_eq (i : Fin n) : (volume : Measure (V n)).real (active i) = (mass (n:=n) : ℝ) := by
  unfold mass Measure.real; rw [active_equal_mass i (Classical.arbitrary _)]
lemma mass_pos : 0 < (mass (n:=n)) := by
  unfold mass Measure.real
  exact ENNReal.toReal_pos (active_measure_pos (Classical.arbitrary (Fin n))).ne' (active_measure_lt_top _).ne

def sc (p : ℝ) : ℝ := (mass (n:=n)) ^ (-1/p)
lemma sc_pos (p : ℝ) : 0 < sc (n:=n) p := Real.rpow_pos_of_pos mass_pos _
lemma sc_pow {p : ℝ} (hp : 0 < p) : sc (n:=n) p ^ p = (mass (n:=n))⁻¹ := by
  unfold sc; rw [← Real.rpow_mul mass_pos.le]
  have he : -1/p*p = (-1:ℝ) := by field_simp
  rw [he, Real.rpow_neg_one]
def TA (p : ℝ) : Matrix (Fin n) (Fin n) ℝ := sc (n:=n) p • 1
lemma TA_det (p : ℝ) : (TA (n:=n) p).det ≠ 0 := by
  simp [TA, Matrix.det_smul, (sc_pos (n:=n) p).ne']
lemma TA_apply (p : ℝ) (x : V n) : TA (n:=n) p *ᵥ x = sc (n:=n) p • x := by simp [TA, Matrix.smul_mulVec]
def ng (p : ℝ) : V n → V n := AG (TA (n:=n) p) tg
lemma ng_scale (p : ℝ) (x : V n) : ng (n:=n) p x = sc (n:=n) p • tg x := by unfold ng AG; rw [TA_apply]

lemma ng_data_active {x : V n} {i : Fin n} (hx : x ∈ active i) (p : ℝ) :
  radius (ng (n:=n) p x) = sc (n:=n) p ∧ direction (ng (n:=n) p x) = (if 0<x i then (-1:ℝ) else 1) • axis i := by
  have hrad : radius (ng (n:=n) p x) = sc (n:=n) p := by
    rw [ng_scale, radius_smul, abs_of_pos (sc_pos p), tg_radius_active hx, mul_one]
  refine ⟨hrad,?_⟩
  rw [direction,hrad,ng_scale,smul_smul,inv_mul_cancel₀ (sc_pos p).ne',one_smul,tg_active hx]
lemma ng_data_inactive {x : V n} (hx : ∀ i, x ∉ active i) (p : ℝ) : ng (n:=n) p x = 0 := by rw [ng_scale,tg_inactive hx,smul_zero]
lemma dir_weight_point {p : ℝ} (hp : 0 < p) (x : V n) (i j : Fin n) :
    weight (ng (n:=n) p) p x * (direction (ng (n:=n) p x) i * direction (ng (n:=n) p x) j) =
      if i=j ∧ x∈active i then sc (n:=n) p ^ p else 0 := by
  by_cases hx : ∃ k, x∈active k
  · obtain ⟨k,hk⟩ := hx
    obtain ⟨hr,hd⟩ := ng_data_active hk p
    have he : ∀ l, x∈active l ↔ l=k := fun l => ⟨fun h => active_uniq h hk, fun h => h ▸ hk⟩
    simp only [weight,hr,hd,Pi.smul_apply,smul_eq_mul,axis,he]
    by_cases hi : i=k <;> by_cases hj : j=k <;> by_cases hs : 0<x k
    <;> simp_all <;> ring
    all_goals intro hh; exact False.elim (hj hh.symm)
  · have hh : ∀ i, x∉active i := fun i h => hx ⟨i,h⟩
    rw [weight, ng_data_inactive hh p, radius_eq_zero.mpr rfl, Real.zero_rpow hp.ne', zero_mul]
    simp [hh]

lemma ng_iso (lip : LipSobolev n) {p : ℝ} (hp : 1 ≤ p) : Isotropic (rep volume (ng (n:=n) p) p) := by
  intro i j
  have hp0 : 0 < p := by linarith
  have hm : Measurable (ng (n:=n) p) := AG_measurable (TA (n:=n) p) (tg_measurable (n:=n))
  unfold rep
  rw [integral_map (f:=fun u : V n => u i * u j) (measurable_direction.comp hm).aemeasurable (by fun_prop),
    den_integral _ _ (weight_measurable hm hp0.le) (weight_nonneg _ _)]
  simp_rw [Function.comp_apply, dir_weight_point hp0]
  by_cases h : i=j
  · subst j; simp only [true_and, if_true]
    rw [show (fun x : V n => if x ∈ active i then sc (n:=n) p ^ p else 0) =
      (active i).indicator (fun _ => sc (n:=n) p ^ p) from rfl, integral_indicator_const _ (active_open i).measurableSet,
      mass_eq i, sc_pow hp0, smul_eq_mul, mul_inv_cancel₀ mass_pos.ne']
  · simp [h]

lemma rep_ng_cross (lip : LipSobolev n) {p : ℝ} (hp : 1 ≤ p) : CrossAxes (rep volume (ng (n:=n) p) p) := by
  let ν := rep volume (ng (n:=n) p) p
  have hw := weight_AG_integrable volume (tg_measurable (n:=n)) (by linarith : 0≤p) (tent_sobolev lip hp).gi (TA (n:=n) p)
  haveI : IsFiniteMeasure ν := rep_finite volume _ _ hw
  have hi : Isotropic ν := ng_iso lip hp
  have haxes : ∀ᵐ u ∂ν, ∃ i : Fin n, u = axis i ∨ u = -axis i := by
    have hset : MeasurableSet {u : V n | ∃ i : Fin n, u=axis i ∨ u=-axis i} := by
      rw [show {u : V n | ∃ i : Fin n, u=axis i ∨ u=-axis i} = ⋃ i, ({axis i} : Set (V n)) ∪ {-axis i} from by ext; simp [or_comm]]
      exact MeasurableSet.iUnion fun _ => (measurableSet_singleton _).union (measurableSet_singleton _)
    have hm : Measurable (ng (n:=n) p) := AG_measurable (TA (n:=n) p) (tg_measurable (n:=n))
    change ∀ᵐ u ∂Measure.map (direction ∘ ng (n:=n) p) (den volume (weight (ng (n:=n) p) p)), _
    rw [ae_map_iff (measurable_direction.comp hm).aemeasurable hset]
    unfold den
    rw [ae_withDensity_iff ((weight_measurable hm (by linarith : 0≤p)).ennreal_ofReal)]
    filter_upwards with x hx
    by_cases h : ∃ i, x∈active i
    · obtain ⟨i,hi⟩ := h
      change ∃ i, direction (ng (n:=n) p x) = axis i ∨ direction (ng (n:=n) p x) = -axis i
      rw [(ng_data_active hi p).2]
      refine ⟨i,?_⟩; split <;> simp
    · have hnone : ∀i, x∉active i := fun i hh => h ⟨i,hh⟩
      have hz := ng_data_inactive hnone p
      apply False.elim; apply hx
      simp [weight,hz,radius_eq_zero.mpr (rfl : (0:V n)=0),Real.zero_rpow (by linarith : p≠0)]
  refine ⟨1,by simp,?_,?_⟩
  · simpa using haxes
  · intro i
    let S : Set (V n) := {u | u=axis i ∨ u=-axis i}
    have hSm : MeasurableSet S := (measurableSet_singleton _).union (measurableSet_singleton _)
    have H : (fun u : V n => u i * u i) =ᵐ[ν] S.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [haxes] with u hu
      obtain ⟨j,hj|hj⟩ := hu
      · subst u; by_cases h : i=j
        · subst j; simp [S,axis]
        · have hh : axis j ∉ S := by
            intro hh; rcases hh with hh|hh <;> have he := congrFun hh j <;> simp [axis,h,Ne.symm h] at he
          simp [S,Set.indicator_of_notMem hh,axis,h]
      · subst u; by_cases h : i=j
        · subst j; simp [S,axis]
        · have hh : -axis j ∉ S := by
            intro hh; rcases hh with hh|hh <;> have he := congrFun hh j <;> simp [axis,h,Ne.symm h] at he
          simp [S,Set.indicator_of_notMem hh,axis,h]
    have hint := integral_congr_ae H
    rw [hi i i, if_pos rfl] at hint
    change (1:ℝ) = ∫ u, S.indicator (1 : V n → ℝ) u ∂ν at hint
    rw [integral_indicator_one hSm] at hint
    simpa [S] using hint.symm

lemma tent_product_eq (ball : BallVolume n) (lip : LipSobolev n) {p : ℝ} (hp : 2 < p) :
    GKV volume (tg : V n → V n) p * GD volume (tg : V n → V n) p ^ (1/p) = volp n p * factor n p := by
  have hp0 : 0 < p := by linarith
  let ν := rep volume (ng (n:=n) p) p
  have hf := tent_sobolev lip (by linarith : 1≤p)
  have hw := weight_AG_integrable volume (tg_measurable (n:=n)) hp0.le hf.gi (TA (n:=n) p)
  haveI : IsFiniteMeasure ν := rep_finite volume _ _ hw
  have hu : UnitMeasure ν := rep_unit volume _ _ (AG_measurable _ (tg_measurable (n:=n))) hp0
  have hi : Isotropic ν := ng_iso lip (by linarith)
  have hc : CrossAxes ν := rep_ng_cross lip (by linarith)
  have hv := ((ball ν hu hi p (by linarith)).2 hp.ne').mpr hc
  have hd := D_cross ν hu hi hc hp0
  have hh : KV ν p * D ν p ^ (1/p) = volp n p * factor n p := by rw [hv,hd]; simp [factor,hp.le]
  rw [show KV ν p = GKV volume (ng (n:=n) p) p from rep_KV volume _ _ (AG_measurable _ (tg_measurable (n:=n))) hp0.le,
      show D ν p = GD volume (ng (n:=n) p) p from rep_D volume _ _ (AG_measurable _ (tg_measurable (n:=n))) hp0.le hw,
      show ng (n:=n) p = AG (TA (n:=n) p) tg from rfl, invariance volume tg hp0 (TA (n:=n) p) (TA_det p)] at hh
  exact hh

lemma tent_equality (ball : BallVolume n) (lip : LipSobolev n) (polar : PolarFormula n)
    (acl : NoFlatDirections n) (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) :
    Sobolev p (tent : V n → ℝ) tg ∧ NZ (tent : V n → ℝ) ∧
    SI (tg : V n → V n) p ^ (-(1/(n:ℝ))) = coefficient n p * GD volume (tg : V n → V n) p ^ (1/((n:ℝ)*p)) := by
  have hp1 : 1 ≤ p := by linarith
  have hf := tent_sobolev lip hp1
  have hspan := gradient_spans acl hp1 hf tent_nz
  have ⟨hk,hs⟩ := polar tg p hp1 hf.gm hf.gi hspan
  have hprod := tent_product_eq ball lip hp
  refine ⟨hf,tent_nz,?_⟩
  rw [hs, coefficient, if_neg (by linarith : p≠1), constantP,mul_assoc (n:ℝ)]
  exact algebra_eq n (by omega) (by linarith) hk (GD_nonneg _ _ _)
    (mul_pos (volp_pos n (by linarith)) (factor_pos (by omega) (by linarith))) hprod
end Haddad
