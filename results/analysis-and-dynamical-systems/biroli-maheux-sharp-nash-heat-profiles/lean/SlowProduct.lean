import ExactExamples
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
set_option maxHeartbeats 1000000
noncomputable section
namespace BM
theorem harmonic_index_diverges : ¬ Summable (fun i : ℕ => (index i)⁻¹) := by
  intro h
  have hh : Summable (fun i : ℕ => ((i:ℝ)+1)^(-1:ℝ)) := by
    simpa only [Real.rpow_neg_one,index] using h
  have h' : Summable (fun i : ℕ => ((i+1:ℕ):ℝ)^(-1:ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have h'' : Summable (fun i : ℕ => (i:ℝ)^(-1:ℝ)) := (summable_nat_add_iff (f := fun i : ℕ => (i:ℝ)^(-1:ℝ)) 1).1 h'
  exact (lt_irrefl (-1:ℝ)) ((Real.summable_nat_rpow (p := (-1:ℝ))).1 h'')

theorem log_index_tends : Tendsto (fun i : ℕ => Real.log (index i+Real.exp 1)) atTop atTop := by
  unfold index
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

theorem slow_rate_bound (a t : ℝ) (ha : a<1) (ht : 0<t) :
    ∀ᶠ i : ℕ in atTop, 2*t*rate a i≤Real.log (index i+Real.exp 1) := by
  have h : Tendsto (fun y : ℝ => y^(a-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (show 0<1-a by linarith)
  have hc : 0<(2*t)⁻¹ := inv_pos.mpr (by positivity)
  -- use limit directly on the composite
  have hlim := h.comp log_index_tends
  filter_upwards [(tendsto_order.mp hlim).2 ((2*t)⁻¹) hc] with i hi
  let y := Real.log (index i+Real.exp 1)
  have hy : 0<y := log_index_pos i
  change y^(a-1)<(2*t)⁻¹ at hi
  rw [Real.rpow_sub_one hy.ne'] at hi
  have hi' := (div_lt_iff₀ hy).1 hi
  unfold rate
  change 2*t*y^a≤y
  apply le_of_lt
  -- multiply the bound by 2t instead
  have hh' := mul_lt_mul_of_pos_left hi' (show 0<2*t by positivity)
  have heq : 2*t*((2*t)⁻¹*y)=y := by field_simp [ht.ne']
  rw [heq] at hh'
  exact hh'

theorem borderline_rate_bound (t : ℝ) (ht : 0<t) (ht' : t≤1/2) (i : ℕ) :
    2*t*rate 1 i≤Real.log (index i+Real.exp 1) := by
  unfold rate
  rw [Real.rpow_one]
  nlinarith [mul_nonneg (show 0≤1-2*t by linarith) (log_index_pos i).le]

theorem slow_term_lower (a t : ℝ) (i : ℕ)
    (h : 2*t*rate a i≤Real.log (index i+Real.exp 1)) :
    ((1+Real.exp 1)⁻¹)*(index i)⁻¹≤term a t i := by
  have hp := Real.exp_le_exp.mpr (show -Real.log (index i+Real.exp 1)≤ -2*t*rate a i by linarith)
  rw [Real.exp_neg,Real.exp_log (by linarith [index_pos i,Real.exp_pos 1])] at hp
  refine le_trans ?_ hp
  rw [←mul_inv]
  apply inv_anti₀ (by linarith [index_pos i,Real.exp_pos 1])
  have hi : 1 ≤ index i := by unfold index; linarith [Nat.cast_nonneg (α := ℝ) i]
  nlinarith [mul_nonneg (show 0 ≤ index i-1 by linarith) (Real.exp_nonneg 1)]

theorem slow_term_diverges (a t : ℝ) (ht : 0<t)
    (h : a<1 ∨ (a=1 ∧ t≤1/2)) : ¬Summable (term a t) := by
  have he : ∀ᶠ i : ℕ in atTop, ((1+Real.exp 1)⁻¹)*(index i)⁻¹≤term a t i := by
    rcases h with ha|⟨rfl,ht'⟩
    · filter_upwards [slow_rate_bound a t ha ht] with i hi
      exact slow_term_lower a t i hi
    · exact Eventually.of_forall (fun i => slow_term_lower 1 t i (borderline_rate_bound t ht ht' i))
  intro hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hs' := (summable_nat_add_iff N).2 hs
  have hsmall : Summable (fun i : ℕ => ((1+Real.exp 1)⁻¹)*(index (i+N))⁻¹) :=
    Summable.of_nonneg_of_le (fun i => by positivity [index_pos (i+N)]) (fun i => hN (i+N) (Nat.le_add_left N i)) hs'
  have hpos : 0<1+Real.exp 1 := by positivity
  have hx := hsmall.mul_left (1+Real.exp 1)
  have hx' : Summable (fun i : ℕ => (index (i+N))⁻¹) := by
    have heq : (fun i : ℕ => (1+Real.exp 1)*((1+Real.exp 1)⁻¹*(index (i+N))⁻¹))=(fun i : ℕ => (index (i+N))⁻¹) := by
      funext i
      rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
    rw [←heq]; exact hx
  exact harmonic_index_diverges ((summable_nat_add_iff N).1 hx')

theorem cube_moment_unbounded (a t : ℝ) (ht : 0<t) (hs : ¬Summable (term a t)) :
    ¬BddAbove (Set.range (cubeMoment a t)) := by
  rintro ⟨u,hu⟩
  have hb : ∀ m, cubeMoment a t m≤u := fun m => hu ⟨m,rfl⟩
  have hp : 0<u := (cubeMoment_pos a t 0).trans_le (hb 0)
  have hsum : ∀ m, (∑ i∈Finset.range m, term a t i)≤2*Real.log u := by
    intro m
    have hh := Real.log_le_log (cubeMoment_pos a t m) (hb m)
    rw [cube_log_moment] at hh
    have hl := Finset.sum_le_sum (s := Finset.range m) (fun i _ =>
      (log_one_add_bounds (term_range a t ht.le i).1.le (term_range a t ht.le i).2).1)
    rw [←Finset.sum_div] at hl
    linarith
  exact hs (summable_of_sum_range_le (fun i => Real.exp_nonneg _) hsum)

theorem coin_cylinder_heat_witness {a : ℝ} {K : CoinFacts} (B : CoinRealization a K) {t : ℝ} (ht : 0≤t) (m : ℕ) :
    Real.sqrt (cubeMoment a t m)∈modelHeatSet B.M t := by
  let c : Bits m := fun _ => false
  let F : Bits m→ℝ := fun b => cubeAtom c b/cubeW m
  have hmass : (fun b => cubeW m*F b)=cubeAtom c := by
    funext b
    unfold F
    field_simp [(cubeW_pos m).ne']
  refine ⟨cylFun F,by rw [B.same_measure]; exact cyl_L2 K F,by rw [B.same_measure]; exact cyl_L1 K F,?_,?_⟩
  · rw [B.same_measure,cyl_norm1,hmass,cubeAtom_norm1]
  · rw [B.same_measure,cyl_action_norm B F t ht,hmass,cubeAtom_action,cube_column]

theorem coin_model_not_bdd {a : ℝ} {K : CoinFacts} (B : CoinRealization a K) {t : ℝ} (ht : 0<t)
    (h : a<1 ∨ (a=1 ∧ t≤1/2)) : ¬BddAbove (modelHeatSet B.M t) := by
  rintro ⟨u,hu⟩
  have htest := fun m => hu (coin_cylinder_heat_witness B ht.le m)
  have hup : 0≤u := (Real.sqrt_nonneg _).trans (htest 0)
  have hb : BddAbove (Set.range (cubeMoment a t)) := by
    refine ⟨u^2,?_⟩
    rintro _ ⟨m,rfl⟩
    have hh := htest m
    have hp : (Real.sqrt (cubeMoment a t m))^2≤u^2 := by
      have hh0 := Real.sqrt_nonneg (cubeMoment a t m)
      nlinarith [mul_nonneg (show 0≤u-Real.sqrt (cubeMoment a t m) by linarith)
        (show 0≤u+Real.sqrt (cubeMoment a t m) by linarith)]
    rwa [Real.sq_sqrt (cubeMoment_pos a t m).le] at hp
  exact cube_moment_unbounded a t ht (slow_term_diverges a t ht h) hb

theorem slow_product_companion (K : ClassicalConstructions) (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    ∃ B : FormModel Omega, ModelConservative B ∧ SharpNash a (modelNash B) ∧
      ∀ t>0, (a<1 ∨ (a=1 ∧ t≤1/2)) → ¬ BddAbove (modelHeatSet B t) := by
  obtain ⟨B⟩ := K.product a ha
  refine ⟨B.M,B.conservative,?_ ,fun t ht h => coin_model_not_bdd B ht h⟩
  rw [coin_model_nash B]
  exact prod_sharpNash K.coins a ha
end BM

