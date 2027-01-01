import Approx
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def SmallSq (μ : Measure Ω) (U : ℕ→RV Ω) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ η : ℝ,0<η ∧ ∀ n : ℕ,0<n → ∀ s : Set Ω, MeasurableSet s →
    μ.real s≤η → sqMom (μ.restrict s) (U n)≤ε

theorem scRV_sub (n : ℕ) (D E : ℕ→RV Ω) :
    scRV n (fun i w=>D i w-E i w)=(fun w=>scRV n D w-scRV n E w) := by
  simp only [scRV_eq,sumRV_sub,mul_sub]
theorem avgRV_sub (n : ℕ) (D E : ℕ→RV Ω) :
    avgRV n (fun i w=>D i w-E i w)=(fun w=>avgRV n D w-avgRV n E w) := by
  simp only [avgRV_eq,sumRV_sub,mul_sub]

theorem scRV_fourth_int [IsFiniteMeasure μ] {D : ℕ→RV Ω} {L : ℝ}
    (hD : ∀ i, Measurable (D i)) (hL0 : 0≤L) (hL : ∀ i w,|D i w|≤L) (n : ℕ) :
    Integrable (fun w=>scRV n D w^4) μ := by
  rw [scRV_eq]
  simp only [mul_pow]
  exact (bounded_pow_int (μ:=μ) (by positivity : 0≤(n:ℝ)*L)
    (sumRV_meas hD n) (sum_abs_bound hL n) 4).const_mul _

theorem sqMom_restrict_le {s : Set Ω} {f : RV Ω} (hf : SqInt μ f) :
    sqMom (μ.restrict s) f≤sqMom μ f :=
  integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _=>sq_nonneg _) hf.2

theorem set_sq_bound {s : Set Ω} (hs : MeasurableSet s) {X Y : RV Ω}
    (hX : SqInt μ X) (hY : SqInt μ Y) (hY4 : Integrable (fun w=>Y w^4) μ) {K : ℝ} (hK : 0<K)
    [IsFiniteMeasure μ] :
    sqMom (μ.restrict s) X≤
      2*sqMom μ (fun w=>X w-Y w)+2*(fourthMom μ Y/K+K*μ.real s) := by
  have hD := sqInt_sub hX hY
  let ν := μ.restrict s
  have hX' := hX.2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have hY' := hY.2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have hD' := hD.2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have hY4' := hY4.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have H := ex_mono hX' ((hD'.const_mul 2).add (hY'.const_mul 2))
    (Eventually.of_forall fun w=>by change X w^2≤2*(X w-Y w)^2+2*Y w^2; nlinarith [sq_nonneg (X w-2*Y w)])
  change sqMom ν X≤ex ν (fun w=>2*(X w-Y w)^2+2*Y w^2) at H
  rw [ex_add (hD'.const_mul 2) (hY'.const_mul 2),ex_scale,ex_scale] at H
  have H' := ex_mono hY' ((hY4'.const_mul K⁻¹).add (integrable_const K))
    (Eventually.of_forall fun w=>by
      change Y w^2≤K⁻¹*Y w^4+K
      rw [←div_eq_inv_mul]
      have hh : Y w^2-K≤Y w^4/K := (le_div_iff₀ hK).2 (by nlinarith [sq_nonneg (Y w^2-K)])
      linarith)
  change sqMom ν Y≤ex ν (fun w=>K⁻¹*Y w^4+K) at H'
  rw [ex_add (hY4'.const_mul K⁻¹) (integrable_const K),ex_scale] at H'
  have hconst : ex ν (fun _=>K)=ν.real univ*K := by simp [ex,integral_const,smul_eq_mul]
  rw [hconst] at H' 
  change sqMom ν Y≤K⁻¹*fourthMom ν Y+ν.real univ*K at H'
  have H4 : fourthMom ν Y≤fourthMom μ Y :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _=>by positivity) hY4
  have Hν : ν.real univ=μ.real s := by simp [ν,Measure.real,Measure.restrict_apply,hs]
  rw [Hν] at H'
  have HM := mul_le_mul_of_nonneg_left H4 (inv_nonneg.mpr hK.le)
  simp only [←div_eq_inv_mul] at HM
  rw [←div_eq_inv_mul] at H'
  have HD := sqMom_restrict_le (s:=s) hD
  change sqMom ν X≤2*sqMom ν (fun w=>X w-Y w)+2*sqMom ν Y at H
  change sqMom ν X≤2*sqMom μ (fun w=>X w-Y w)+2*(fourthMom μ Y/K+K*μ.real s)
  nlinarith

theorem stationary_uniform_sq [IsProbabilityMeasure μ] (hCE : BoundedCE μ) {H : Hist Ω}
    {D : ℕ→RV Ω} (hD : MDS μ H D) (hSq : ∀ i,SqInt μ (D i)) (hLaw : SameLaw μ D) :
    SmallSq μ (fun n=>scRV n D) := by
  intro ε he
  obtain ⟨L,hL⟩ := ((tendsto_order.1 (tail_L2 (hSq 0))).2 (ε/8) (by positivity)).exists
  obtain ⟨T⟩ := centeredTrunc_exists hCE hD (L:=(L:ℝ)) (by positivity)
  have hA := T.A_mds hD (by positivity)
  have hE := hD.sub hA
  have hASq (i : ℕ) : SqInt μ (T.A i) :=
    sqInt_bounded (hA.meas i) (by positivity) (Eventually.of_forall (T.A_bound (by positivity) i))
  have hESq (i : ℕ) := sqInt_sub (hSq i) (hASq i)
  have hErr (i : ℕ) : sqMom μ (fun w=>D i w-T.A i w)≤ε/8 := by
    refine (T.error_L2 hD (by positivity) hSq i).trans ?_
    rw [law_tail2 hD.meas hLaw]
    exact hL.le
  let C := 4*(2*(L:ℝ))^4
  let K := 8*(C+1)/ε
  have hC : 0≤C := by positivity
  have hK : 0<K := by positivity
  refine ⟨ε/(8*K),by positivity,?_⟩
  intro n hn s hs hμ
  have hErrN : sqMom μ (fun w=>scRV n D w-scRV n T.A w)≤ε/8 := by
    rw [←scRV_sub,square_scaled hE hESq hn]
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    have H := sum_le_sum (s:=range n) (fun i _=>hErr i)
    simpa [sum_const,card_range,nsmul_eq_mul,mul_comm] using H
  have H4 : fourthMom μ (scRV n T.A)≤C := fourth_scaled hA (by positivity) (T.A_bound (by positivity)) hn
  have hY := sqInt_scRV (μ:=μ) hASq n
  have hX := sqInt_scRV (μ:=μ) hSq n
  have hY4 := scRV_fourth_int (μ:=μ) hA.meas (by positivity) (T.A_bound (by positivity)) n
  have H := set_sq_bound hs hX hY hY4 hK
  have HC : C/K≤ε/8 := by
    apply (div_le_iff₀ hK).2
    unfold K
    have H : ε/8*(8*(C+1)/ε)=C+1 := by field_simp [he.ne'] <;> ring
    rw [H]; linarith
  have Hμ : K*μ.real s≤ε/8 := by
    refine (mul_le_mul_of_nonneg_left hμ hK.le).trans ?_
    field_simp [hK.ne'] <;> ring_nf <;> linarith
  have H4' := div_le_div_of_nonneg_right H4 hK.le
  linarith

end RS
