import BarrierConcreteLower
import BarrierUpperBridge
import BarrierExpTail
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def upperMass (ε C : ℝ) (x : ℕ) :=
  laplaceSum ε (scaleL x)*(∑ p ∈ primeWindow ε C x,(1:ℝ)/p)

theorem upper_weight_pos {ε : ℝ} (hε : 0<ε) {x : ℕ} (hL : 0<scaleL x) :
    0<upperLaplaceWeight ε x := by
  unfold upperLaplaceWeight
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by positivity) _

theorem concrete_upper_bound {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    ∀ᶠ x : ℕ in atTop, (relaxedCount ε C x:ℝ)/x ≤
      (Real.exp (-upperMass ε C x)+Real.exp (-(2+ε)*(scaleL x)^2)+
        Real.exp (-(7/10)*Real.log (x:ℝ)))/upperLaplaceWeight ε x := by
  classical
  dsimp only
  let C := 1000*(1+ε)
  have hc : 0<C := by dsimp [C];positivity
  have hmass := upper_laplace_rate hε hc hmert
  have hq : ∀ᶠ x : ℕ in atTop, 0<(scaleL x)^2 :=
    (scaleL_atTop.eventually_gt_atTop 0).mono fun _ h => pow_pos h _
  have hM : ∀ᶠ x : ℕ in atTop, 0≤upperMass ε C x :=
    (scaleL_atTop.eventually_gt_atTop 0).mono fun x hL => by
      unfold upperMass laplaceSum
      apply mul_nonneg _ (Finset.sum_nonneg fun p _ => by positivity)
      apply Finset.sum_nonneg
      intro i hi
      have H : (((i+1:ℕ):ℝ))≤ε*scaleL x :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans
          (Nat.floor_le (by positivity))
      rw [sub_nonneg,div_le_iff₀ (mul_pos hε hL),one_mul]
      exact H
  have hevent := factorial_tail_at_scale (upperMass ε C) (fun x => (scaleL x)^2)
    (fun x => 2*truncHalf ε x+1) (ε/2) (by positivity) hq hM hmass
    ((trunc_budget hε).mono fun x h => by
      refine le_trans ?_ h.1
      nlinarith only [mul_nonneg hε.le (sq_nonneg (scaleL x))])
  filter_upwards [hevent,hM,trunc_budget hε,crt_integer_transfer_error C hc,
    ((upperIndex_atTop hc).comp scaleL_atTop).eventually_gt_atTop 0,
    window_numberLabels_eventually ε hε,scaleL_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℕ)] with x hevt hM hxk he hY hm hL hx
  change (relaxedCount ε C x:ℝ)/x ≤
    (Real.exp (-upperMass ε C x)+Real.exp (-(2+ε)*(scaleL x)^2)+
      Real.exp (-(7/10)*Real.log (x:ℝ)))/upperLaplaceWeight ε x
  let P := primeWindow ε C x
  let m := numberLabels ε (scaleL x)
  let y := upperIndex C (scaleL x)
  let k := truncHalf ε x
  let r := 2*k+1
  let z (j : Fin m) := (((j.val+1:ℕ):ℝ)/(ε*scaleL x))
  let b (j : Fin m) := labelCount ε j.val
  let f (j : ℕ) := 1-(residueLabel m j).elim 1 z
  let v (p : ℕ) := (∑ j ∈ Finset.range p,f j)/(p:ℝ)
  let E := ∑ t ∈ P.powerset, if t.card ≤ 2*k then
      ∏ p ∈ t, ∑ j ∈ Finset.range p, |f j| else 0
  have hm4 : m≤m^4 := by
    calc
      _ ≤ m*m := by nlinarith
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp p (h:p∈P) : m<p := hm4.trans_lt (primeWindow_mem_lower h)
  have hz0 j : 0<z j := by dsimp [z];positivity
  have hz1 (j : Fin m) : z j≤1 := by
    dsimp [z]
    apply (div_le_iff₀ (mul_pos hε hL)).mpr
    rw [one_mul]
    exact (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)).trans (Nat.floor_le (by positivity))
  have hs : ∑ p ∈ P,v p = upperMass ε C x := upper_mean_total P ε (scaleL x) hp
  have hf (i : ℕ) : f i ∈ Set.Icc (0:ℝ) 1 := by
    change (1-(residueLabel m i).elim 1 z) ∈ _
    rw [← hit_weight_matches_label]
    exact hit_weight_bounds hε hL i
  have hv (p : ℕ) (h:p∈P) : v p≤1 := by
    have H0 : (0:ℝ)<p := by exact_mod_cast (Nat.zero_le _ |>.trans_lt (hp p h))
    apply (div_le_iff₀ H0).mpr
    simpa [Finset.card_range] using
      (Finset.sum_le_sum (s:=Finset.range p) (fun i _ => (hf i).2))
  have hv0 (p : ℕ) (h:p∈P) : 0≤v p :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hf i).1) (Nat.cast_nonneg _)
  have hprod := absent_prod_exp P v hv
  rw [hs] at hprod
  have htail : (∑ t ∈ P.powersetCard r, ∏ p ∈ t,v p) ≤
      Real.exp (-(2+ε)*(scaleL x)^2) := by
    have Hr : (0:ℝ)<r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hF : (∑ t ∈ P.powersetCard r, ∏ p ∈ t,v p) ≤ (∑ p ∈ P,v p)^r/(r.factorial:ℝ) :=
      (le_div_iff₀ Hr).mpr (by rw [mul_comm]; exact factorial_esym_le_pow P v hv0 r)
    rw [hs] at hF
    refine hF.trans ?_
    have hB := div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (pow_nonneg hM r) (Real.one_le_exp_iff.mpr hM)) Hr.le
    refine hB.trans ?_
    rw [show -(2*(1+ε/2))=-(2+ε) by ring] at hevt
    exact hevt
  have hsum (p : ℕ) (h:p∈P) : (∑ j ∈ Finset.range p, |f j|)≤m := by
    rw [upper_residue_absolute_sum ε (scaleL x) p (hp p h) hε hL]
    unfold laplaceSum
    simpa [m] using
      (Finset.sum_le_sum (s:=Finset.range m) (fun j _ =>
        sub_le_self (1:ℝ) (show 0≤(((j+1:ℕ):ℝ)/(ε*scaleL x)) by positivity)))
  have hy : P.card≤y := by
    calc
      P.card ≤ (Nat.primesLE y).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ y := by
        have H : Nat.primesLE y ⊆ (Finset.range y).image Nat.succ := by
          intro p hp
          rw [Nat.mem_primesLE] at hp
          refine Finset.mem_image.mpr ⟨p-1,Finset.mem_range.mpr ?_,?_⟩ <;> have := hp.2.pos <;> omega
        exact (Finset.card_le_card H).trans (by rw [Finset.card_image_of_injective _ Nat.succ_injective,Finset.card_range])
  have hm0 : 0<m := by omega
  have hmy : 1≤m*y := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm0.ne' hY.ne')
  have hE : E≤((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r := by
    have H : (∑ T ∈ P.powerset, if T.card ≤ r then (m:ℝ)^T.card else 0) ≤ ((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r := by
      exact_mod_cast bounded_residue_patterns P m y r hy hmy
    refine le_trans ?_ H
    apply Finset.sum_le_sum
    intro t ht
    split_ifs with h h'
    · simpa only [Finset.prod_const] using Finset.prod_le_prod
        (fun p _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (fun p h => hsum p ((Finset.mem_powerset.mp ht) h))
    · omega
    · positivity
    · exact le_rfl
  have hx0 : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
  have hE' : E/(x:ℝ) ≤ Real.exp (-(7/10)*Real.log (x:ℝ)) := by
    apply (div_le_div_of_nonneg_right hE hx0.le).trans
    have ha : (m:ℝ)≤C*scaleL x := by
      have H : (m:ℝ)≤ε*scaleL x := Nat.floor_le (by positivity)
      dsimp [C]
      nlinarith only [H,hL,hε]
    have hb : (r:ℝ)≤(C/5)*(scaleL x)^2 := by
      have H : (r:ℝ)≤103*(1+ε)*(scaleL x)^2 := hxk.2
      dsimp [C]
      nlinarith only [H,sq_nonneg (scaleL x),mul_nonneg hε.le (sq_nonneg (scaleL x))]
    simpa only [zero_add] using he m r 0 hm0 ha (by simpa only [zero_add] using hb)
  have hZ : upperLaplaceWeight ε x ≤ ∏ j : Fin m,z j^b j := by
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ =>
      (((j+1:ℕ):ℝ)/(ε*scaleL x))^labelCount ε j)]
    exact upper_rpow_relaxation hε hL x rfl
  have hZ0 := upper_weight_pos hε hL
  have HC := finite_window_count_upper P x k (fun p hp => primeWindow_mem_prime hp) hp z b hz0 hz1
  change (relaxedCount ε C x:ℝ) ≤
    ((x:ℝ)*((∏ p ∈ P,(1-v p))+(∑ t ∈ P.powersetCard r,∏ p ∈ t,v p))+E)/
      (∏ j : Fin m,z j^b j) at HC
  have H := (le_div_iff₀ (hZ0.trans_le hZ)).mp HC
  have HH :
      (relaxedCount ε C x:ℝ)*upperLaplaceWeight ε x ≤
        (x:ℝ)*(Real.exp (-upperMass ε C x)+Real.exp (-(2+ε)*(scaleL x)^2))+
          Real.exp (-(7/10)*Real.log (x:ℝ))*(x:ℝ) :=
    ((mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)).trans H).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hprod htail) hx0.le)
        ((div_le_iff₀ hx0).mp hE'))
  apply (le_div_iff₀ hZ0).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hx0).mpr
  linarith only [HH]

#print axioms concrete_upper_bound
end OSP.Erdos413
