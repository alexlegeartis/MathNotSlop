import BirthBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
open Set Finset
open scoped BigOperators
noncomputable section
namespace HJ
lemma phi_continuousOn (m : ℕ) {S : Set ℝ} (hS : ∀ x∈S,x<1) : ContinuousOn (phi m) S := by
  unfold phi
  apply continuousOn_finsetProd
  intro i hi
  apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
  intro x hx
  have H := hS x hx
  have H' : 0<(i:ℝ)+1-x := by linarith [show 0≤(i:ℝ) by positivity]
  exact H'.ne'
lemma rate_continuousOn (m : ℕ) {S : Set ℝ} (hS : ∀ x∈S,0<x ∧ x<1) :
    ContinuousOn (rate m) S := by
  unfold rate
  apply (continuousOn_const.add ((phi_continuousOn m (fun x hx => (hS x hx).2)).log _)).div continuousOn_id
  · intro x hx
    exact (hS x hx).1.ne'
  · intro x hx
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (phi_ge_one m (hS x hx).1 (hS x hx).2))

lemma phi_ge_first {m : ℕ} (hm : 2≤m) {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    1/(1-x)≤phi m x := by
  unfold phi
  have H (i : ℕ) : 1≤((i:ℝ)+1)/((i:ℝ)+1-x) := by
    apply (le_div_iff₀ (by linarith [show 0≤(i:ℝ) by positivity])).2
    linarith
  have H0 : 0∈range (m-1) := mem_range.mpr (by omega)
  have E := Finset.prod_erase_mul (range (m-1)) (fun i : ℕ => ((i:ℝ)+1)/((i:ℝ)+1-x)) H0
  rw [←E]
  have HE : 1≤∏ i ∈ (range (m-1)).erase 0, ((i:ℝ)+1)/((i:ℝ)+1-x) :=
    Finset.one_le_prod (fun i hi => H i)
  simpa using mul_le_mul_of_nonneg_right HE (show 0≤((0:ℝ)+1) / ((0:ℝ)+1-x) by exact zero_le_one.trans (by simpa using H 0))

lemma min_exists {m : ℕ} (hm : 2≤m) : ∃ θ, MinPoint m θ := by
  let C := rate m (1/2)
  have hC : 0<C := rate_pos hm (by norm_num) (by norm_num)
  have hlogm : 0<Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (show 1<m by omega))
  let a := min (1/4 : ℝ) (Real.log (m:ℝ)/(C+1))
  let b := min (1/4 : ℝ) (Real.exp (-(C+1)))
  have ha : 0<a := lt_min (by norm_num) (div_pos hlogm (by positivity))
  have hb : 0<b := lt_min (by norm_num) (Real.exp_pos _)
  have ha1 : a≤1/4 := min_le_left .. 
  have hb1 : b≤1/4 := min_le_left ..
  let S := Icc a (1-b)
  have hmid : (1/2:ℝ)∈S := ⟨by linarith,by linarith⟩
  have hS (x : ℝ) (hx : x∈S) : 0<x ∧ x<1 := ⟨ha.trans_le hx.1,by linarith [hx.2]⟩
  obtain ⟨θ,hθS,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hmid⟩ (rate_continuousOn m hS)
  have hCmin : rate m θ≤C := hMin hmid
  refine ⟨θ,(hS θ hθS).1,(hS θ hθS).2,?_⟩
  intro x hx hx1
  by_cases hxs : x∈S
  · exact hMin hxs
  · apply hCmin.trans
    have Hφ : 0≤Real.log (phi m x) := Real.log_nonneg (phi_ge_one m hx hx1)
    have hsplit : x<a ∨ 1-b<x := by
      by_contra! h
      exact hxs h
    rcases hsplit with hleft|hright
    · have hleft' := hleft.trans_le (show a≤Real.log (m:ℝ)/(C+1) from min_le_right ..)
      have H := (lt_div_iff₀ (show 0<C+1 by positivity)).mp hleft'
      unfold rate
      apply (le_div_iff₀ hx).2
      nlinarith only [H,Hφ,hx]
    · have Hpos : 0<1-x := by linarith
      have HB : 1-x<Real.exp (-(C+1)) := by
        have hB : b≤Real.exp (-(C+1)) := min_le_right ..
        linarith
      have Hlog := Real.log_lt_log Hpos HB
      rw [Real.log_exp] at Hlog
      have H' := Real.log_le_log (one_div_pos.mpr Hpos) (phi_ge_first hm hx hx1)
      rw [one_div,Real.log_inv] at H'
      unfold rate
      apply (le_div_iff₀ hx).2
      nlinarith only [Hlog,H',hlogm,mul_le_mul_of_nonneg_left hx1.le hC.le]

lemma midpoint_phi {m : ℕ} (hm : 2≤m) {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) (hne : x≠y) :
    (phi m ((x+y)/2))^2<phi m x*phi m y := by
  let z := (x+y)/2
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : z<1 := by dsimp [z]; linarith
  let f (t : ℝ) (i : ℕ) := ((i:ℝ)+1)/((i:ℝ)+1-t)
  have hpos (t : ℝ) (ht : t<1) (i : ℕ) : 0<f t i := by
    dsimp [f]
    exact div_pos (by positivity) (by linarith [show 0≤(i:ℝ) by positivity])
  have H (i : ℕ) : f z i*f z i<f x i*f y i := by
    let d := (i:ℝ)+1
    have hd : 0<d := by dsimp [d]; positivity
    have hdx : 0<d-x := by dsimp [d]; linarith [show 0≤(i:ℝ) by positivity]
    have hdy : 0<d-y := by dsimp [d]; linarith [show 0≤(i:ℝ) by positivity]
    have hdz : 0<d-z := by dsimp [d]; linarith [show 0≤(i:ℝ) by positivity]
    have H' : (d-x)*(d-y)<(d-z)*(d-z) := by
      dsimp [z]
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    change d/(d-z)*(d/(d-z))<d/(d-x)*(d/(d-y))
    rw [div_mul_div_comm,div_mul_div_comm]
    exact (div_lt_div_iff₀ (mul_pos hdz hdz) (mul_pos hdx hdy)).2
      (mul_lt_mul_of_pos_left H' (mul_pos hd hd))
  have Hprod := Finset.prod_lt_prod_of_nonempty (s:=range (m-1))
    (f:=fun i => f z i*f z i) (g:=fun i => f x i*f y i)
    (fun i _ => mul_pos (hpos z hz1 i) (hpos z hz1 i))
    (fun i _ => H i) ⟨0,mem_range.mpr (by omega)⟩
  simpa only [Finset.prod_mul_distrib,phi,pow_two,f,z] using Hprod

lemma midpoint_log_phi {m : ℕ} (hm : 2≤m) {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) (hne : x≠y) :
    2*Real.log (phi m ((x+y)/2))<Real.log (phi m x)+Real.log (phi m y) := by
  have H := midpoint_phi hm hx hx1 hy hy1 hne
  have hz : 0<(x+y)/2 := by positivity
  have hz1 : (x+y)/2<1 := by linarith
  have Hp (z : ℝ) (h : 0<z) (h' : z<1) : 0<phi m z :=
    lt_of_lt_of_le zero_lt_one (phi_ge_one m h h')
  have HL := Real.log_lt_log (sq_pos_of_pos (Hp _ hz hz1)) H
  rw [pow_two,Real.log_mul (Hp _ hz hz1).ne' (Hp _ hz hz1).ne',
    Real.log_mul (Hp _ hx hx1).ne' (Hp _ hy hy1).ne'] at HL
  linarith

lemma min_unique {m : ℕ} (hm : 2≤m) {x y : ℝ} (hx : MinPoint m x) (hy : MinPoint m y) : x=y := by
  by_contra hne
  have hxy : rate m x=rate m y := le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)
  let z := (x+y)/2
  have hz : 0<z := by dsimp [z]; linarith [hx.1,hy.1]
  have hz1 : z<1 := by dsimp [z]; linarith [hx.2.1,hy.2.1]
  have F (t : ℝ) (ht : 0<t) : t*rate m t=Real.log (m:ℝ)+Real.log (phi m t) := by
    unfold rate; field_simp
  have Fx := F x hx.1
  have Fy := F y hy.1
  have Fz := F z hz
  have H := midpoint_log_phi hm hx.1 hx.2.1 hy.1 hy.2.1 hne
  have Hmin := mul_le_mul_of_nonneg_left (hx.2.2 z hz hz1) hz.le
  rw [hxy] at Fx Hmin
  change 2*Real.log (phi m z)<_ at H
  dsimp [z] at Fz Hmin
  nlinarith only [Fx,Fy,Fz,Hmin,H]
theorem unique_minimum {m : ℕ} (hm : 2≤m) : ∃! θ, MinPoint m θ := by
  obtain ⟨θ,hθ⟩ := min_exists hm
  exact ⟨θ,hθ,fun y hy => min_unique hm hy hθ⟩
end HJ
