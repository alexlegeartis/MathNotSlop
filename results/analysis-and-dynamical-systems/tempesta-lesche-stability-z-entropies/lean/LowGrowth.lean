import LowModulus
namespace ZE
open Set Filter
open scoped BigOperators Topology

lemma iter_dilation (G:GroupLog) {A r:ℝ} (hA:1<A) (hr:1<r)
    (H:∀ x:ℝ,0<x → r*h G x≤h G (A*x)) (x:ℝ) (hx:0<x) :
    ∀ j:ℕ,h G ((1/A)^j*x)≤(1/r)^j*h G x:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih=>
    have hAp:0<A:=by linarith
    have hrp:0<r:=by linarith
    have hz:0<(1/A)^(j+1)*x:=by positivity
    have I:=H _ hz
    rw [show A*((1/A)^(j+1)*x)=(1/A)^j*x by
      rw [pow_succ];field_simp] at I
    have J: h G ((1/A)^(j+1)*x)≤((1/r)^j*h G x)/r:=
      (le_div_iff₀ hrp).mpr (by linarith [I,ih])
    calc
      _≤((1/r)^j*h G x)/r:=J
      _=(1/r)^(j+1)*h G x:=by rw [pow_succ];ring

/-- Global multiplicative growth implies a positive uniform power
    bound under contractions. -/
theorem dilation_ratio_power (G:GroupLog) (D:Dilation G) :
    ∃ r b:ℝ,0<r ∧ 0<b ∧ ∀ s:ℝ,0≤s → s≤1 → R G s≤r*s^b:=by
  obtain ⟨A,hA,r,hr,H⟩:=dilation_global G D
  have ha:0<A:=by linarith
  have hr0:0<r:=by linarith
  let b:=Real.log r/Real.log A
  have hb:0<b:=div_pos (Real.log_pos hr) (Real.log_pos hA)
  have E:A^b=r:=by
    rw [Real.rpow_def_of_pos ha]
    unfold b
    rw [show Real.log A*(Real.log r/Real.log A)=Real.log r by field_simp [(Real.log_pos hA).ne'],
        Real.exp_log hr0]
  have E':(1/A)^b=1/r:=by rw [Real.div_rpow zero_le_one ha.le,Real.one_rpow,E]
  refine ⟨r,b,hr0,hb,?_⟩
  intro s hs hs1
  apply R_le G
  intro x hx
  rcases hs.eq_or_lt with he|hs
  · rw [←he,ratio,zero_mul,h_zero,zero_div,Real.zero_rpow hb.ne',mul_zero]
  · have hq:0<1/A:=by positivity
    have hq1:1/A<1:=(div_lt_one ha).mpr hA
    obtain ⟨j,hj,hj'⟩:=exists_nat_pow_near_of_lt_one hs hs1 hq hq1
    have I:=iter_dilation G hA hr H x hx j
    have Hs:=h_mono G (mul_nonneg hs.le hx.le) (mul_le_mul_of_nonneg_right hj' hx.le)
    have J:s≤(1/A)^j:=hj'
    have K:(1/A)^j≤A*s:=by
      have hh:=(div_le_iff₀ ha).mp (show (1/A)^j/A≤s by
        simpa [pow_succ,div_eq_mul_inv] using hj.le)
      linarith
    have B:((1/r)^j)≤r*s^b:=by
      calc
        (1/r)^j=(((1/A)^j):ℝ)^b:=by
          rw [←E',←Real.rpow_natCast,←Real.rpow_mul hq.le,←Real.rpow_natCast,
            ←Real.rpow_mul hq.le]
          congr 1;ring
        _≤(A*s)^b:=Real.rpow_le_rpow (by positivity) K hb.le
        _=r*s^b:=by rw [Real.mul_rpow ha.le hs.le,E]
    unfold ratio
    apply (div_le_iff₀ (h_pos G hx)).mpr
    exact (Hs.trans I).trans (mul_le_mul_of_nonneg_right B (h_nonneg G hx.le))

theorem dilation_power_modulus (G:GroupLog) {α:ℝ} (ha0:0<α) (ha1:α<1) (D:Dilation G) :
    ∃ C b:ℝ,0<C ∧ 0<b ∧ ∀ t:ℝ,0≤t → t≤1 → omega G α t≤C*t^b:=by
  obtain ⟨r,b,hr,hb,H⟩:=dilation_ratio_power G D
  refine ⟨gridConst α*r,α*b,mul_pos (gridConst_pos ha1) hr,mul_pos ha0 hb,?_⟩
  intro t ht ht1
  have J:=low_omega_upper G ha0 ha1 ht ht1
  have K:=H (t^α) (Real.rpow_nonneg ht _) (Real.rpow_le_one ht ht1 ha0.le)
  have L:=J.trans (mul_le_mul_of_nonneg_left K (gridConst_pos ha1).le)
  rw [←Real.rpow_mul ht] at L
  rw [mul_assoc]
  exact L

lemma bound_implies_stable (G:GroupLog) {α:ℝ} (ha0:0<α) (ha:α≠1)
    {C b:ℝ} (hC:0<C) (hb:0<b)
    (H:∀ t:ℝ,0≤t → t≤1 → omega G α t≤C*t^b) : Stable G α:=by
  intro ε hε
  let δ:=min 1 ((ε/(2*C))^(1/b))
  have hδ:0<δ:=lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hδ1:δ≤1:=min_le_left _ _
  have E:δ^b≤ε/(2*C):=by
    have J:=Real.rpow_le_rpow hδ.le (min_le_right (1:ℝ) ((ε/(2*C))^(1/b))) hb.le
    rw [←Real.rpow_mul (by positivity : 0≤ε/(2*C)),show 1/b*b=1 by field_simp,Real.rpow_one] at J
    exact J
  refine ⟨δ,hδ,?_⟩
  intro W hW p q hq
  have K:= (chg_le_omega G ha0 ha hW p q hq).trans (H δ hδ.le hδ1)
  have L:=K.trans (mul_le_mul_of_nonneg_left E hC.le)
  rw [show C*(ε/(2*C))=ε/2 by field_simp] at L
  linarith

/-- Failure of a fixed dilation bound yields maximal normalized change
    at every positive radius, via the actual concentration vectors. -/
theorem low_failure_full (G:GroupLog) {α:ℝ} (ha0:0<α) (ha1:α<1) (Fail:¬Dilation G) :
    FullRange G α:=by
  intro t ht ht1
  have hω:=omega_le_one G ha0 ha1.ne ht.le
  by_contra hn
  have ho:omega G α t<1:=lt_of_le_of_ne hω hn
  let τ:=min t (smallT α)
  have hτ:0<τ:=lt_min ht (smallT_pos ha1)
  have hτt:τ≤t:=min_le_left _ _
  have hτδ:τ≤smallT α:=min_le_right _ _
  have hτ1:=hτδ.trans (smallT_le_one ha1)
  let s:=τ^α
  have hs:0<s:=Real.rpow_pos_of_pos hτ _
  have hs1:s≤1:=Real.rpow_le_one hτ.le hτ1 ha0.le
  let K:=gridConst α
  have hK:0<K:=gridConst_pos ha1
  let A:=max 2 (K*(2/s))
  have hA:1<A:=(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  let r:=2-omega G α t
  have hr:1<r:=by unfold r;linarith
  let M:=xW α 2
  have hM:0<M:=xW_pos le_rfl ha1
  have E:∃ x:ℝ,M≤x ∧ h G (A*x)<r*h G x:=by
    by_contra! h
    exact Fail ⟨A,hA,r,hr,M,hM,h⟩
  obtain ⟨x,hxM,hxA⟩:=E
  have hx:=hM.trans_le hxM
  let y:=2/s*x
  have hy:M≤y:=by
    have J:1≤2/s:=(le_div_iff₀ hs).mpr (by linarith)
    exact hxM.trans (le_mul_of_one_le_left hx.le J)
  obtain ⟨W,hW,hyW,hWy⟩:=grid_bracket ha0 ha1 hy
  have hxy:x≤s*xW α W/2:=by
    have I:=mul_le_mul_of_nonneg_left hyW hs.le
    change s*(2/s*x)≤s*xW α W at I
    rw [show s*(2/s*x)=2*x by field_simp] at I
    linarith
  have hXA:xW α W≤A*x:=by
    apply hWy.trans
    unfold y
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le
  let n:=W-2
  have eW:n+1+1=W:=by unfold n;omega
  obtain ⟨p,q,hpq,hc⟩:=spike_low_bound G ha0 ha1 hτ hτδ n
  have hch:=chg_le_omega G ha0 ha1.ne (by omega : 2≤n+1+1) p q (hpq.trans hτt)
  have hc' := hc.trans hch
  rw [eW] at hc'
  change h G (s*xW α W/2)/h G (xW α W)≤omega G α t at hc'
  have HxW:=xW_pos hW ha1
  have hL:=h_mono G hx.le hxy
  have hU:=h_mono G HxW.le hXA
  have hratio:1/r<h G (s*xW α W/2)/h G (xW α W):=by
    apply (div_lt_div_iff₀ (by linarith : 0<r) (h_pos G HxW)).mpr
    linarith [hU.trans_lt hxA,mul_le_mul_of_nonneg_left hL (by linarith : 0≤r)]
  have I:1/r<omega G α t:= hratio.trans_le hc'
  have J:1<omega G α t*r:=(div_lt_iff₀ (by linarith : 0<r)).mp I
  have Hsq:0<(1-omega G α t)^2:=sq_pos_of_pos (by linarith)
  unfold r at J
  nlinarith

theorem low_stability (G:GroupLog) {α:ℝ} (ha0:0<α) (ha1:α<1) :
    Stable G α ↔ Dilation G:=by
  constructor
  · intro H
    by_contra F
    exact (full_not_stable G (low_failure_full G ha0 ha1 F)) H
  · intro D
    obtain ⟨C,b,hC,hb,H⟩:=dilation_power_modulus G ha0 ha1 D
    exact bound_implies_stable G ha0 ha1.ne hC hb H
end ZE
