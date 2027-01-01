import Mathlib.Analysis.MeanInequalitiesPow
import Grid
import H

namespace ZE
open Set Filter
open scoped BigOperators Topology

lemma low_power_oneway {W:ℕ} (hW:0<W) {α:ℝ} (ha0:0<α) (ha1:α<1) (p q:Prob W) :
    power α p-power α q≤uniformPower α W*(tv p q)^α:=by
  have H:∀ i:Fin W,(p i)^α≤(q i)^α+(gain p q i)^α:=by
    intro i
    exact (Real.rpow_le_rpow (p.nonneg i) (gain_bound p q i) ha0.le).trans
      (Real.rpow_add_le_add_rpow (q.nonneg i) (gain_nonneg p q i) ha0.le ha1.le)
  have Hs:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>H i)
  rw [Finset.sum_add_distrib] at Hs
  have HJ:=sum_rpow_low hW ha0 ha1.le (gain p q) (gain_nonneg p q)
  rw [gain_sum] at HJ
  unfold power uniformPower
  linarith

lemma low_power_diff {W:ℕ} (hW:0<W) {α:ℝ} (ha0:0<α) (ha1:α<1) (p q:Prob W) :
    |power α p-power α q|≤uniformPower α W*(tv p q)^α:=by
  have H:=low_power_oneway hW ha0 ha1 p q
  have H':=low_power_oneway hW ha0 ha1 q p
  rw [tv_symm q p] at H'
  exact abs_le.mpr ⟨by linarith, H⟩

lemma chg_low_eq (G:GroupLog) {W:ℕ} (hW:2≤W) {α:ℝ} (ha1:α<1) (p q:Prob W) :
    chg G α p q=|h G (power α p-1)-h G (power α q-1)|/h G (xW α W):=by
  unfold chg h xW
  rw [show 1+(power α p-1)=power α p by ring, show 1+(power α q-1)=power α q by ring,
      show 1+(uniformPower α W-1)=uniformPower α W by ring,
      abs_of_pos (L_pos (uniformPower_low hW ha1))]

lemma low_chg_upper (G:GroupLog) {W:ℕ} (hW:2≤W) {α t:ℝ} (ha0:0<α) (ha1:α<1)
    (p q:Prob W) (ht:tv p q≤t) :
    chg G α p q≤gridConst α*(h G (t^α*xW α W)/h G (xW α W)):=by
  have hW0:0<W:=by omega
  have h0:0≤t:=(tv_nonneg p q).trans ht
  have hx:=xW_pos hW ha1
  have H:=low_power_diff hW0 ha0 ha1 p q
  have H':|(power α p-1)-(power α q-1)|≤uniformPower α W*t^α:=by
    rw [show (power α p-1)-(power α q-1)=power α p-power α q by ring]
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (tv_nonneg p q) ht ha0.le) (by unfold uniformPower; positivity))
  have A:=h_diff G (sub_nonneg.mpr (low_range hW0 ha0 ha1 p).1)
    (sub_nonneg.mpr (low_range hW0 ha0 ha1 q).1) (by unfold uniformPower;positivity) H'
  have B:uniformPower α W*t^α≤gridConst α*(t^α*xW α W):=by
    have E:=mul_le_mul_of_nonneg_right (grid_uniform_ratio ha1 hW) (Real.rpow_nonneg h0 α)
    rw [show 1+xW α W=uniformPower α W by unfold xW;ring] at E
    calc
      _≤(gridConst α*xW α W)*t^α:=E
      _=gridConst α*(t^α*xW α W):=by ring
  have C:1≤gridConst α:=by
    unfold gridConst
    have hh:=xW_pos (by omega : 2≤2) ha1
    linarith [div_pos (by norm_num : (0:ℝ)<1) hh]
  have D:0≤t^α*xW α W:=by positivity
  have Hfin:=A.trans ((h_mono G (by unfold uniformPower; positivity) B).trans (h_scale_upper G D C))
  rw [chg_low_eq G hW ha1]
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right Hfin (h_pos G hx).le

lemma spike_low_bound (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha1:α<1) (ht:0<t)
    (htδ:t≤smallT α) (n:ℕ) :
    ∃ p q:Prob (n+1+1), tv p q≤t ∧
      h G (t^α*xW α (n+1+1)/2)/h G (xW α (n+1+1))≤chg G α p q:=by
  have ht1:=htδ.trans (smallT_le_one ha1)
  let p:=spike n 1 zero_le_one le_rfl
  let q:=spike n (1-t) (by linarith) (by linarith)
  have hW:2≤n+1+1:=by omega
  have hW0:0<n+1+1:=by omega
  have hx:=xW_pos hW ha1
  refine ⟨p,q,?_ ,?_⟩
  · unfold p q
    rw [spike_tv]
    rw [show 1-(1-t)=t by ring,abs_of_pos ht]
  · have hp:power α p=1:=by
      unfold p
      rw [spike_power n zero_le_one le_rfl ha0,Real.one_rpow,sub_self,Real.zero_rpow ha0.ne',zero_mul,add_zero]
    have hq:power α q=(1-t)^α+t^α*((n+1:ℕ):ℝ)^(1-α):=by
      unfold q
      rw [spike_power n (by linarith) (by linarith) ha0,show 1-(1-t)=t by ring]
    let D:=((n+1:ℕ):ℝ)^(1-α)
    have D1:1≤D:=Real.one_le_rpow (by exact_mod_cast (show 1≤n+1 by omega)) (by linarith)
    have DX:xW α (n+1+1)≤D:=by
      unfold xW uniformPower D
      have H:=Real.rpow_add_le_add_rpow
        (by positivity : 0≤((n+1:ℕ):ℝ)) zero_le_one (by linarith : 0≤1-α) (by linarith : 1-α≤1)
      simp only [Real.one_rpow] at H
      push_cast at H ⊢
      linarith
    have H:=Real.self_le_rpow_of_le_one (by linarith : 0≤1-t) (by linarith : 1-t≤1) ha1.le
    have Ht:=smallT_bound ha0 ha1 ht.le htδ
    have Hq: t^α*xW α (n+1+1)/2≤power α q-1:=by
      rw [hq]
      have hD:=mul_le_mul_of_nonneg_left D1 (Real.rpow_nonneg ht.le α)
      have hd:=mul_le_mul_of_nonneg_left DX (Real.rpow_nonneg ht.le α)
      change t^α*xW α (n+1+1)/2≤(1-t)^α+t^α*D-1
      linarith
    rw [chg_low_eq G hW ha1,hp,sub_self,h_zero,zero_sub,abs_neg,
      abs_of_nonneg (h_nonneg G (sub_nonneg.mpr (low_range hW0 ha0 ha1 q).1))]
    exact div_le_div_of_nonneg_right (h_mono G (by positivity) Hq) (h_pos G hx).le
end ZE
