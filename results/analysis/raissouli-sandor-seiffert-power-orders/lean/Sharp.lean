import TConvex
import Endpoints
import PowerCalc
import Order
import NSSuff
import LocalLimit
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

theorem T_strict {t:ℝ} (ht:0<t) (hu:t<1) : T t<(1+M rT t)/2 := by
  have hr:=rT_bounds
  let y:=t^2
  have hy : 0<y := sq_pos_of_pos ht
  have hy' : y<1 := by dsimp [y]; nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  have hf := (F_strictConcave hr.1 hr.2).2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num : (0:ℝ)≠1)
    (sub_pos.mpr hy') hy (by ring : 1-y+y=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at hf
  have hg := g_chord hy hy' hr.1
  have he0 : F rT 0=(g 0)^rT := by simp [F,B_zero,g_at_zero]
  have he1 : F rT 1=(g 1)^rT := by
    rw [←T_endpoint_eq, B_powerM (by linarith [hr.1] : rT≠0)]
    · simp [F]
    · rw [B_at_one (by linarith [hr.1])]; positivity
  rw [he0,he1] at hf
  have hlt : (g y)^rT<F rT y := hg.trans hf
  have hB : 0≤B rT t := (B_pos rT (by linarith) hu).le
  have hM : 0≤M rT t := (M_pos rT ht.le hu).le
  have he : F rT y=(M rT t)^rT := by rw [show y=t^2 by rfl,F_at_sq rT ht.le,B_powerM (by linarith [hr.1] : rT≠0) hB]
  rw [he] at hlt
  have hgt : g y<M rT t := by
    by_contra! hle
    exact (not_le_of_gt hlt) (Real.rpow_le_rpow hM hle (by linarith [hr.1]))
  change g (t^2)< _ at hgt
  rw [g_at_sq ht] at hgt
  linarith

theorem M_endpoint_mono {r s:ℝ} (hr:0<r) (hrs:r<s) : M r 1<M s 1 := by
  have hs:=lt_trans hr hrs
  rw [M_at_one hr,M_at_one hs]
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)).2
  have h := one_div_lt_one_div_of_lt hr hrs
  linarith

theorem T_necessary {r:ℝ} (hr:1<r) (H:∀ t∈Ioo (0:ℝ) 1, T t<(1+M r t)/2) : rT≤r := by
  have hT := T_cont_one.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have hm : Tendsto (fun t => (1+M r t)/2) (𝓝[<] (1:ℝ)) (𝓝 ((1+M r 1)/2)) := (((continuous_const.add (M_cont_pos (by linarith : 0<r))).div_const 2).continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have Hle : ∀ᶠ t in 𝓝[<] (1:ℝ), T t≤(1+M r t)/2 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht0
    exact (H t ⟨ht0,ht⟩).le
  have hlim := le_of_tendsto_of_tendsto hT hm Hle
  change T 1≤(1+M r 1)/2 at hlim
  by_contra! hlt
  have HH := M_endpoint_mono (by linarith : 0<r) hlt
  have he : M rT 1=2*T 1-1 := by rw [T_endpoint_eq,g,h_at_one,T_one]; field_simp [Real.pi_ne_zero]
  rw [he] at HH
  linarith

theorem T_iff {r:ℝ} (hr:1<r) : (∀ t∈Ioo (0:ℝ) 1,T t<(1+M r t)/2) ↔ rT≤r := by
  refine ⟨T_necessary hr,?_⟩
  intro h t ht
  exact (T_strict ht.1 ht.2).trans_le (by
    have H := (M_order_strict ht.1 ht.2).monotone h; linarith)

theorem NS_iff {r:ℝ} (hr:1<r) : (∀ t∈Ioo (0:ℝ) 1,NS t<(1+M r t)/2) ↔ 5/3≤r := by
  refine ⟨NS_necessary hr,?_⟩
  intro h t ht
  exact (NS_strict ht.1 ht.2).trans_le (by
    have H := (M_order_strict ht.1 ht.2).monotone h; linarith)

end
end Seiffert
