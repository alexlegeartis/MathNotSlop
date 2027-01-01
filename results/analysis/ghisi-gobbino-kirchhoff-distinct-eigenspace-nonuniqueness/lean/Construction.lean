import Energy
import Reconstruct
import Strict
import Modulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Set Filter Topology
namespace Kirchhoff
noncomputable section

def Holder (m:ℝ→ℝ) (C beta:ℝ) : Prop :=
  ∀ s t, |m s-m t|≤C*|s-t|^beta

lemma holder_cont {m:ℝ→ℝ} {C beta:ℝ} (hb:0<beta) (h:Holder m C beta) :
    Continuous m := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Continuous (fun t:ℝ=>C*|t-s|^beta) :=
    continuous_const.mul ((Real.continuous_rpow_const hb.le).comp ((continuous_id.sub continuous_const).abs))
  have L := H.tendsto s
  simp only [sub_self,abs_zero,Real.zero_rpow hb.ne',mul_zero] at L
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [] with t
  rw [Real.norm_eq_abs]
  exact h t s

structure Branch {n:ℕ} (lam:Vec n) (m:ℝ→ℝ) (T:ℝ) (a b:Vec n) where
  f : Curve n
  g : Curve n
  f0 : f 0=a
  g0 : g 0=b
  analytic : ∀ t∈Icc 0 T,∀ i,AnalyticAt ℝ (fun s=>f s i) t
  diff : ∀ t∈Icc 0 T,∀ i,HasDerivAt (fun s=>f s i) (g t i) t
  accel : ∀ t∈Icc 0 T,∀ i,
    HasDerivAt (fun s=>g s i) (-lam i*m (energy lam (f t))*f t i) t

structure Nonunique {n:ℕ} (lam a b:Vec n) where
  T : ℝ
  Tpos : 0<T
  M : ℝ
  m : ℝ→ℝ
  bounds : ∀ s,m s∈Icc 1 (1+M)
  cont : Continuous m
  m0 : m (energy lam a)=1
  u : Branch lam m T a b
  v : Branch lam m T a b
  distinct : ∀ t∈Ioc 0 T,u.f t≠v.f t

def branch {n:ℕ} {lam a b:Vec n} {c m:ℝ→ℝ} {R T:ℝ}
    (U:LinearPath lam c R a b) (hR:0<R) (hT:T<R)
    (hc:∀ t∈Icc 0 T,m (energy lam (U.f t))=c t) : Branch lam m T a b where
  f:=U.f
  g:=U.g
  f0:=U.f0
  g0:=U.g0
  analytic:=fun t ht i=>U.analytic t ⟨by linarith [ht.1],ht.2.trans_lt hT⟩ i
  diff:=fun t ht i=>U.diff t ⟨by linarith [ht.1],ht.2.trans_lt hT⟩ i
  accel:=fun t ht i=>by rw [hc t ht]; exact U.accel t ⟨by linarith [ht.1],ht.2.trans_lt hT⟩ i

/-- Turn the two linear equations into actual solutions of the same autonomous
Kirchhoff equation, with a globally positive bounded Hölder coefficient. -/
theorem construct {n:ℕ} {lam a b:Vec n} {k:ℕ} (hk:0<k)
    (hn:0<normA2 lam a)
    (U:LinearPath lam (fun t=>1+t^k) 1 a b)
    (V:LinearPath lam (fun _=>1) 1 a b)
    (hbase:∀ t∈Icc 0 1,energy lam a≤energy lam (V.f t))
    (hV:Tendsto (fun t=>deriv (fun s=>energy lam (V.f s)) t/t^(k+1)) rightZero (𝓝 0)) :
    ∃ (W:Nonunique lam a b) (C:ℝ),0<C ∧ Holder W.m C ((k:ℝ)/(k+2)) := by
  let S (t:ℝ):=energy lam (U.f t)
  have S0 : S 0=energy lam a := by unfold S; rw [U.f0]
  have L0 := (energy_depart U V).add hV
  simp only [add_zero] at L0
  have L : Tendsto (fun t=>deriv S t/t^(k+1)) rightZero
      (𝓝 (-2*normA2 lam a/((k:ℝ)+1))) := by
    apply L0.congr'
    exact Eventually.of_forall fun t=>by dsimp [S]; ring
  have hL : -2*normA2 lam a/((k:ℝ)+1)<0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨c,hc,H⟩:=Departure.eventual_decay hL L
  change {t:ℝ|deriv S t≤-c*t^(k+1)}∈𝓝[>] (0:ℝ) at H
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at H
  obtain ⟨d,hd,hd'⟩:=H
  have hd0 : 0<d:=hd
  have hmin : 0<min d (1:ℝ) := lt_min hd0 zero_lt_one
  let T:=min d 1/2
  have hT:0<T:=div_pos hmin (by norm_num)
  have hTd:T<d:=by unfold T; have E:=min_le_left d (1:ℝ); linarith
  have hT1:T<1:=by unfold T; have E:=min_le_right d (1:ℝ); linarith
  have hder (t:ℝ) (ht:t∈Ioo 0 T) : deriv S t≤-c*t^(k+1) :=
    hd' ⟨ht.1,ht.2.trans hTd⟩
  have Scont : ContinuousOn S (Icc 0 T) := energy_cont U zero_lt_one hT1
  have Santi := Departure.strict_of_decay hc Scont hder
  obtain ⟨m,hm,hu,hv,hh⟩:=Departure.reconstruct hk hT.le hc Scont Santi hder
  let C:=(((k:ℝ)+2)/c)^((k:ℝ)/(k+2))
  have hC:0<C := Real.rpow_pos_of_pos (by positivity) _
  have hb:0<(k:ℝ)/(k+2) := div_pos (by exact_mod_cast hk) (by positivity)
  have m0 : m (energy lam a)=1 := by rw [←S0]; exact hv _ le_rfl
  have hv' (t:ℝ) (ht:t∈Icc 0 T) : m (energy lam (V.f t))=1 := by
    apply hv
    rw [S0]
    exact hbase t ⟨ht.1,ht.2.trans hT1.le⟩
  refine ⟨{
    T:=T
    Tpos:=hT
    M:=T^k
    m:=m
    bounds:=hm
    cont:=holder_cont hb hh
    m0:=m0
    u:=branch U zero_lt_one hT1 hu
    v:=branch V zero_lt_one hT1 hv'
    distinct:=?_
  },C,hC,hh⟩
  intro t ht E
  have F : S t<S 0:=Santi ⟨le_rfl,hT.le⟩ ⟨ht.1.le,ht.2⟩ ht.1
  rw [S0] at F
  have G:=hbase t ⟨ht.1.le,ht.2.trans hT1.le⟩
  change U.f t=V.f t at E
  unfold S at F
  rw [E] at F
  exact (not_lt_of_ge G) F
end
end Kirchhoff
