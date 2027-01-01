import HighStable
namespace ZE
open Set Filter
open scoped BigOperators Topology

lemma not_finite_unbounded (G:GroupLog) (B:¬FiniteEndpoint G) (r:ℝ) :
    ∃ x:ℝ,0<x ∧ G.L x<r:=by
  by_contra! h
  apply B
  exact ⟨r,by rintro _ ⟨x,hx,rfl⟩;exact h x hx⟩

lemma lower_tendsto_atBot (G:GroupLog) (B:¬FiniteEndpoint G) :
    Tendsto G.L (𝓝[>] (0:ℝ)) atBot:=by
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨x,hx,hL⟩:=not_finite_unbounded G B b
  have H:(Ioo (0:ℝ) x)∈𝓝[>] (0:ℝ):=Ioo_mem_nhdsGT hx
  filter_upwards [H] with y hy
  exact (G.strictMono_pos.monotoneOn hy.1 hx hy.2.le).trans hL.le

theorem high_failure_full (G:GroupLog) {α:ℝ} (ha:1<α) (B:¬FiniteEndpoint G) :
    FullRange G α:=by
  have ha0:0<α:=by linarith
  intro t ht ht1
  have hω:=omega_le_one G ha0 ha.ne' ht.le
  by_contra H
  have ho:omega G α t<1:=lt_of_le_of_ne hω H
  let c:ℝ:=1-omega G α t
  have hc:0<c:=by unfold c;linarith
  let b:ℝ:= -G.L (t^α)
  have hb:0≤b:=by unfold b; exact neg_nonneg.mpr (L_nonpos (Real.rpow_pos_of_pos ht _) (Real.rpow_le_one ht.le ht1 ha0.le))
  obtain ⟨x,hx,Hx⟩:=not_finite_unbounded G B (-(b+1)/c)
  have E:∀ᶠ n:ℕ in atTop, uniformPower α (n+1+1)<x :=
    (uniformPower_tendsto_zero ha).eventually_lt_const hx
  obtain ⟨N,hN⟩:=eventually_atTop.1 E
  obtain ⟨M,hM⟩:=exists_nat_ge (1/t)
  let n:=N+M
  let W:=n+1+1
  have hW:2≤W:=by unfold W;omega
  have hW0:0<W:=by omega
  have hWreal:0<(W:ℝ):=by positivity
  have hxW:uniformPower α W≤x:=(hN n (by unfold n;omega)).le
  have htW:1/(W:ℝ)≤t:=by
    have H:1/t≤(W:ℝ):=hM.trans (by exact_mod_cast (show M≤W by unfold W n;omega))
    have L:1≤(W:ℝ)*t:=(div_le_iff₀ ht).mp H
    exact (div_le_iff₀ hWreal).mpr (by simpa [mul_comm] using L)
  let p:=uniform W hW0
  let q:=spike n t ht.le ht1
  have huv:1/(W:ℝ)≤1:=(div_le_one hWreal).mpr (by exact_mod_cast (show 1≤W by omega))
  let p':=spike n (1/(W:ℝ)) (by positivity) huv
  have hpval:∀ i:Fin W,p i=p' i:=fun i=>(spike_uniform_coord n i).symm
  have htv: tv p q≤t:=by
    have E:tv p q=tv p' q:=by
      unfold tv
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hpval]
    rw [E]
    unfold p' q
    rw [spike_tv,abs_of_nonpos (sub_nonpos.mpr htW)]
    linarith [show 0≤1/(W:ℝ) by positivity]
  have hP:power α p=uniformPower α W:=uniform_power W hW0 α
  have hQ: t^α≤power α q:=by
    unfold q
    rw [spike_power n ht.le ht1 ha0]
    exact le_add_of_nonneg_right (by positivity)
  have Hq:=G.strictMono_pos.monotoneOn (Real.rpow_pos_of_pos ht _) (power_pos ha0 q) hQ
  have Hu:=uniformPower_high hW ha
  have hL:=G.strictMono_pos.monotoneOn Hu.1 hx hxW
  have Lq:=G.strictMono_pos.monotoneOn Hu.1 (power_pos ha0 q) (high_range hW0 ha q).1
  have hUneg:G.L (uniformPower α W)<0:=L_neg Hu.1 Hu.2
  have I:=chg_le_omega G ha0 ha.ne' hW p q htv
  unfold chg at I
  rw [hP,abs_of_nonpos (sub_nonpos.mpr Lq),abs_of_neg hUneg,neg_sub] at I
  have J: G.L (power α q)-G.L (uniformPower α W)≤omega G α t*(-G.L (uniformPower α W)):=
    (div_le_iff₀ (by linarith : 0< -G.L (uniformPower α W))).mp I
  have K:c*(-G.L (uniformPower α W))≤b:=by
    unfold c b
    nlinarith
  have Hbig: G.L (uniformPower α W)< -(b+1)/c:=hL.trans_lt Hx
  have Hcontr: G.L (uniformPower α W)*c< -(b+1):=(lt_div_iff₀ hc).mp Hbig
  nlinarith

theorem high_stability (G:GroupLog) {α:ℝ} (ha:1<α) :
    Stable G α ↔ FiniteEndpoint G:=by
  constructor
  · intro S
    by_contra B
    exact (full_not_stable G (high_failure_full G ha B)) S
  · intro B
    exact finite_endpoint_stable G B ha
end ZE
