import Base
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

namespace HardyDev
noncomputable section
open Set
open scoped BigOperators

/-- Literal uniform comparison for all finite lengths, positive r and
other exponents alike. Positivity of any possible C follows from the
positivity of the means. -/
def Domination (g:Generator)(r:ℝ):Prop:=
  ∃C:ℝ,0<C ∧ ∀n (x:Fin (n+1)→ℝ),Positive x→mean g n x≤C*powerMean r x

def PowerGrowth (g:Generator)(r:ℝ):Prop:=
  ∃K T:ℝ,0≤K ∧ 1≤T ∧ ∀t:ℝ,T≤t→g.f t≤K*t^r

/-- The upper growth condition gives one global affine-in-power bound. -/
theorem affine_power_bound (g:Generator){r:ℝ}(hr:0<r)(H:PowerGrowth g r):
    ∃K b:ℝ,0<K ∧ 0<b ∧ ∀t:ℝ,0<t→g.f t≤K*t^r-b:=by
  obtain ⟨K0,T,hK0,hT,h⟩:=H
  let δ:ℝ:=1/2
  have δ0:0<δ:=by norm_num [δ]
  have δ1:δ<1:=by norm_num [δ]
  let b:ℝ:=-g.f δ/2
  have bp:0<b:=by dsimp [b];linarith [f_neg g δ0 δ1]
  let L:ℝ:=(max (g.f T) 0+b)/δ^r
  have Lp:0<L:=div_pos (by linarith [le_max_right (g.f T) 0]) (Real.rpow_pos_of_pos δ0 _)
  let K:=K0+L
  have Kp:0<K:=add_pos_of_nonneg_of_pos hK0 Lp
  refine ⟨K,b,Kp,bp,?_⟩
  intro t ht
  by_cases D:t≤δ
  · have F:=g.inc.monotoneOn ht δ0 D
    have N:0≤K*t^r:=mul_nonneg Kp.le (Real.rpow_nonneg ht.le _)
    dsimp [b] at *
    linarith
  have power:δ^r≤t^r:=Real.rpow_le_rpow δ0.le (le_of_not_ge D) hr.le
  have big:(max (g.f T) 0+b)≤L*t^r:=by
    calc
      _=L*δ^r:=by dsimp [L];field_simp [(Real.rpow_pos_of_pos δ0 r).ne']
      _≤_:=mul_le_mul_of_nonneg_left power Lp.le
  by_cases TT:T≤t
  · have E:=h t TT
    dsimp [K]
    rw [add_mul]
    linarith [le_max_right (g.f T) 0]
  · have E:=g.inc.monotoneOn ht (lt_of_lt_of_le zero_lt_one hT) (le_of_not_ge TT)
    have N:0≤K0*t^r:=mul_nonneg hK0 (Real.rpow_nonneg ht.le _)
    dsimp [K]
    rw [add_mul]
    linarith [le_max_left (g.f T) 0]

theorem growth_implies_domination (g:Generator){r:ℝ}(hr:0<r)(H:PowerGrowth g r):
    Domination g r:=by
  obtain ⟨K,b,hK,hb,h⟩:=affine_power_bound g hr H
  let C:ℝ:=(K/b)^(1/r)
  have Cp:0<C:=Real.rpow_pos_of_pos (div_pos hK hb) _
  refine ⟨C,Cp,?_⟩
  intro n x hx
  let y:=mean g n x
  have Q:=mean_spec g x hx
  have ypos:0<y:=Q.1
  have ypow:0<y^r:=Real.rpow_pos_of_pos ypos _
  have B:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>h (x i/y) (div_pos (hx i) ypos))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at B
  change F g x y≤K*(∑i,(x i/y)^r)-∑i∈Finset.univ,b at B
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at B
  have yz:F g x y=0:=Q.2
  rw [yz] at B
  have E:∀i:Fin (n+1),(x i/y)^r=(x i)^r/y^r:=fun i=>Real.div_rpow (hx i).le ypos.le _
  simp_rw [E,div_eq_mul_inv,←Finset.sum_mul] at B
  rw [←div_eq_mul_inv] at B
  have hN:0<(n:ℝ)+1:=by positivity
  have K1:((n:ℝ)+1)*b≤K*((∑i,(x i)^r)/y^r):=by linarith
  have K2:((n:ℝ)+1)*b*y^r≤K*(∑i,(x i)^r):=by
    have T:=mul_le_mul_of_nonneg_right K1 ypow.le
    rw [mul_assoc K,div_mul_cancel₀ _ ypow.ne'] at T
    exact T
  have K3:y^r≤K/b*((∑i,(x i)^r)/((n:ℝ)+1)):=by
    have H:=K2
    have E:K/b*((∑i,(x i)^r)/((n:ℝ)+1))=K*(∑i,(x i)^r)/(b*((n:ℝ)+1)):=by
      field_simp [hb.ne',hN.ne']
    rw [E]
    apply (le_div_iff₀ (mul_pos hb hN)).mpr
    calc
      _=((n:ℝ)+1)*b*y^r:=by ring
      _≤_:=K2
  apply (Real.rpow_le_rpow_iff ypos.le (mul_nonneg Cp.le (powerMean_pos x hx).le) hr).mp
  rw [Real.mul_rpow Cp.le (powerMean_pos x hx).le,powerMean_rpow hr.ne' x hx]
  have CpEq:C^r=K/b:=by
    dsimp [C]
    rw [←Real.rpow_mul (div_nonneg hK.le hb.le),one_div_mul_cancel hr.ne',Real.rpow_one]
  rw [CpEq]
  exact K3

def spike (m:ℕ)(t δ:ℝ):Fin (m+1)→ℝ:=fun i=>if i=0 then t else δ

lemma spike_pos {m:ℕ}{t δ:ℝ}(ht:0<t)(hδ:0<δ):Positive (spike m t δ):=by
  intro i
  unfold spike
  split_ifs <;> assumption

lemma spike_sum (m:ℕ)(t δ:ℝ)(f:ℝ→ℝ):
    (∑i:Fin (m+1),f (spike m t δ i))=f t+(m:ℝ)*f δ:=by
  rw [Fin.sum_univ_succ]
  simp [spike,nsmul_eq_mul]

/-- Necessity, by evaluating the deviation sum at 1 on a long vector
with one coordinate t and all remaining coordinates δ. -/
theorem domination_implies_growth (g:Generator){r:ℝ}(hr:0<r)(H:Domination g r):
    PowerGrowth g r:=by
  obtain ⟨C,hC,h⟩:=H
  let δ:ℝ:=min (1/2) (1/(2*C))
  have δp:0<δ:=lt_min (by norm_num) (by positivity)
  have δ1:δ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have δC:δ<1/C:=by
    refine (min_le_right _ _).trans_lt ?_
    apply (div_lt_div_iff_of_pos_left zero_lt_one (by positivity) hC).mpr
    linarith
  let q:ℝ:=-g.f δ
  have qp:0<q:=neg_pos.mpr (f_neg g δp δ1)
  let D:ℝ:=(1/C)^r-δ^r
  have Dp:0<D:=sub_pos.mpr (Real.rpow_lt_rpow δp.le δC hr)
  refine ⟨q/D,1,(div_nonneg qp.le Dp.le),le_rfl,?_⟩
  intro t ht
  have tp:0<t:=zero_lt_one.trans_le ht
  have ft:0≤g.f t:=f_nonneg g ht
  let m:ℕ:=⌊g.f t/q⌋₊
  let x:=spike m t δ
  have hx:Positive x:=spike_pos tp δp
  have lo:(m:ℝ)≤g.f t/q:=Nat.floor_le (div_nonneg ft qp.le)
  have hi:g.f t/q<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have F0:0≤F g x 1:=by
    unfold F
    simp only [div_one]
    rw [spike_sum]
    have L:((m:ℝ)*q)≤g.f t:=(le_div_iff₀ qp).mp lo
    dsimp [q] at L
    linarith
  have M1:1≤mean g m x:=le_mean_of_nonneg g x hx zero_lt_one F0
  have M2:=h m x hx
  have PM:1/C≤powerMean r x:=by
    apply (div_le_iff₀ hC).mpr
    exact M1.trans (by simpa [mul_comm] using M2)
  have PMr:=Real.rpow_le_rpow (by positivity) PM hr.le
  rw [powerMean_rpow hr.ne' x hx] at PMr
  change (1/C)^r≤(∑i:Fin (m+1),(spike m t δ i)^r)/((m:ℝ)+1) at PMr
  rw [spike_sum m t δ (fun z=>z^r)] at PMr
  have L:= (le_div_iff₀ (show 0<(m:ℝ)+1 by positivity)).mp PMr
  have Dbound:((m:ℝ)+1)*D≤t^r:=by
    dsimp [D]
    nlinarith [Real.rpow_nonneg δp.le r]
  have Fbound:g.f t/q*D≤t^r:=(mul_le_mul_of_nonneg_right hi.le Dp.le).trans Dbound
  have E:=mul_le_mul_of_nonneg_right Fbound qp.le
  have X:g.f t/q*D*q=g.f t*D:=by field_simp [qp.ne']
  rw [X] at E
  calc
    _≤t^r*q/D:=(le_div_iff₀ Dp).mpr E
    _=_:=by ring

theorem power_growth_iff (g:Generator){r:ℝ}(hr:0<r)(hr1:r<1):
    Domination g r ↔ PowerGrowth g r:=
  ⟨domination_implies_growth g hr,growth_implies_domination g hr⟩

end
end HardyDev
