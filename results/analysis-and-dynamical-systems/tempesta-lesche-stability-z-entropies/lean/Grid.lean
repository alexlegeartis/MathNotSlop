import Power
namespace ZE
open Set Filter
open scoped BigOperators Topology

noncomputable def xW (α:ℝ) (W:ℕ) : ℝ:=uniformPower α W-1

lemma xW_pos {W:ℕ} (hW:2≤W) {α:ℝ} (ha1:α<1) : 0<xW α W:=sub_pos.mpr (uniformPower_low hW ha1)

lemma xW_mono {α:ℝ} (ha:α<1) {V W:ℕ} (h:V≤W) : xW α V≤xW α W:=by
  unfold xW uniformPower
  exact sub_le_sub_right (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by linarith)) _

noncomputable def gridConst (α:ℝ) : ℝ:=2+1/xW α 2

lemma gridConst_pos {α:ℝ} (ha1:α<1) : 0<gridConst α:=by
  have H:=xW_pos (by omega : 2≤2) ha1
  unfold gridConst
  positivity

lemma grid_uniform_ratio {α:ℝ} (ha1:α<1) {W:ℕ} (hW:2≤W) :
    1+xW α W≤gridConst α*xW α W:=by
  have h2:=xW_pos (by omega : 2≤2) ha1
  have h:=xW_mono ha1 hW
  have H:1≤xW α W/xW α 2:=(le_div_iff₀ h2).mpr (by simpa using h)
  have hp:=xW_pos hW ha1
  unfold gridConst
  rw [add_mul,one_div,mul_comm (xW α 2)⁻¹,←div_eq_mul_inv]
  linarith

/-- Bounded consecutive power grid gaps: choose the ceiling in the
    inverse power coordinate. -/
lemma grid_bracket {α x:ℝ} (ha0:0<α) (ha1:α<1) (hx:xW α 2≤x) :
    ∃ W:ℕ,2≤W ∧ x≤xW α W ∧ xW α W≤gridConst α*x:=by
  let β:=1-α
  have hb:0<β:=by unfold β;linarith
  have hb1:β≤1:=by unfold β;linarith
  have h2:=xW_pos (by omega : 2≤2) ha1
  have hx0:0<x:=h2.trans_le hx
  let y:ℝ:=(1+x)^(1/β)
  have hy:0<y:=Real.rpow_pos_of_pos (by linarith) _
  have E:y^β=1+x:=by
    unfold y
    rw [←Real.rpow_mul (by linarith : 0≤1+x),show 1/β*β=1 by field_simp,Real.rpow_one]
  have hy2:2≤y:=by
    unfold xW uniformPower at hx
    by_contra! h
    have H:=Real.rpow_lt_rpow hy.le h hb
    rw [E] at H
    change (2:ℝ)^β-1≤x at hx
    linarith
  let W:ℕ:=⌈y⌉₊
  have hyW:y≤(W:ℝ):=Nat.le_ceil y
  have hW:2≤W:=by exact_mod_cast hy2.trans hyW
  have hW2:(W:ℝ)≤2*y:=by
    have H:=Nat.ceil_lt_add_one hy.le
    change (W:ℝ)<y+1 at H
    linarith
  refine ⟨W,hW,?_ ,?_⟩
  · have H:=Real.rpow_le_rpow hy.le hyW hb.le
    rw [E] at H
    change x≤(W:ℝ)^β-1
    linarith
  · have H:=Real.rpow_le_rpow (by positivity : 0≤(W:ℝ)) hW2 hb.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hy.le,E] at H
    have H2:=Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤2) hb1
    have H3:=mul_le_mul_of_nonneg_right H2 (by linarith : 0≤1+x)
    have H4:1≤x/xW α 2:=(le_div_iff₀ h2).mpr (by simpa using hx)
    change (W:ℝ)^β-1≤gridConst α*x
    unfold gridConst
    rw [add_mul,one_div,mul_comm (xW α 2)⁻¹,←div_eq_mul_inv]
    linarith

noncomputable def smallT (α:ℝ) : ℝ:=(1/2:ℝ)^(1/(1-α))

lemma smallT_pos {α:ℝ} (ha1:α<1) : 0<smallT α:=by unfold smallT; positivity
lemma smallT_le_one {α:ℝ} (ha1:α<1) : smallT α≤1:=by
  unfold smallT
  exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
lemma smallT_bound {α t:ℝ} (ha0:0<α) (ha1:α<1) (ht:0≤t) (htδ:t≤smallT α) :
    t≤t^α/2:=by
  have H:=Real.rpow_le_rpow ht htδ (by linarith : 0≤1-α)
  unfold smallT at H
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),
      show 1/(1-α)*(1-α)=1 by field_simp [show 1-α≠0 by linarith],Real.rpow_one] at H
  have E:t^α*t^(1-α)=t:=by rw [←Real.rpow_add' ht (by linarith : α+(1-α)≠0),
      show α+(1-α)=1 by ring,Real.rpow_one]
  have I:=mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht α)
  rw [E] at I
  linarith
end ZE
