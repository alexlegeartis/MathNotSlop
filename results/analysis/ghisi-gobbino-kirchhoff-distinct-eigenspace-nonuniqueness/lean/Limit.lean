import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Topology
namespace Kirchhoff
abbrev rightZero : Filter ℝ := 𝓝[>] (0:ℝ)
lemma right_pos : ∀ᶠ t:ℝ in rightZero, 0<t := self_mem_nhdsWithin
lemma right_id : Tendsto (fun t:ℝ=>t) rightZero (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

/-- A localized power limit for a primitive, directly by Cauchy's mean value theorem. -/
theorem primitive_limit {f g:ℝ→ℝ} {r L:ℝ} (hr:0<r) (h0:f 0=0)
    (hd:∀ x ∈ Ioo (-r) r, HasDerivAt f (g x) x) (n:ℕ)
    (hlim:Tendsto (fun t=>g t/t^n) rightZero (𝓝 L)) :
    Tendsto (fun t=>f t/t^(n+1)) rightZero (𝓝 (L/((n:ℝ)+1))) := by
  have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε he
  have H := hlim (ε*((n:ℝ)+1)) (mul_pos he hn)
  change {t:ℝ|dist (g t/t^n) L<ε*((n:ℝ)+1)}∈𝓝[>] (0:ℝ) at H
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at H
  obtain ⟨d,hdpos,Hd⟩:=H
  change {t:ℝ|dist (f t/t^(n+1)) (L/((n:ℝ)+1))<ε}∈𝓝[>] (0:ℝ)
  rw [mem_nhdsGT_iff_exists_Ioo_subset]
  refine ⟨min d r,lt_min hdpos hr,?_⟩
  intro t ht
  have ht' : 0<t:=ht.1
  have htd:t<d := ht.2.trans_le (min_le_left _ _)
  have htr:t<r := ht.2.trans_le (min_le_right _ _)
  have hc : ContinuousOn f (Icc 0 t) := fun x hx=>
    (hd x ⟨by linarith [hx.1],hx.2.trans_lt htr⟩).continuousAt.continuousWithinAt
  have hg (x:ℝ) : HasDerivAt (fun y:ℝ=>y^(n+1)) (((n:ℝ)+1)*x^n) x := by
    simpa [Nat.cast_add] using hasDerivAt_pow (n+1) x
  obtain ⟨z,hz,hE⟩:=exists_ratio_hasDerivAt_eq_ratio_slope f g ht' hc
    (fun x hx=>hd x ⟨by linarith [hx.1],hx.2.trans htr⟩)
    (fun y:ℝ=>y^(n+1)) (fun x=>((n:ℝ)+1)*x^n)
    (by fun_prop) (fun x _=>hg x)
  rw [h0,zero_pow (by omega : n+1≠0),sub_zero,sub_zero] at hE
  have hz' : 0<z:=hz.1
  have hpz : z^n≠0 := pow_ne_zero _ hz'.ne'
  have hpt : t^(n+1)≠0 := pow_ne_zero _ ht'.ne'
  have hE' : f t/t^(n+1)=(g z/z^n)/((n:ℝ)+1) := by
    field_simp [hpz,hpt,hn.ne']
    linarith
  have hB := Hd (show z∈Ioo 0 d from ⟨hz.1,hz.2.trans htd⟩)
  change dist (g z/z^n) L < ε*((n:ℝ)+1) at hB
  change dist (f t/t^(n+1)) (L/((n:ℝ)+1))<ε
  rw [hE',Real.dist_eq,←sub_div,abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  exact hB
end Kirchhoff
