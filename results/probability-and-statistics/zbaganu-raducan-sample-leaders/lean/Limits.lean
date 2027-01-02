import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
open Filter Topology
namespace LeadersScalar
lemma lower_limit {a b c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, c n ≤ 1) (ua : ∀ n, a n ≤ 1) (ub : ∀ n, b n ≤ 1)
    (h : ∀ j : ℕ, (1-1/(j+3:ℝ))*a (j+3)*b (j+3) -
      16*(j+3:ℝ)*(j+2)/(j+1:ℝ)^3 ≤ c (j+3)) :
    liminf a atTop * liminf b atTop ≤ liminf c atTop := by
  let A := liminf a atTop
  let B := liminf b atTop
  have cb : IsCoboundedUnder (· ≥ ·) atTop c :=
    (show IsBoundedUnder (· ≤ ·) atTop c from (isBoundedUnder_of ⟨1,hc⟩)).isCoboundedUnder_flip
  have hA : 0 ≤ A := le_liminf_of_le
    (show IsBoundedUnder (· ≤ ·) atTop a from (isBoundedUnder_of ⟨1,ua⟩)).isCoboundedUnder_flip
    (Eventually.of_forall ha)
  have hB : 0 ≤ B := le_liminf_of_le
    (show IsBoundedUnder (· ≤ ·) atTop b from (isBoundedUnder_of ⟨1,ub⟩)).isCoboundedUnder_flip
    (Eventually.of_forall hb)
  let F := fun x : ℝ => max 0 (A-x) * max 0 (B-x)
  have cf' : ContinuousAt F 0 := by unfold F; fun_prop
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), F x ≤ liminf c atTop := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    have la := eventually_lt_of_lt_liminf (u:=a) (f:=atTop) (sub_lt_self A hx)
      (isBoundedUnder_of ⟨0,ha⟩)
    have lb := eventually_lt_of_lt_liminf (u:=b) (f:=atTop) (sub_lt_self B hx)
      (isBoundedUnder_of ⟨0,hb⟩)
    let G := fun y : ℝ => (1-y/(1+2*y))*F x-16*(1+2*y)*(1+y)*y
    have cg : ContinuousAt G 0 := by unfold G; fun_prop (disch:=norm_num)
    have tg : Tendsto (fun j : ℕ => G (1/((j:ℝ)+1))) atTop (𝓝 (F x)) := by
      have he : G 0 = F x := by simp [G]
      rw [← he]
      exact cg.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    by_contra! he
    obtain ⟨d,hd,hd'⟩ := exists_between he
    apply (not_le_of_gt hd)
    apply le_liminf_of_le cb
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tg.eventually (lt_mem_nhds hd'))
    filter_upwards [la,lb,eventually_ge_atTop (N+3)] with n an bn hn
    obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
    have hf : F x ≤ a (j+3)*b (j+3) := mul_le_mul (max_le (ha _) an.le)
      (max_le (hb _) bn.le) (le_max_left _ _) (ha _)
    have hp : 0 ≤ 1-1/((j:ℝ)+3) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
    refine (show d < G (1/((j:ℝ)+1)) from hN j (by omega)).le.trans (le_trans ?_ (h j))
    rw [mul_assoc (1-_) (a _)]
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hf hp) le_rfl)
    apply le_of_eq; unfold G; field_simp; ring
  simpa [F,max_eq_right hA,max_eq_right hB] using
    (le_of_tendsto (cf'.tendsto.mono_left nhdsWithin_le_nhds) hh)
end LeadersScalar
