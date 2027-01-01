import Gap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Topology BigOperators
namespace BG
noncomputable section

def slope (f : ℝ → ℝ) (a b : ℝ) := (f b - f a)/(b-a)
def Gaps.leftSlope {p : ℝ} (g : Gaps p) (f : ℝ → ℝ) (n : ℕ) :=
  slope f (g.t (n+1)) (g.mid n)
def Gaps.rightSlope {p : ℝ} (g : Gaps p) (f : ℝ → ℝ) (n : ℕ) :=
  slope f (g.mid n) (g.t n)
def LocalConvexDifference (F : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∃ f h : ℝ → ℝ,
      ConvexOn ℝ (Ioo (-r) r) f ∧ ConvexOn ℝ (Ioo (-r) r) h ∧
      ∀ t∈Ioo (-r) r, F t=f t-h t

lemma pow_linear_lower {a : ℝ} (ha : 0<a) :
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0≤x → x≤1 → 1+c*x ≤ (1+x)^a := by
  let c := a * min 1 ((2:ℝ)^(a-1))
  have hc : 0<c := by
    unfold c
    exact mul_pos ha (lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨c,hc,?_⟩
  intro x hx hx1
  rcases hx.eq_or_lt with rfl|hx
  · simp
  have hd : ∀ y∈Ioo (1:ℝ) (1+x), HasDerivAt (fun z : ℝ => z^a) (a*y^(a-1)) y := by
    intro y hy
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1]))
  have hcont : ContinuousOn (fun z : ℝ => z^a) (Icc 1 (1+x)) := by
    intro y hy
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1] : y≠0))).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ=>z^a) (fun y=>a*y^(a-1))
    (show 1<1+x by linarith) hcont hd
  have hy2 : 1≤y ∧ y≤2 := ⟨hy.1.le,by linarith [hy.2]⟩
  have hbound : min 1 ((2:ℝ)^(a-1)) ≤ y^(a-1) := by
    by_cases h : 0≤a-1
    · have h' := Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hy2.1 h
      rw [Real.one_rpow] at h'
      exact (min_le_left _ _).trans h'
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [hy2.1]) hy2.2 (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hbound ha.le
  change c≤a*y^(a-1) at hmul
  rw [hy',Real.one_rpow,show 1+x-1=x by ring] at hmul
  exact by linarith [(le_div_iff₀ hx).1 hmul]

lemma left_right_distance {p : ℝ} (g : Gaps p) (n : ℕ) :
    g.mid n-g.t (n+1)=g.ell n/2 ∧ g.t n-g.mid n=g.ell n/2 := by
  rw [g.mid_eq n]; constructor <;> linarith [g.step n]

theorem gap_obstruction {p : ℝ} (g : Gaps p) (F : ℝ → ℝ)
    (hval : ∀ n, F (g.t n)=1)
    {c : ℝ} (hc : 0<c)
    (hmid : ∀ n, 1+c*(g.ell n)^p ≤ F (g.mid n)) :
    ¬LocalConvexDifference F := by
  rintro ⟨r,hr,f,h,hf,hh,heq⟩
  have ht := g.lim.eventually (gt_mem_nhds hr)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  have htm (n : ℕ) (hn : N≤n) : g.t n ∈ Ioo (-r) r :=
    ⟨by linarith [g.t_pos n],hN n hn⟩
  have hmm (n : ℕ) (hn : N≤n) : g.mid n∈Ioo (-r) r := by
    refine ⟨by linarith [g.mid_pos n],?_⟩
    unfold Gaps.mid
    linarith [hN n hn,hN (n+1) (by omega)]
  have split (n : ℕ) : g.t (n+1)<g.mid n ∧ g.mid n<g.t n := by
    rw [g.mid_eq n]; constructor <;> linarith [g.ell_pos n,g.step n]
  let L := g.leftSlope h
  let R := g.rightSlope h
  have hRL (n : ℕ) (hn : N≤n) : 4*c*(g.ell n)^(p-1) ≤ R n-L n := by
    have hconv := hf.slope_mono_adjacent (htm (n+1) (by omega)) (htm n hn)
      (split n).1 (split n).2
    have h1 := heq (g.t n) (htm n hn)
    have h2 := heq (g.t (n+1)) (htm (n+1) (by omega))
    have hm := heq (g.mid n) (hmm n hn)
    have hp := g.ell_pos n
    have hv := hmid n
    rw [hval] at h1 h2
    simp only [R,L,Gaps.rightSlope,Gaps.leftSlope,slope,(left_right_distance g n).1,(left_right_distance g n).2]
    rw [(left_right_distance g n).1,(left_right_distance g n).2] at hconv
    have hpow : (g.ell n) ^ p = (g.ell n) ^ (p-1) * g.ell n := by
      calc
        (g.ell n)^p = (g.ell n)^((p-1)+1) := by congr 1; ring
        _ = (g.ell n)^(p-1) * g.ell n := by rw [Real.rpow_add hp,Real.rpow_one]
    rw [hpow,hm] at hv
    have hcv := (div_le_div_iff_of_pos_right (show 0<g.ell n/2 by positivity)).1 hconv
    rw [←sub_div]
    apply (le_div_iff₀ (show 0<g.ell n/2 by positivity)).2
    nlinarith
  have hbetween (n : ℕ) (hn : N≤n) : R (n+1)≤ L n := by
    exact hh.slope_mono_adjacent (hmm (n+1) (by omega)) (hmm n hn)
      (split (n+1)).2 (split n).1
  let low := slope h (-r/2) 0
  have hlowL (n : ℕ) (hn : N≤n) : low≤ L n := by
    have hm0 : (-r/2:ℝ)∈Ioo (-r) r := ⟨by linarith,by linarith⟩
    have h0 : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
    have ha := hh.slope_mono_adjacent hm0 (htm (n+1) (by omega)) (by linarith : -r/2<0) (g.t_pos _)
    have hb := hh.slope_mono_adjacent h0 (hmm n hn) (g.t_pos _) (split n).1
    exact ha.trans hb
  have hlowR (n : ℕ) (hn : N≤n) : low≤ R n := by
    exact (hlowL n hn).trans (hh.slope_mono_adjacent (htm (n+1) (by omega)) (htm n hn)
      (split n).1 (split n).2)
  have htel (m : ℕ) :
      ∑ i ∈ Finset.range m, 4*c*(g.ell (N+i))^(p-1) ≤ R N-R (N+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h := hRL (N+m) (by omega)
      have hb := hbetween (N+m) (by omega)
      have he : N+(m+1)=N+m+1 := by omega
      rw [he]
      linarith
  have hs : Summable (fun n : ℕ => 4*c*(g.ell (N+n))^(p-1)) := by
    apply summable_of_sum_range_le (c:=R N-low)
    · intro n; positivity [g.ell_pos (N+n)]
    · intro m; linarith [htel m,hlowR (N+m) (by omega)]
  have hdiv := hs.mul_left ((4*c)⁻¹)
  have hs' : Summable (fun n : ℕ => (g.ell (n+N))^(p-1)) := by
    refine hdiv.congr fun n => ?_
    rw [←mul_assoc,inv_mul_cancel₀ (by positivity : 4*c≠0),one_mul,Nat.add_comm]
  exact g.nonsum ((summable_nat_add_iff N).1 hs')

end
end BG
