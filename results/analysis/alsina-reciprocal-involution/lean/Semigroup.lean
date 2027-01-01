import Smooth
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
abbrev R0 : Filter ℝ := 𝓝[>] (0:ℝ)
lemma ev_small {δ : ℝ} (hd : 0<δ) : ∀ᶠ y in R0, 0<y ∧ y<δ := by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with y hy hδ
  exact ⟨hy,hδ⟩
lemma r0_id : Tendsto (fun y : ℝ => y) R0 (𝓝 0) := nhdsWithin_le_nhds
lemma bound_zero {F : ℝ→ℝ} {C δ : ℝ} (hC : 0≤C) (hδ : 0<δ)
    (H : ∀ y,0<y→y<δ→|F y|≤C*y) : Tendsto F R0 (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ev_small (lt_min hδ (div_pos he (by positivity : 0<C+1)))] with y hy
  rw [Real.dist_eq,sub_zero]
  have HE := (lt_div_iff₀ (by positivity : 0<C+1)).mp (hy.2.trans_le (min_le_right ..))
  nlinarith only [HE,H y hy.1 (hy.2.trans_le (min_le_left ..)),hy.1]

def T (f : ℝ→ℝ) (y c : ℝ) : ℝ := d f y c/y^2
def N (f : ℝ→ℝ) (y : ℝ) : ℝ := f (1+y)-1+y
lemma Sol.d0 {f} (S : Sol f) {y : ℝ} (hy : 0<y) : d f y 0=0 := by simp [d,S.inv y hy]
lemma Sol.T0 {f} (S : Sol f) {y : ℝ} (hy : 0<y) : T f y 0=0 := by simp [T,S.d0 hy]
lemma Sol.dsemigroup {f} (S : Sol f) {y c e : ℝ} (hy : 0<y) (hc : 0<c) :
    d f y (c+e)=d f y c+d f (f (f y+c)) e := by
  unfold d
  rw [S.inv _ (add_pos (S.pos y hy) hc),show f y+(c+e)=f y+c+e by ring]
  ring
lemma Sol.d_one {f} (S : Sol f) (hn : f 1=1) {y : ℝ} (hy : 0<y) : d f y 1=N f y := by
  unfold d N
  rw [add_comm (f y) 1]
  linarith [S.one_step hn hy]

lemma N_mvt_bound {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) :
    ∃ C : ℝ, 0≤C ∧ ∀ a b, 0<a → a≤b → b≤1 → |N f b-N f a|≤C*b*(b-a) := by
  obtain ⟨C,hC,HC⟩ := S.deriv_locLip F 1 2 zero_lt_one (by norm_num)
  refine ⟨C,hC,fun a b ha hab hb => ?_⟩
  rcases eq_or_lt_of_le hab with rfl|hab
  · simp
  have Hder : ∀ t,0<t→HasDerivAt (N f) (deriv f (1+t)+1) t := by
    intro t ht
    have H := (S.hasDeriv F (show 0<1+t by linarith)).comp t ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t))
    change HasDerivAt (fun s => f (1+s)-1+s) _ _
    simpa [Function.comp_def,Pi.add_def,Pi.sub_def] using (H.sub_const 1).add (hasDerivAt_id t)
  have Hc : ContinuousOn (N f) (Icc a b) := fun t ht => (Hder t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨w,hw,Hw⟩ := exists_hasDerivAt_eq_slope (N f) (fun t => deriv f (1+t)+1) hab Hc
    (fun t ht => Hder t (ha.trans ht.1))
  have HE := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp Hw
  have Hg := HC 1 (1+w) le_rfl (by linarith [hw.1]) (by linarith [hw.2])
  rw [S.deriv_one F hn,sub_neg_eq_add,show 1+w-1=w by ring] at Hg
  rw [←HE,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (Hg.trans (mul_le_mul_of_nonneg_left hw.2.le hC)) (sub_nonneg.mpr hab.le)

lemma Sol.T_step_limit {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) {c : ℝ} (hc : 0<c) :
    Tendsto (fun y => T f y (c+1)-T f y c-T f y 1) R0 (𝓝 0) := by
  obtain ⟨C,hC,HC⟩ := N_mvt_bound S F hn
  obtain ⟨K,hK,δ,hδ,HK⟩ := S.bigD F c hc
  apply bound_zero (C:=C*K) (δ:=min 1 δ) (by positivity) (lt_min zero_lt_one hδ)
  intro y hy hyδ
  let z := f (f y+c)
  have hz : 0<z := S.pos _ (by linarith [S.pos y hy])
  have hd := S.d_pos hy hc
  have HE : y-z=d f y c := rfl
  have hzle : z≤y := by linarith
  have H := HC z y hz hzle (hyδ.le.trans (min_le_left ..))
  have H' := HK y hy (hyδ.trans_le (min_le_right ..))
  have Eq : T f y (c+1)-T f y c-T f y 1=(N f z-N f y)/y^2 := by
    unfold T
    rw [S.dsemigroup hy hc,S.d_one hn hz,S.d_one hn hy]
    ring
  rw [Eq,abs_div,abs_of_nonneg (sq_nonneg y),abs_sub_comm]
  apply (div_le_iff₀ (sq_pos_of_pos hy)).2
  rw [HE] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left H' (show 0≤C*y by positivity)]

lemma Sol.T_integer_limit {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) (n : ℕ) :
    Tendsto (fun y => T f y (n:ℝ)-(n:ℝ)*T f y 1) R0 (𝓝 0) := by
  induction n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [ev_small zero_lt_one] with y hy
    simp [S.T0 hy.1]
  | succ n ih =>
    by_cases h : n=0
    · subst n; simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) R0 (𝓝 0))
    have L := (S.T_step_limit F hn (show 0<(n:ℝ) by exact_mod_cast (Nat.pos_of_ne_zero h))).add ih
    rw [zero_add] at L
    apply L.congr'
    apply Eventually.of_forall
    intro y
    simp [Nat.cast_succ]
    ring

lemma Sol.T_chords {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {y x n : ℝ} (hy : 0<y) (hx : 0<x) (hxn : x<n) :
    (x/n)*T f y n≤T f y x ∧ T f y x≤(n+1-x)*T f y n-(n-x)*T f y (n+1) := by
  have hn := hx.trans hxn
  have hf := S.pos y hy
  have H1 := F.secant_mono (a:=f y) (x:=f y+x) (y:=f y+n) hf
    (by change 0<f y+x; positivity) (by change 0<f y+n; positivity)
    (by linarith) (by linarith) (by linarith)
  rw [S.inv y hy,show f y+x-f y=x by ring,show f y+n-f y=n by ring] at H1
  have H1' := (div_le_div_iff₀ hx hn).mp H1
  have HD : (x/n)*d f y n≤d f y x := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).2
    unfold d
    nlinarith only [H1']
  have H2 := F.slope_mono_adjacent (x:=f y+x) (y:=f y+n) (z:=f y+(n+1))
    (by change 0<f y+x; positivity) (by change 0<f y+(n+1); positivity) (by linarith) (by linarith)
  rw [show f y+n-(f y+x)=n-x by ring,
    show f y+(n+1)-(f y+n)=1 by ring,div_one] at H2
  have H2' := (div_le_iff₀ (sub_pos.mpr hxn)).mp H2
  have HE : d f y x≤(n+1-x)*d f y n-(n-x)*d f y (n+1) := by unfold d; nlinarith only [H2']
  refine ⟨?_,?_⟩
  · unfold T; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right HD (sq_nonneg _)
  · unfold T
    rw [←mul_div_assoc,←mul_div_assoc,←sub_div]
    exact div_le_div_of_nonneg_right HE (sq_nonneg _)

lemma Sol.T_linear_error {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) {c : ℝ} (hc : 0<c) :
    Tendsto (fun y => T f y c-c*T f y 1) R0 (𝓝 0) := by
  obtain ⟨n,hcn⟩ := exists_nat_gt c
  have hnR : 0<(n:ℝ) := hc.trans hcn
  have L := (S.T_integer_limit F hn n).const_mul (c/(n:ℝ))
  have U1 := (S.T_integer_limit F hn n).const_mul ((n:ℝ)+1-c)
  have U2 := (S.T_integer_limit F hn (n+1)).const_mul ((n:ℝ)-c)
  have U := U1.sub U2
  simp only [mul_zero,sub_zero] at L U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [ev_small zero_lt_one] with y hy
    have H := (S.T_chords F hy.1 hc hcn).1
    change c/(n:ℝ)*(T f y n-(n:ℝ)*T f y 1)≤T f y c-c*T f y 1
    have E : c/(n:ℝ)*(n:ℝ)=c := by field_simp
    calc
      _ = c/(n:ℝ)*T f y n-c*T f y 1 := by rw [mul_sub,←mul_assoc,E]
      _ ≤ _ := sub_le_sub_right H _
  · filter_upwards [ev_small zero_lt_one] with y hy
    have H := (S.T_chords F hy.1 hc hcn).2
    change T f y c-c*T f y 1≤((n:ℝ)+1-c)*(T f y n-(n:ℝ)*T f y 1)-
      ((n:ℝ)-c)*(T f y ((n+1:ℕ):ℝ)-((n+1:ℕ):ℝ)*T f y 1)
    push_cast
    nlinarith only [H]
end Alsina
