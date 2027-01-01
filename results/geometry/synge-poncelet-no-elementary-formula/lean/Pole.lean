import Trig
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Shift
open Filter Topology
open scoped BigOperators
namespace Synge
noncomputable section
def DP (f : ℂ → ℂ) (z : ℂ) : ℂ := z*deriv f z
def pole (x : ℂ) (f : ℂ → ℂ) (n : ℕ) (A : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=A ∧
    ∀ᶠ w in 𝓝[≠] (0:ℂ), f (x+w)=u w/w^n
lemma sinc_local : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=1 ∧
    ∀ᶠ w in 𝓝 (0:ℂ), Complex.sin w=w*u w := by
  have ha : AnalyticAt ℂ Complex.sin 0 := Complex.analyticAt_sin
  have hd : deriv Complex.sin 0=1 := by rw [Complex.deriv_sin]; simp
  have ho : analyticOrderAt Complex.sin 0 = 1 :=
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by rw [hd]; norm_num)
  obtain ⟨u,hu,hun,he⟩ := (AnalyticAt.analyticOrderAt_eq_natCast ha).1 ho
  have he' : Complex.sin =ᶠ[𝓝 (0:ℂ)] (fun w : ℂ => w*u w) := by
    filter_upwards [he] with z hz
    simpa [smul_eq_mul] using hz
  have hder := he'.deriv_eq
  have hdu := ((hasDerivAt_id (0:ℂ)).mul hu.differentiableAt.hasDerivAt).deriv
  change deriv (fun w : ℂ => w*u w) 0 = 1*u 0+0*deriv u 0 at hdu
  rw [hdu,hd] at hder
  refine ⟨u,hu,?_,he'⟩
  simpa using hder.symm
lemma B_pole (n : ℕ) : pole (x n) B 1 (2*x n) := by
  obtain ⟨u,hu,hu0,hs⟩ := sinc_local
  let den : ℂ → ℂ := fun w => Complex.cos w*(2*Complex.cos w^2-1)*(8*Complex.cos w^4-8*Complex.cos w^2+1)
  have hc : AnalyticAt ℂ Complex.cos 0 := Complex.analyticAt_cos
  have hJ : AnalyticAt ℂ (fun w => J (Complex.cos w)) 0 := by
    unfold J
    apply AnalyticAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hU : AnalyticAt ℂ (fun w => (x n+w)*J (Complex.cos w)/u w) 0 :=
    ((analyticAt_const.add analyticAt_id).mul hJ).div hu (by rw [hu0]; norm_num)
  refine ⟨_,hU,by simp [J_one,hu0]; ring,?_⟩
  have hcos : ∀ᶠ w in 𝓝 (0:ℂ), Complex.cos w ≠ 0 :=
    hc.continuousAt.eventually_ne (by simp)
  have hcos2 : ∀ᶠ w in 𝓝 (0:ℂ), 2*Complex.cos w^2-1 ≠ 0 := by
    have hh : ContinuousAt (fun w : ℂ => 2*Complex.cos w^2-1) 0 := by fun_prop
    exact hh.eventually_ne (by norm_num)
  have hcos4 : ∀ᶠ w in 𝓝 (0:ℂ), 8*Complex.cos w^4-8*Complex.cos w^2+1 ≠ 0 := by
    have hh : ContinuousAt (fun w : ℂ => 8*Complex.cos w^4-8*Complex.cos w^2+1) 0 := by fun_prop
    exact hh.eventually_ne (by norm_num)
  have hune : ∀ᶠ w in 𝓝 (0:ℂ), u w ≠ 0 := hu.continuousAt.eventually_ne (by rw [hu0]; norm_num)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,hcos.filter_mono nhdsWithin_le_nhds,
    hcos2.filter_mono nhdsWithin_le_nhds,hcos4.filter_mono nhdsWithin_le_nhds,
    hune.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hc1 hc2 hc4 hu1 hw0
  have hwne : w ≠ 0 := hw0
  have hsne : Complex.sin w ≠ 0 := by rw [hw]; exact mul_ne_zero hwne hu1
  rw [B_local n w hsne hc1 hc2 hc4,hw,pow_one]
  ring
lemma pole_DP {x : ℂ} {f : ℂ → ℂ} {n : ℕ} {a : ℂ} (h : pole x f n a) :
    pole x (DP f) (n+1) (- (n:ℂ)*x*a) := by
  obtain ⟨u,hu,hu0,he⟩ := h
  let U : ℂ → ℂ := fun w => (x+w)*(w*deriv u w-(n:ℂ)*u w)
  have hU : AnalyticAt ℂ U 0 :=
    (analyticAt_const.add analyticAt_id).mul ((analyticAt_id.mul hu.deriv).sub (analyticAt_const.mul hu))
  refine ⟨U,hU,by simp [U,hu0]; ring,?_⟩
  have hd := (show (fun w => f (x+w)) =ᶠ[𝓝[≠] (0:ℂ)] (fun w => u w/w^n) from he).nhdsNE_deriv
  have hu' := hu.eventually_analyticAt
  filter_upwards [hd,hu'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hh huw hw
  have hne : w≠0 := hw
  rw [deriv_comp_const_add] at hh
  have hder := (huw.differentiableAt.hasDerivAt.div ((hasDerivAt_id w).fun_pow n)
    (pow_ne_zero _ hne)).deriv
  change deriv (fun w : ℂ => u w/w^n) w = _ at hder
  simp only [id_eq,mul_one] at hder
  rw [hder] at hh
  change (x+w)*deriv f (x+w) = U w/w^(n+1)
  rw [hh]
  unfold U
  rcases n with _|n
  · simp; field_simp [hne]
  · push_cast
    simp only [pow_succ]
    field_simp [hne]
    <;> ring
lemma pole_weaken {x : ℂ} {f : ℂ → ℂ} {n m : ℕ} {a : ℂ}
    (h : pole x f n a) (hn : n<m) : pole x f m 0 := by
  obtain ⟨u,hu,hu0,he⟩ := h
  refine ⟨fun w => w^(m-n)*u w,(analyticAt_id.pow _).mul hu,?_,?_⟩
  · simp [Nat.sub_ne_zero_of_lt hn]
  · filter_upwards [he,self_mem_nhdsWithin] with w hw hne
    have hn0 : w ≠ 0 := hne
    rw [hw,← Nat.sub_add_cancel hn.le,pow_add]
    field_simp [hn0]
    rw [Nat.add_sub_cancel]
lemma pole_add {x : ℂ} {f g : ℂ → ℂ} {n : ℕ} {a b : ℂ}
    (hf : pole x f n a) (hg : pole x g n b) :
    pole x (fun z => f z+g z) n (a+b) := by
  obtain ⟨u,hu,hu0,hue⟩ := hf
  obtain ⟨v,hv,hv0,hve⟩ := hg
  refine ⟨fun w => u w+v w,hu.add hv,by simp [hu0,hv0],?_⟩
  filter_upwards [hue,hve] with w h1 h2
  rw [h1,h2,add_div]
lemma pole_const_mul {x : ℂ} {f : ℂ → ℂ} {n : ℕ} {a : ℂ}
    (h : pole x f n a) (c : ℂ) : pole x (fun z => c*f z) n (c*a) := by
  obtain ⟨u,hu,hu0,he⟩ := h
  refine ⟨fun w => c*u w,analyticAt_const.mul hu,by simp [hu0],?_⟩
  filter_upwards [he] with w hw
  rw [hw,mul_div_assoc]
lemma pole_zero (x : ℂ) (n : ℕ) : pole x (fun _ => 0) n 0 :=
  ⟨fun _ => 0,analyticAt_const,rfl,Eventually.of_forall (fun _ => by simp)⟩
def DL (a : ℕ → ℂ) (r : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (r+1), a i * (DP^[i]) f z
lemma iter_pole (n r : ℕ) :
    pole (x n) ((DP^[r]) B) (r+1) (2*(-1:ℂ)^r*(r.factorial:ℂ)*(x n)^(r+1)) := by
  induction r with
  | zero => simpa using B_pole n
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    convert pole_DP ih using 1
    rw [Nat.factorial_succ,pow_succ,pow_succ]
    push_cast
    ring
lemma DL_pole (n r : ℕ) (a : ℕ → ℂ) :
    pole (x n) (DL a r B) (r+1)
      (a r* (2*(-1:ℂ)^r*(r.factorial:ℂ)*(x n)^(r+1))) := by
  have hh (i : ℕ) (hi : i<r) :
      pole (x n) (fun z => a i*(DP^[i]) B z) (r+1) 0 := by
    simpa using pole_const_mul (pole_weaken (iter_pole n i) (by omega : i+1<r+1)) (a i)
  have hsum : ∀ N≤r, pole (x n) (fun z => ∑ i ∈ Finset.range N,a i*(DP^[i]) B z) (r+1) 0 := by
    intro N
    induction N with
    | zero => simpa using pole_zero (x n) (r+1)
    | succ N ih =>
      intro hN
      have h := pole_add (ih (by omega)) (hh N (by omega))
      simpa only [Finset.sum_range_succ,add_zero] using h
  have h := pole_add (hsum r le_rfl) (pole_const_mul (iter_pole n r) (a r))
  unfold DL
  simp_rw [Finset.sum_range_succ]
  simpa only [zero_add] using h
end
end Synge
