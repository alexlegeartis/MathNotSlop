import Profile
import Tails
import Diagonal
open Set Filter Topology
open scoped ContDiff
namespace BM
noncomputable section

def τ (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
lemma τ_pos (n : ℕ) : 0<τ n := by unfold τ; positivity
lemma τ_tendsto : Tendsto τ atTop (𝓝 0) := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_const (1/2)
  change Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0)
  simpa only [pow_succ,zero_mul] using H

lemma radial_of_even {g : ℝ→ℝ} (he : ∀ x,g (-x)=g x) :
    radial g=(fun p : Pair=>g (p.1-p.2)) := by
  funext p
  unfold radial
  rcases le_or_gt 0 (p.1-p.2) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h.le,he]
lemma radial_cd {g : ℝ→ℝ} (he : ∀ x,g (-x)=g x) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (radial g) := by
  rw [radial_of_even he]
  exact hg.comp (contDiff_fst.sub contDiff_snd)

theorem smooth_profile_zero {M : Set ℝ} (hM : Monoid01 M) (hc : IsClosed M)
    (h0 : (0:ℝ)∈M) :
    ∃ g : ℝ→ℝ, (∀ x,g (-x)=g x) ∧ ContDiff ℝ ∞ g ∧
      (∀ x,g x∈Icc (0:ℝ) 1) ∧
      (∀ q∈M,∀ r≥0,g (q*r)≤g r) ∧
      g 1=0 ∧ (∀ q∈Icc (0:ℝ) 1,q∉M → 0<g q) := by
  let f := fun n : ℕ => piece M (τ n)
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := piece_cd h0 (τ_pos n)
  have hb (n k : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (f n) x‖≤B :=
    SchurSupport.tail_bound (hf n) (R:=2*(1+τ n)) (c:=Real.smoothTransition (1-τ n))
      (fun x hx=>piece_const_tail hM (τ_pos n) hx.le) k
  obtain ⟨a,ha,haSum,hSum,hsmooth⟩ := SchurSupport.diagonal hf hb
  let C := 1+∑' n,a n
  let g := fun x : ℝ => (∑' n,a n*f n x)/C
  have hAn : 0≤∑' n,a n := tsum_nonneg fun n=>(ha n).le
  have hC : 0<C := by unfold C; linarith
  have hterm (n : ℕ) (x : ℝ) : 0≤a n*f n x :=
    mul_nonneg (ha n).le (piece_bounds M (τ n) x).1
  refine ⟨g,?_,hsmooth.div_const _,?_,?_,?_,?_⟩
  · intro x
    unfold g
    simp only [f,piece_even]
  · intro x
    refine ⟨div_nonneg (tsum_nonneg fun n=>hterm n x) hC.le,(div_le_one hC).2 ?_⟩
    have H := (hSum x).tsum_le_tsum (fun n=>
      mul_le_of_le_one_right (ha n).le (piece_bounds M (τ n) x).2) haSum
    unfold C
    linarith
  · intro q hq r hr
    unfold g
    apply div_le_div_of_nonneg_right _ hC.le
    exact (hSum (q*r)).tsum_le_tsum (fun n=>
      mul_le_mul_of_nonneg_left (piece_scale hM (τ_pos n) hq hr) (ha n).le) (hSum r)
  · unfold g
    simp only [f,piece_member hM (τ_pos _) hM.one,mul_zero,tsum_zero,zero_div]
  · intro q hq hn
    have hd := clipped_pos hM hc hn
    obtain ⟨n,hn'⟩ := (τ_tendsto.eventually_lt_const (show 0<clipped M q/2 by positivity)).exists
    have H : 0<f n q := piece_detect h0 (τ_pos n) hq hn (by linarith)
    apply div_pos _ hC
    exact (mul_pos (ha n) H).trans_le ((hSum q).le_tsum n (fun j _=>hterm j q))

/-- The exceptional monoid {1}, where zero is not an allowed contraction. -/
def singletonProfile (x : ℝ) : ℝ := Real.smoothTransition ((x^2-1)^2)
lemma singletonProfile_cd : ContDiff ℝ ∞ singletonProfile :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).pow 2)
lemma singletonProfile_even (x : ℝ) : singletonProfile (-x)=singletonProfile x := by
  simp [singletonProfile]
lemma singletonProfile_bounds (x : ℝ) : singletonProfile x∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma singletonProfile_one : singletonProfile 1=0 := by simp [singletonProfile]
lemma singletonProfile_pos {q : ℝ} (hq : q∈Icc (0:ℝ) 1) (hn : q∉({1}:Set ℝ)) :
    0<singletonProfile q := by
  apply Real.smoothTransition.pos_of_pos
  have hq' : q<1 := lt_of_le_of_ne hq.2 (fun h=>hn (by simpa using h))
  have hs := mul_self_lt_mul_self hq.1 hq'
  apply sq_pos_of_ne_zero
  nlinarith

theorem smooth_realization {M : Set ℝ} (hM : Monoid01 M) (hc : IsClosed M) :
    ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ ContDiff ℝ ∞ f ∧ params f=M := by
  rcases monoid_zero_or_one hM hc with h0|he
  · obtain ⟨g,hev,hg,hb,hm,h1,hpos⟩ := smooth_profile_zero hM hc h0
    exact ⟨radial g,radial_sym g,fun p=>hb _,radial_cd hev hg,radial_realize hM hm h1 hpos⟩
  · subst M
    refine ⟨radial singletonProfile,radial_sym _,fun p=>singletonProfile_bounds _,
      radial_cd singletonProfile_even singletonProfile_cd,
      radial_realize hM ?_ singletonProfile_one (fun _=>singletonProfile_pos)⟩
    intro q hq r hr
    have E : q=1 := hq
    rw [E,one_mul]

theorem smooth_classification (M : Set ℝ) :
    Monoid01 M ∧ IsClosed M ↔
      ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ ContDiff ℝ ∞ f ∧ params f=M := by
  constructor
  · rintro ⟨hM,hc⟩
    exact smooth_realization hM hc
  · rintro ⟨f,_,_,hf,rfl⟩
    exact ⟨params_monoid f,params_closed hf.continuous.lowerSemicontinuous⟩
end
end BM
