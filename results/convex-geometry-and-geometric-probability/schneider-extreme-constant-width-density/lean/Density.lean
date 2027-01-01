import ChainBuild
import DenseArc
import Extreme
import Mathlib.Topology.MetricSpace.HausdorffDistance
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Schneider, Convex Bodies, 1993, Theorem 3.3.1 (pp.158–160),
its width-preservation observation p.160, normalized to width one,
and the support-gradient identity. The novel arc/chain/face argument is not an input. -/
def SmoothInput (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (f : U E→E), Selector f → ∀ ε>0, ∃ (g : U E→E) (G : E→E),
    Selector g ∧ ContDiffOn ℝ 2 G {x : E | x≠0} ∧ (∀ u, g u=G u.val) ∧
    ∀ u, |⟪u.val,f u⟫_ℝ-⟪u.val,g u⟫_ℝ|≤ε
theorem close_symm {ε : ℝ} {K W : Set E} (h : Close ε K W) : Close ε W K := by
  constructor
  · intro y hy; obtain ⟨x,hx,H⟩ := h.2 y hy; exact ⟨x,hx,by simpa [norm_sub_rev] using H⟩
  · intro x hx; obtain ⟨y,hy,H⟩ := h.1 x hx; exact ⟨y,hy,by simpa [norm_sub_rev] using H⟩
theorem close_trans {a b : ℝ} {K W V : Set E} (h : Close a K W) (h' : Close b W V) :
    Close (a+b) K V := by
  constructor
  · intro x hx
    obtain ⟨y,hy,H⟩ := h.1 x hx
    obtain ⟨z,hz,J⟩ := h'.1 y hy
    refine ⟨z,hz,?_⟩
    rw [show x-z=(x-y)+(y-z) by abel]
    exact (norm_add_le _ _).trans (add_le_add H J)
  · intro z hz
    obtain ⟨y,hy,H⟩ := h'.2 z hz
    obtain ⟨x,hx,J⟩ := h.2 y hy
    refine ⟨x,hx,?_⟩
    rw [show x-z=(x-y)+(y-z) by abel]
    exact (norm_add_le _ _).trans (add_le_add J H)
theorem close_mono {a b : ℝ} {K W : Set E} (h : Close a K W) (hab : a≤b) :
    Close b K W := ⟨fun x hx=>by obtain ⟨y,hy,H⟩ := h.1 x hx; exact ⟨y,hy,H.trans hab⟩,
      fun y hy=>by obtain ⟨x,hx,H⟩ := h.2 y hy; exact ⟨x,hx,H.trans hab⟩⟩
theorem round_close (e : U E) {f : U E→E} (hf : Selector f) {ε : ℝ} (he : 0<ε) :
    ∃ θ : ℝ, 0<θ ∧ θ≤1 ∧ Close ε (Body f) (Body (round f θ)) := by
  let M := ‖f e‖+2
  have hm : 0<M := by positivity
  let θ := min 1 (ε/M)
  have ht : 0<θ := lt_min (by norm_num) (by positivity)
  have ht' : θ≤1 := min_le_left _ _
  refine ⟨θ,ht,ht',support_close e hf (round_selector hf θ ht.le ht') he.le ?_⟩
  intro u
  have hN : ‖f u‖ ≤ ‖f e‖+1 := by
    have H := norm_add_le (f u-f e) (f e)
    rw [sub_add_cancel] at H
    linarith [hf.2 u e]
  have h := abs_real_inner_le_norm u.val (f u-round f θ u)
  rw [inner_sub_right,u.property,one_mul] at h
  have heq : f u-round f θ u=θ•(f u-(1/2:ℝ)•u.val) := by unfold round; module
  have J := norm_sub_le (f u) ((1/2:ℝ)•u.val)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),u.property,mul_one] at J
  have H := mul_le_mul_of_nonneg_left (show ‖f u-(1/2:ℝ)•u.val‖≤M by dsimp [M]; linarith) ht.le
  rw [heq,norm_smul,Real.norm_of_nonneg ht.le] at h
  exact h.trans (H.trans ((le_div_iff₀ hm).mp (min_le_right _ _)))
theorem collinear_extreme (e : U E) (hall : ∀ x : E, ∃ c : ℝ, x=c•e.val)
    {f : U E→E} (hf : Selector f) : ExtremeWidth (Body f) := by
  have hunit (u : U E) : u=e ∨ u=opp e := by
    obtain ⟨c,hc⟩ := hall u.val
    have h := congrArg norm hc
    rw [u.property,norm_smul,Real.norm_eq_abs,e.property,mul_one] at h
    rcases abs_choice c with H|H
    · left; apply Subtype.ext; rw [hc,←H,←h,one_smul]
    · right; apply Subtype.ext
      have hc' : c= -1 := by linarith
      rw [hc,hc',neg_one_smul,opp_val]
  have unique (g : U E→E) (hg : g∈Anchored e (f e)) : g=f := by
    funext u
    rcases hunit u with rfl|rfl
    · exact hg.2
    · have h := hg.1.1 e
      have j := hf.1 e
      rw [hg.2] at h
      rw [←j] at h
      exact sub_right_inj.mp h
  have H : f∈(Anchored e (f e)).extremePoints ℝ := ⟨⟨hf,rfl⟩,fun _ hg _ _ _ => unique _ hg⟩
  exact extreme_body e (f e) H
theorem density [Nontrivial E] (C : CompletionInput E) (S : SmoothInput E)
    {K : Set E} (hk : Width K) {ε : ℝ} (he : 0<ε) :
    ∃ W, ExtremeWidth W ∧ Metric.hausdorffDist K W<ε := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let e := direction v hv
  let f := select hk
  have hf : Selector f := select_selector hk
  have Hbody : Body f=K := body_select hk
  have hpos : 0<ε/4 := by positivity
  by_cases hn : ∃ a b : E, a≠0 ∧ ∀ c : ℝ, b≠c•a
  · obtain ⟨a,b,ha,hb⟩ := hn
    obtain ⟨g,G,hg,hG,heq,hfg⟩ := S f hf (ε/4) hpos
    have hclose := support_close e hf hg hpos.le hfg
    obtain ⟨θ,ht,ht',hθclose⟩ := round_close e hg hpos
    let j := round g θ
    have hj : Selector j := round_selector hg θ ht.le ht'
    have hji := round_inj hg θ ht ht'
    obtain ⟨A,hnet⟩ := denseArc a b ha hb (show 0<(ε/4)/3 by positivity)
    have hGs : ContDiff ℝ 2 (fun t => g (A.dir t)) := by
      have hm : ∀ t, A.u t ∈ {x : E | x≠0} := by
        intro t; exact norm_ne_zero_iff.mp (by rw [A.unit]; exact one_ne_zero)
      have H := hG.comp_contDiff A.smooth hm
      have E : (fun t => g (A.dir t))=G ∘ A.u := funext (fun t=>heq (A.dir t))
      rwa [E]
    have hJs : ContDiff ℝ 2 (signedBase j A true) := by
      change ContDiff ℝ 2 (fun t => (1-θ)•g (A.dir t)+(θ/2)•A.u t)
      exact (hGs.const_smul _).add (A.smooth.const_smul _)
    have hgap := gap_pos hg ht ht' A hJs
    obtain ⟨P,hP⟩ := chain_approximation hj hji A hJs hgap hpos hnet
    obtain ⟨W,hW,hJW⟩ := finish_from_chain C hj P hpos.le hP
    have htotal := close_trans (close_trans hclose hθclose) hJW
    rw [Hbody] at htotal
    refine ⟨W,hW,lt_of_le_of_lt ?_ (show ε/4+ε/4+ε/4<ε by linarith)⟩
    apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
    · intro x hx; obtain ⟨y,hy,H⟩ := htotal.1 x hx; exact ⟨y,hy,by simpa [dist_eq_norm] using H⟩
    · intro y hy; obtain ⟨x,hx,H⟩ := htotal.2 y hy; exact ⟨x,hx,by simpa [dist_eq_norm,norm_sub_rev] using H⟩
  · have hall : ∀ x : E, ∃ c : ℝ, x=c•e.val := by
      intro x
      by_contra! h
      exact hn ⟨e.val,x,norm_ne_zero_iff.mp (by rw [e.property]; exact one_ne_zero),h⟩
    have h := collinear_extreme e hall hf
    rw [Hbody] at h
    exact ⟨K,h,by simpa using he⟩
end CW
