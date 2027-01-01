import Model
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Abel
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def select {W : Set E} (hw : Width W) (u : U E) : E :=
  Classical.choose (hw.2.2.2.2 u)
theorem select_pair {W : Set E} (hw : Width W) (u : U E) :
    ∃ y∈W, select hw u ∈ W ∧ select hw u-y=u.val := by
  obtain ⟨h, y, hy, he⟩ := Classical.choose_spec (hw.2.2.2.2 u)
  exact ⟨y,hy,h,he⟩
theorem select_mem {W : Set E} (hw : Width W) (u : U E) : select hw u∈W :=
  (Classical.choose_spec (hw.2.2.2.2 u)).1
theorem select_selector {W : Set E} (hw : Width W) : Selector (select hw) := by
  refine ⟨?_,fun u v => hw.2.2.2.1 _ (select_mem hw u) _ (select_mem hw v)⟩
  intro u
  obtain ⟨y,hy,hx,he⟩ := select_pair hw u
  obtain ⟨z,hz,hopp,ho⟩ := select_pair hw (opp u)
  have he' : y-select hw u=(opp u).val := by rw [opp_val,←he]; abel
  have K := (diam_pair_unique hw (opp u) hy hx hopp hz he' ho).1
  rwa [← K]
theorem width_subset {W : Set E} (hw : Width W) : W ⊆ Body (select hw) := by
  intro x hx u
  have H := inner_le_unit u (x-select hw (opp u))
    (hw.2.2.2.1 x hx _ (select_mem hw _))
  have J := congrArg (fun z : E => ⟪u.val,z⟫_ℝ) ((select_selector hw).1 u)
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, u.property, one_pow] at H J
  linarith
theorem body_select [CompleteSpace E] {W : Set E} (hw : Width W) :
    Body (select hw) = W := by
  refine Subset.antisymm ?_ (width_subset hw)
  intro x hx
  by_contra hn
  obtain ⟨l,c,hl,hc⟩ := geometric_hahn_banach_closed_point hw.2.1 hw.1.isClosed hn
  let v : E := (InnerProductSpace.toDual ℝ E).symm l
  have hL (z : E) : ⟪v,z⟫_ℝ=l z := InnerProductSpace.toDual_symm_apply
  have hv : v≠0 := by
    intro he
    obtain ⟨z,hz⟩ := hw.2.2.1
    have H := hl z hz
    rw [← hL,he,inner_zero_left] at H hc
    exact (lt_asymm H hc)
  let u := direction v hv
  have H := hx u
  have h1 := mul_le_mul_of_nonneg_left H (norm_nonneg v)
  have h2 (z : E) : ‖v‖*⟪u.val,z⟫_ℝ = l z := by
    rw [← real_inner_smul_left, direction_mul, hL]
  rw [h2,h2] at h1
  exact (not_lt_of_ge h1) ((hl _ (select_mem hw u)).trans hc) -- direction reversed below
theorem select_of_selector [ProperSpace E] (e : U E) {f : U E → E} (hf : Selector f) :
    select (body_width e hf)=f := by
  funext u
  have hw := body_width e hf
  exact (diam_pair_unique hw u (select_mem hw u) (select_mem hw (opp u))
    (selector_mem hf u) (selector_mem hf _) ((select_selector hw).1 u) (hf.1 u)).1
theorem selector_unique [ProperSpace E] (e : U E) {f g : U E → E}
    (hf : Selector f) (hg : Selector g) (h : Body f = Body g) : f=g := by
  funext u
  have hw := body_width e hf
  have hgu : g u∈Body f := h ▸ selector_mem hg u
  have hgo : g (opp u)∈Body f := h ▸ selector_mem hg _
  exact (diam_pair_unique hw u (selector_mem hf u) (selector_mem hf _)
    hgu hgo (hf.1 u) (hg.1 u)).1
theorem shift_selector {f : U E → E} (hf : Selector f) (t : E) :
    Selector (fun u => f u+t) := by
  refine ⟨?_,?_⟩
  · intro u; simpa using hf.1 u
  · intro u v; simpa using hf.2 u v
theorem body_shift (f : U E → E) (t : E) :
    Body (fun u => f u+t)=(fun x => x+t) '' Body f := by
  ext z
  constructor
  · intro hz
    refine ⟨z-t,?_,by abel⟩
    intro u
    have H := hz u
    simp only [inner_sub_right, inner_add_right] at H ⊢
    linarith
  · rintro ⟨x,hx,rfl⟩ u
    simp only [inner_add_right]
    linarith [hx u]
theorem mix_selector {f g : U E → E} (hf : Selector f) (hg : Selector g)
    {a : ℝ} (ha : 0≤a) (ha' : a≤1) :
    Selector (fun u => a • f u+(1-a) • g u) := by
  have diff (u v : U E) : a • f u + (1-a) • g u-(a • f v+(1-a) • g v) =
      a • (f u-f v)+(1-a) • (g u-g v) := by simp only [smul_sub]; abel
  refine ⟨?_,?_⟩
  · intro u; rw [diff,hf.1,hg.1,←add_smul]; simp
  · intro u v
    rw [diff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg (by linarith)]
    have H := mul_le_mul_of_nonneg_left (hf.2 u v) ha
    have J := mul_le_mul_of_nonneg_left (hg.2 u v) (sub_nonneg.mpr ha')
    linarith
theorem mix_width {A B : Set E} (hA : Width A) (hB : Width B)
    {a : ℝ} (ha : 0≤a) (ha' : a≤1) : Width (Mix a A B) := by
  have hcompact : IsCompact (Mix a A B) := by
    have H := (hA.1.prod hB.1).image (continuous_fst.const_smul a |>.add (continuous_snd.const_smul (1-a)))
    convert H using 1
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
  have hc : Convex ℝ (Mix a A B) := by
    rintro z ⟨x,hx,y,hy,rfl⟩ w ⟨v,hv,s,hs,rfl⟩ c d hc hd hcd
    refine ⟨c•x+d•v,hA.2.1 hx hv hc hd hcd,c•y+d•s,hB.2.1 hy hs hc hd hcd,?_⟩
    simp only [smul_add, smul_smul]
    rw [mul_comm c a, mul_comm d a, mul_comm c (1-a), mul_comm d (1-a)]
    abel
  obtain ⟨x,hx⟩ := hA.2.2.1
  obtain ⟨y,hy⟩ := hB.2.2.1
  refine ⟨hcompact,hc,⟨_,x,hx,y,hy,rfl⟩,?_,?_⟩
  · rintro z ⟨x,hx,y,hy,rfl⟩ w ⟨v,hv,s,hs,rfl⟩
    have D : a • x + (1-a) • y-(a • v+(1-a) • s) = a • (x-v)+(1-a) • (y-s) := by
      simp only [smul_sub]; abel
    rw [D]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    have H := mul_le_mul_of_nonneg_left (hA.2.2.2.1 x hx v hv) ha
    have J := mul_le_mul_of_nonneg_left (hB.2.2.2.1 y hy s hs) (sub_nonneg.mpr ha')
    linarith
  · intro u
    obtain ⟨x,hx,v,hv,h1⟩ := hA.2.2.2.2 u
    obtain ⟨y,hy,s,hs,h2⟩ := hB.2.2.2.2 u
    refine ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨v,hv,s,hs,rfl⟩,?_⟩
    have D : a • x + (1-a) • y-(a • v+(1-a) • s) = a • (x-v)+(1-a) • (y-s) := by
      simp only [smul_sub]; abel
    rw [D,h1,h2,← add_smul]; simp
theorem body_mix [ProperSpace E] (e : U E) {f g : U E → E}
    (hf : Selector f) (hg : Selector g) {a : ℝ} (ha : 0≤a) (ha' : a≤1) :
    Body (fun u => a•f u+(1-a)•g u)=Mix a (Body f) (Body g) := by
  let M := Mix a (Body f) (Body g)
  have hw : Width M := mix_width (body_width e hf) (body_width e hg) ha ha'
  have hc := mix_selector hf hg ha ha'
  have H : select hw=(fun u => a•f u+(1-a)•g u) := by
    funext u
    exact (diam_pair_unique hw u (select_mem hw _) (select_mem hw _)
      ⟨_,selector_mem hf _,_,selector_mem hg _,rfl⟩
      ⟨_,selector_mem hf _,_,selector_mem hg _,rfl⟩
      ((select_selector hw).1 u) (hc.1 u)).1
  rw [← H,body_select hw]
end CW
