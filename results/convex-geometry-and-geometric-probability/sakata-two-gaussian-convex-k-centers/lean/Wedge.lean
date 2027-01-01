import Base
namespace Sakata
open Set Real
noncomputable section

lemma wedge_closed (n:ℕ) (w η:ℝ) : IsClosed (wedge n w η) := by
  have h1 : IsClosed {x:X n | x.1∈Icc (0:ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {x:X n | |x.2.1|≤w*x.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {x:X n | |x.2.2.1|≤η*f x.1} := isClosed_le (by fun_prop) (by unfold f; fun_prop)
  have h4 : IsClosed {x:X n | ∀ i, |x.2.2.2 i|≤η} := by
    have H : IsClosed (⋂ i:Fin n,{x:X n | |x.2.2.2 i|≤η}) := isClosed_iInter fun i=>isClosed_le (by fun_prop) continuous_const
    convert H using 1
    ext x; simp
  exact h1.inter (h2.inter (h3.inter h4))

lemma wedge_slab (n:ℕ) (w η:ℝ) : Slab (wedge n w η) := fun x hx=>hx.1
lemma wedge_sym (n:ℕ) (w η:ℝ) : Sym (wedge n w η) := by
  intro x
  simp [wedge,flip,Pi.neg_apply]

lemma wedge_compact (n:ℕ) {w η:ℝ} (hw:0≤w) (hη:0≤η) : IsCompact (wedge n w η) := by
  let lo:X n:=(0,-w,-η,fun _=>-η)
  let hi:X n:=(1,w,η,fun _=>η)
  apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (wedge_closed n w η)
  intro x hx
  have h:=f_bounds (t:=x.1) hx.1
  have hy : |x.2.1|≤w := hx.2.1.trans (by nlinarith [mul_le_mul_of_nonneg_left hx.1.2 hw])
  have hz : |x.2.2.1|≤η := hx.2.2.1.trans (by nlinarith [mul_le_mul_of_nonneg_left h.2 hη])
  refine ⟨⟨hx.1.1,(abs_le.mp hy).1,(abs_le.mp hz).1,fun i=>(abs_le.mp (hx.2.2.2 i)).1⟩,
          ⟨hx.1.2,(abs_le.mp hy).2,(abs_le.mp hz).2,fun i=>(abs_le.mp (hx.2.2.2 i)).2⟩⟩

lemma abs_mix {a b x y u v:ℝ} (ha:0≤a) (hb:0≤b) (hx:|x|≤u) (hy:|y|≤v) :
  |a*x+b*y|≤a*u+b*v := by
  calc
    |a*x+b*y|≤|a*x|+|b*y| := abs_add_le _ _
    _=a*|x|+b*|y| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _≤a*u+b*v := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
lemma wedge_convex (n:ℕ) (w η:ℝ) : Convex ℝ (wedge n w η) := by
  intro x hx y hy a b ha hb hab
  have H1 : a*x.1+b*y.1∈Icc (0:ℝ) 1 := (convex_Icc 0 1) hx.1 hy.1 ha hb hab
  refine ⟨H1,?_,?_,?_⟩
  · change |a*x.2.1+b*y.2.1|≤w*(a*x.1+b*y.1)
    have H:=abs_mix ha hb hx.2.1 hy.2.1
    convert H using 1 <;> ring
  · change |a*x.2.2.1+b*y.2.2.1|≤η*f (a*x.1+b*y.1)
    have H:=abs_mix ha hb hx.2.2.1 hy.2.2.1
    convert H using 1
    unfold f
    calc
      η*(1-(a*x.1+b*y.1)/4) = η*(a+b-(a*x.1+b*y.1)/4) := by rw [hab]
      _ = a*(η*(1-x.1/4))+b*(η*(1-y.1/4)) := by ring
  · intro i
    change |a*x.2.2.2 i+b*y.2.2.2 i|≤η
    have H:=abs_mix ha hb (hx.2.2.2 i) (hy.2.2.2 i)
    rwa [← add_mul,hab,one_mul] at H

lemma wedge_interior (n:ℕ) {w η:ℝ} (hw:0<w) (hη:0<η) : (interior (wedge n w η)).Nonempty := by
  let O : Set (X n) := {x | x.1∈Ioo (0:ℝ) 1 ∧ |x.2.1|<w*x.1 ∧ |x.2.2.1|<η*f x.1 ∧ ∀ i, |x.2.2.2 i|<η}
  have h1 : IsOpen {x:X n | x.1∈Ioo (0:ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {x:X n | |x.2.1|<w*x.1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {x:X n | |x.2.2.1|<η*f x.1} := isOpen_lt (by fun_prop) (by unfold f; fun_prop)
  have h4 : IsOpen {x:X n | ∀ i, |x.2.2.2 i|<η} := by
    have H : IsOpen (⋂ i:Fin n,{x:X n | |x.2.2.2 i|<η}) := isOpen_iInter_of_finite fun i=>isOpen_lt (by fun_prop) continuous_const
    convert H using 1
    ext x; simp
  have hO : IsOpen O := h1.inter (h2.inter (h3.inter h4))
  have hsub : O⊆wedge n w η := fun x hx=>⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2.1.le,hx.2.2.1.le,fun i=>(hx.2.2.2 i).le⟩
  refine ⟨axis n (1/2),interior_maximal hsub hO ?_⟩
  change (1/2:ℝ)∈Ioo 0 1 ∧ |(0:ℝ)| < w*(1/2) ∧ |(0:ℝ)|<η*f (1/2) ∧ ∀ i:Fin n, |(0:ℝ)|<η
  refine ⟨⟨by norm_num,by norm_num⟩,?_,?_,?_⟩
  · rw [abs_zero]; positivity
  · rw [abs_zero]; unfold f; positivity
  · intro i; simpa using hη

theorem wedge_body (n:ℕ) {w η:ℝ} (hw:0<w) (hη:0<η) : Body (wedge n w η) :=
  ⟨wedge_compact n hw.le hη.le,wedge_convex n w η,wedge_interior n hw hη⟩
end
end Sakata
