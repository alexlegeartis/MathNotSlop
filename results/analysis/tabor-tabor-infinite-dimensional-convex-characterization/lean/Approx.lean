import Cone
open Set Function
namespace Tabor
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set X} {W : Set E}

def Weighted (h : C(W,ℝ)) (ε : ℝ) (g : C(K,ℝ)) : Prop :=
  ∃ (r : ℝ) (f : C(K,ℝ)),0≤r ∧ RankOneTest h ε f ∧ g=r•f

def FiniteApprox (h : C(W,ℝ)) (ε : ℝ) : Set C(K,ℝ) :=
  {f | ∃ (c : C(K,ℝ)) (l : List C(K,ℝ)),ConvFun c ∧
    (∀ g∈l,Weighted h ε g) ∧ f=c+l.sum}

theorem finiteApprox_convex {h : C(W,ℝ)} {ε : ℝ} {f : C(K,ℝ)} (hf : ConvFun f) :
  f∈FiniteApprox h ε := by
  refine ⟨f,[],hf,by simp,by simp⟩

theorem finiteApprox_test {h : C(W,ℝ)} {ε : ℝ} {f : C(K,ℝ)} (hf : RankOneTest h ε f) :
  f∈FiniteApprox h ε := by
  refine ⟨0,[f],convex_zero K,?_,by simp⟩
  intro g hg
  have hgf : g=f := by simpa using hg
  subst g
  exact ⟨1,f,by norm_num,hf,by simp⟩

theorem finiteApprox_add {h : C(W,ℝ)} {ε : ℝ} {f g : C(K,ℝ)}
    (hf : f∈FiniteApprox h ε) (hg : g∈FiniteApprox h ε) : f+g∈FiniteApprox h ε := by
  obtain ⟨c,l,hc,hl,rfl⟩:=hf
  obtain ⟨d,m,hd,hm,rfl⟩:=hg
  refine ⟨c+d,l++m,convex_add hc hd,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with Hj|Hj
    · exact hl _ Hj
    · exact hm _ Hj
  · rw [List.sum_append]; abel

theorem sum_smul_list (r : ℝ) (l : List C(K,ℝ)) :
    r•l.sum=(l.map (r•·)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [smul_add,ih]

theorem finiteApprox_smul {h : C(W,ℝ)} {ε r : ℝ} {f : C(K,ℝ)} (hr : 0≤r)
    (hf : f∈FiniteApprox h ε) : r•f∈FiniteApprox h ε := by
  obtain ⟨c,l,hc,hl,rfl⟩:=hf
  refine ⟨r•c,l.map (r•·),convex_smul hc hr,?_,?_⟩
  · intro j hj
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hj
    obtain ⟨p,z,hp,hz,rfl⟩:=hl _ hg
    exact ⟨r*p,z,mul_nonneg hr hp,hz,by rw [smul_smul]⟩
  · rw [smul_add,sum_smul_list]

def approxMonoid (h : C(W,ℝ)) (ε : ℝ) : AddSubmonoid C(K,ℝ) :=
  { carrier := FiniteApprox h ε
    add_mem' := finiteApprox_add
    zero_mem' := finiteApprox_convex (convex_zero K) }

theorem approxClosure_cone (h : C(W,ℝ)) (ε : ℝ) :
    ClosedCone (closure (FiniteApprox (K:=K) h ε)) := by
  let S:=approxMonoid (K:=K) h ε
  refine ⟨isClosed_closure,subset_closure (finiteApprox_convex (convex_zero K)),?_,?_⟩
  · intro f g hf hg
    change f∈S.topologicalClosure at hf
    change g∈S.topologicalClosure at hg
    exact S.topologicalClosure.add_mem hf hg
  · intro r f hr hf
    have H : MapsTo (fun g : C(K,ℝ)=>r•g) (FiniteApprox h ε) (FiniteApprox h ε):=
      fun g hg=>finiteApprox_smul hr hg
    exact H.closure (by fun_prop) hf

/-- Stronger rank-one approximation: the closure of the finite nonnegative
linear combinations plus a single convex function equals C(K). -/
theorem rankOne_approximation (oneDim : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) (ε : ℝ) (hε : 0<ε) :
    closure (FiniteApprox (K:=K) g ε)=univ := by
  exact rankOne_cone_full oneDim hK (approxClosure_cone g ε)
    (fun f hf=>subset_closure (finiteApprox_convex hf)) hKconv g hn ε hε
    (fun f hf=>subset_closure (finiteApprox_test hf))

/-- Finite approximation with an actual strict sup-norm error bound. -/
theorem finite_sup_norm_approximation (oneDim : OneDimTheorem) [CompactSpace K]
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ)
    (f : C(K,ℝ)) : ∃ (c : C(K,ℝ)) (l : List C(K,ℝ)),ConvFun c ∧
      (∀ j∈l,Weighted g ε j) ∧ ‖f-(c+l.sum)‖<δ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hf : f∈closure (FiniteApprox (K:=K) g ε):=by
    rw [rankOne_approximation oneDim hK hKconv g hn ε hε]; trivial
  obtain ⟨b,hb,hclose⟩:=Metric.mem_closure_iff.mp hf δ hδ
  obtain ⟨c,l,hc,hl,rfl⟩:=hb
  exact ⟨c,l,hc,hl,by simpa [dist_eq_norm] using hclose⟩

/-- Literal finite uniform approximation in the sup norm. -/
theorem finite_uniform_approximation (oneDim : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ)
    (f : C(K,ℝ)) : ∃ (c : C(K,ℝ)) (l : List C(K,ℝ)),ConvFun c ∧
      (∀ j∈l,Weighted g ε j) ∧ ∀ x:K, |f x-(c+l.sum) x|<δ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : f∈closure (FiniteApprox (K:=K) g ε):=by
    rw [rankOne_approximation oneDim hK hKconv g hn ε hε]; trivial
  obtain ⟨b,hb,hclose⟩:=Metric.mem_closure_iff.mp hf δ hδ
  obtain ⟨c,l,hc,hl,rfl⟩:=hb
  refine ⟨c,l,hc,hl,fun x=>?_⟩
  rw [dist_eq_norm] at hclose
  exact lt_of_le_of_lt (by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f-(c+l.sum)) x) hclose

/-- Exact original Theorem 1: the source's larger affine selfmap family.
Any closed wedge containing this family and the convex functions is full. -/
theorem original_wedge_theorem (oneDim : OneDimTheorem) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (g : C(K,ℝ)) (hn : ¬ConvFun g) (ε : ℝ) (hε : 0<ε)
    (F : Set C(K,ℝ)) (hF : ClosedCone F) (hc : ∀ f,ConvFun f→f∈F)
    (htest : ∀ d : C(K,K),SegAffine d→(∀ x y,dist (d x) (d y)≤ε*dist x y)→g.comp d∈F) :
    F=univ := by
  refine rankOne_cone_full oneDim hK hF hc hKconv g hn ε hε ?_
  intro f hf
  obtain ⟨L,hL,hLip,v,m,rfl⟩:=hf
  apply htest _ (affineRestriction_affine L v m)
  intro x y
  exact (affineRestriction_lip L v m x y).trans
    (mul_le_mul_of_nonneg_right hLip.le (dist_nonneg))

end
end Tabor
