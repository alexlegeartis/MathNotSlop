import Pullback
import Exps
open Set Function
namespace Tabor
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set X} {W : Set E}

theorem nonconvex_witness {h : C(W,ℝ)} (hn : ¬ConvFun h) :
  ∃ (u v z : W) (t : ℝ),0≤t ∧ t≤1 ∧ z.val=(1-t)•u.val+t•v.val ∧
    (1-t)*h u+t*h v<h z ∧ u≠v := by
  unfold ConvFun at hn
  push Not at hn
  obtain ⟨u,v,t,ht,ht1,z,hz,hviolate⟩:=hn
  refine ⟨u,v,z,t,ht,ht1,hz,hviolate,?_⟩
  intro huv
  subst v
  have hz' : z=u := by
    apply Subtype.ext
    rw [hz]
    module
  subst z
  linarith

/-- The nonconvexity of h forces the whole closed cone for ANY compact source
and ANY convex target. Only the original finite-dimensional Theorem 1 on an
ordinary real interval is used externally. -/
theorem rankOne_cone_full (oneDim : OneDimTheorem) (hK : IsCompact K)
    {F : Set C(K,ℝ)} (hF : ClosedCone F) (hc : ∀ f,ConvFun f→f∈F)
    (hW : Convex ℝ W) (h : C(W,ℝ)) (hn : ¬ConvFun h) (ε : ℝ) (hε : 0<ε)
    (htest : ∀ f,RankOneTest h ε f→f∈F) : F=univ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨u,v,z,t,ht,ht1,hz,hviolate,huv⟩:=nonconvex_witness hn
  have hscalar (l : X→L[ℝ]ℝ) (φ : C(ℝ,ℝ)) :
      (φ.comp ⟨fun x:K=>l x.val,l.continuous.comp continuous_subtype_val⟩)∈F := by
    by_cases hne : K.Nonempty
    · have hJ : IsCompact (l '' K):=hK.image l.continuous
      obtain ⟨a,ha⟩:=hJ.exists_isLeast (hne.image l)
      obtain ⟨b,hb⟩:=hJ.exists_isGreatest (hne.image l)
      have hab : a≤b:=ha.2 hb.1
      by_cases he : a=b
      · have hall (x:K) : l x.val=a:=le_antisymm (by rw [he]; exact hb.2 (mem_image_of_mem l x.property))
          (ha.2 (mem_image_of_mem l x.property))
        apply hc
        intro x y t ht ht1 z hz
        change φ (l z.val)≤(1-t)*φ (l x.val)+t*φ (l y.val)
        rw [hall,hall,hall]
        linarith
      · have hab' : a<b:=lt_of_le_of_ne hab he
        have hl : l≠0:=by
          intro hl
          obtain ⟨x,hx,hxa⟩:=ha.1
          obtain ⟨y,hy,hyb⟩:=hb.1
          simp [hl] at hxa hyb
          exact he (hxa.symm.trans hyb)
        have m : MapsTo l K (Icc a b) := fun x hx=>⟨ha.2 (mem_image_of_mem l hx),hb.2 (mem_image_of_mem l hx)⟩
        let φ' : C(Interval a b,ℝ):=φ.comp ⟨Subtype.val,continuous_subtype_val⟩
        have H:=pullback_all oneDim hF hc h ε htest hε hW u v z t ht ht1 hz hviolate huv l hl hab' m φ'
        convert H using 1
        ext x
        change φ (l x.val)=φ (projection l m x).val
        rw [projection_val]
    · apply hc
      intro x
      exact (hne ⟨x.val,x.property⟩).elim
  refine cone_of_exp hF ?_ ?_
  · intro l
    exact hscalar l ⟨Real.exp,Real.continuous_exp⟩
  · intro l
    exact hscalar l ⟨fun x=>-Real.exp x,Real.continuous_exp.neg⟩

end
end Tabor
