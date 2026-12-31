import Line
open Set Function
namespace Tabor
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set X} {W : Set E}

def projection (l : X→L[ℝ]ℝ) {a b : ℝ} (m : MapsTo l K (Icc a b)) : C(K,Interval a b) :=
  affineRestriction l 0 (by simpa using m)

theorem projection_val (l : X→L[ℝ]ℝ) {a b : ℝ} (m : MapsTo l K (Icc a b)) (x : K) :
  (projection l m x).val=l x.val := by simp [projection,affineRestriction]

theorem projection_affine (l : X→L[ℝ]ℝ) {a b : ℝ} (m : MapsTo l K (Icc a b)) :
  SegAffine (projection l m) := affineRestriction_affine _ _ _

/-- The nonconstant scalar affine parameter produces a genuine global rank-one
map. The constant case produces a convex constant generator instead. -/
theorem pullback_line_test {F : Set C(K,ℝ)} (hF : ClosedCone F)
    (hc : ∀ f,ConvFun f→f∈F) (h : C(W,ℝ)) (ε : ℝ)
    (htest : ∀ f,RankOneTest h ε f→f∈F)
    (hε : 0<ε) (hW : Convex ℝ W) (u v : W) (huv : u≠v)
    (l : X→L[ℝ]ℝ) (hl : l≠0) {a b : ℝ} (hab : a<b)
    (m : MapsTo l K (Icc a b)) (d : C(Interval a b,Interval a b))
    (c s : ℝ) (hd : ∀ x,(d x).val=c+s*x.val)
    (hsmall : ‖l‖ * (|s|/(b-a)*‖v.val-u.val‖)<ε) :
    ((h.comp (segmentMap hW u v hab)).comp d).comp (projection l m)∈F := by
  let w : E := (s/(b-a)) • (v.val-u.val)
  let L : X→L[ℝ]E := l.smulRight w
  let p : E := u.val+((c-a)/(b-a))•(v.val-u.val)
  have he (x : K) : (segmentMap hW u v hab (d (projection l m x))).val=p+L x.val := by
    change segmentEval a b u.val v.val (d (projection l m x)).val=p+L x.val
    rw [hd,projection_val]
    unfold segmentEval
    dsimp [p,L,w]
    rw [smul_smul]
    have heq : (c+s*l x.val-a)/(b-a)=(c-a)/(b-a)+ l x.val*(s/(b-a)) := by ring
    rw [heq,add_smul]
    abel
  by_cases hs : s=0
  · apply hc
    intro x y t ht ht1 z hz
    have hl0 : L=0 := by ext j; simp [L,w,hs]
    have hxy : segmentMap hW u v hab (d (projection l m x)) =
        segmentMap hW u v hab (d (projection l m y)) := by
      apply Subtype.ext; rw [he,he,hl0]; simp
    have hxz : segmentMap hW u v hab (d (projection l m x)) =
        segmentMap hW u v hab (d (projection l m z)) := by
      apply Subtype.ext; rw [he,he,hl0]; simp
    change h (segmentMap hW u v hab (d (projection l m z)))≤
      (1-t)*h (segmentMap hW u v hab (d (projection l m x)))+
        t*h (segmentMap hW u v hab (d (projection l m y)))
    rw [←hxy,←hxz]
    linarith
  · apply htest
    have hw : w≠0 := smul_ne_zero (div_ne_zero hs (ne_of_gt (sub_pos.mpr hab)))
      (sub_ne_zero.mpr (Subtype.val_injective.ne huv.symm))
    have hnorm : ‖L‖<ε := by
      apply (norm_smulRight_le l w).trans_lt
      dsimp [w]
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (sub_pos.mpr hab)]
      exact hsmall
    have hm : MapsTo (fun x=>p+L x) K W := by
      intro x hx
      change p+L x∈W
      rw [←he ⟨x,hx⟩]
      exact (segmentMap hW u v hab (d (projection l m ⟨x,hx⟩))).property
    refine ⟨L,rankOne_of_smulRight l hl w hw,hnorm,p,hm,?_⟩
    ext x
    change h (segmentMap hW u v hab (d (projection l m x)))=h (affineRestriction L p hm x)
    congr 1
    exact Subtype.ext (he x)

/-- For a fixed nonconvexity witness on W, pull back all continuous functions
of any nondegenerate scalar projection of K. -/
theorem pullback_all (oneDim : OneDimTheorem) {F : Set C(K,ℝ)} (hF : ClosedCone F)
    (hc : ∀ f,ConvFun f→f∈F) (h : C(W,ℝ)) (ε : ℝ)
    (htest : ∀ f,RankOneTest h ε f→f∈F) (hε : 0<ε)
    (hW : Convex ℝ W) (u v z : W) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (hz : z.val=(1-t)•u.val+t•v.val) (hv : (1-t)*h u+t*h v<h z)
    (huv : u≠v) (l : X→L[ℝ]ℝ) (hl : l≠0) {a b : ℝ} (hab : a<b)
    (m : MapsTo l K (Icc a b)) (φ : C(Interval a b,ℝ)) :
    φ.comp (projection l m)∈F := by
  let p:=projection l m
  let F' : Set C(Interval a b,ℝ):={φ|φ.comp p∈F}
  let h0:=h.comp (segmentMap hW u v hab)
  let C0:=‖l‖*‖v.val-u.val‖/(b-a)
  have hC0 : 0≤C0 := div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sub_nonneg.mpr hab.le)
  let C:=1+C0
  have hC : 0<C:=by dsimp [C]; linarith
  let η:=ε/(2*C)
  have hη : 0<η := div_pos hε (mul_pos (by norm_num) hC)
  have hfull : F'=univ := by
    refine oneDim a b hab h0 (segmentMap_nonconvex hW h u v z t ht ht1 hz hv hab) η hη F'
      (cone_precomp hF p) ?_ ?_
    · intro f hf
      exact hc _ (convex_comp (projection_affine l m) hf)
    · intro d hd hdLip
      obtain ⟨c,s,hs,hsLip⟩:=affine_interval hab d hd hdLip
      have H : C*|s|≤C*η:=mul_le_mul_of_nonneg_left hsLip hC.le
      have H' : C*η=ε/2:=by dsimp [η]; field_simp [hC.ne']
      have H'' : ‖l‖*(|s|/(b-a)*‖v.val-u.val‖)=C0*|s|:=by dsimp [C0]; ring
      have Hbound : C0*|s|≤C*|s|:=mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
      exact pullback_line_test hF hc h ε htest hε hW u v huv l hl hab m d c s hs (by
        rw [H'']; exact Hbound.trans_lt (H.trans_lt (by rw [H']; linarith)))
  have hφ : φ∈F' := by rw [hfull]; trivial
  exact hφ

end
end Tabor
