import CutKernel
open scoped BigOperators
namespace MS
noncomputable section
open Finset
variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (G : MultiGraph) (K : ℕ→Bilin H) (B : Finset ℕ) (r : ℕ) (b : ℕ→Bool→H)
def outPt (z : ℕ) (a : ℕ→S) := pt F r b (outV G B z) z (outerSide G B z) a
lemma cut_ef {z : ℕ} (hr : r∉B) (hz : z∈G.cut B) (a : ℕ→S) :
    ef F G K r b z a=cutMap G K B z (outPt F G B r b z a) (F.u (a (innerV G B z))) := by
  obtain ⟨_,hcut⟩ := mem_filter.mp hz
  rcases hcut with ⟨hs,hd⟩|⟨hs,hd⟩
  · have hh : G.src z≠r := fun h=>hr (h ▸ hs)
    simp [ef,cutMap,outPt,innerV,outV,outerSide,hs,hd,pt,hh]
  · have hh : G.dst z≠r := fun h=>hr (h ▸ hd)
    simp [ef,cutMap,outPt,innerV,outV,outerSide,hs,hd,pt,hh]
lemma inner_prod_orig (hr : r∉B) (a : ℕ→S) : prod F G K r b (innerEdges G B) a=intProd F G K B a := by
  unfold prod intProd
  apply prod_congr rfl; intro z hz
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hz
  have hsr : G.src z≠r := fun h=>hr (h ▸ hs)
  have hdr : G.dst z≠r := fun h=>hr (h ▸ hd)
  simp [ef,pt,hsr,hdr]
lemma touch_prod_eq {e f : ℕ} (hr : r∉B) (hEF : G.cut B={e,f}) (hne : e≠f) :
    prod F G K r b (touch G B) = fun a=>raw F G K B e f (outPt F G B r b e a) (outPt F G B r b f a) a := by
  have he : e∈G.cut B := by simp [hEF]
  have hf : f∈G.cut B := by simp [hEF]
  funext a
  rw [←touch_cut_split G B, prod_union F G K r b (inner_cut_disj G B),inner_prod_orig F G K B r b hr,hEF]
  unfold prod raw
  rw [prod_pair hne,cut_ef F G K B r b hr he,cut_ef F G K B r b hr hf]
  ring
lemma ext_prod_indep {v : ℕ} (hv : v∈B) : Indep v (prod F G K r b (extEdges G B)) := by
  apply prod_indep F G K r b
  intro z hz
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hz
  exact ⟨fun h=>hs (h ▸ hv),fun h=>hd (h ▸ hv)⟩
lemma outPt_indep {z v : ℕ} (hz : z∈G.cut B) (hv : v∈B) (a : ℕ→S) (s : S) :
    outPt F G B r b z (Function.update a v s)=outPt F G B r b z a := by
  apply pt_update F r b
  exact fun h=>(outV_not G B hz) (h ▸ hv)

def outK (e : ℕ) (M : Bilin H) (z : ℕ) := if z=e then M else K z
def outAnchor (e f : ℕ) (z : ℕ) (s : Bool) : H :=
    if z=e then (if s=false then b e (outerSide G B e) else b f (outerSide G B f)) else b z s
lemma outAnchor_bound (e f : ℕ) (hb : ∀ z s,‖b z s‖≤1) (z : ℕ) (s : Bool) : ‖outAnchor G B b e f z s‖≤1 := by
  unfold outAnchor
  split
  · split <;> apply hb
  · apply hb
lemma outside_ef_ext {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (M : Bilin H)
    {z : ℕ} (hz : z∈extEdges G B) (a : ℕ→S) :
    ef F (outsideG G B he hf) (outK K e M) r (outAnchor G B b e f) z a=ef F G K r b z a := by
  have hne : z≠e := fun h=>cut_not_ext G B he (h ▸ hz)
  change ((outK K e M z).map (pt F r (outAnchor G B b e f) (if z=e then outV G B e else G.src z) z false a)
    (pt F r (outAnchor G B b e f) (if z=e then outV G B f else G.dst z) z true a)) = _
  simp [outK,hne,pt,outAnchor,ef]
lemma outside_ef_new {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (M : Bilin H) (a : ℕ→S) :
    ef F (outsideG G B he hf) (outK K e M) r (outAnchor G B b e f) e a=M.map (outPt F G B r b e a) (outPt F G B r b f a) := by
  change ((outK K e M e).map (pt F r (outAnchor G B b e f) (if e=e then outV G B e else G.src e) e false a)
    (pt F r (outAnchor G B b e f) (if e=e then outV G B f else G.dst e) e true a)) = _
  simp [outK,pt,outAnchor,outPt]
lemma outside_prod_eq {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (M : Bilin H) (a : ℕ→S) :
    prod F (outsideG G B he hf) (outK K e M) r (outAnchor G B b e f) (outsideG G B he hf).edges a=
    M.map (outPt F G B r b e a) (outPt F G B r b f a)*prod F G K r b (extEdges G B) a := by
  change prod F (outsideG G B he hf) (outK K e M) r (outAnchor G B b e f) (insert e (extEdges G B)) a = _
  unfold prod
  rw [prod_insert (cut_not_ext G B he),outside_ef_new F G K B r b he hf M]
  congr 1
  exact prod_congr rfl fun z hz=>outside_ef_ext F G K B r b he hf M hz a

theorem contract_eval {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (hEF : G.cut B={e,f}) (hne : e≠f)
    (hr : r∉B) (a₀ : ℕ→S) (M : Bilin H) (hM : M.map=kernelMap F G K B e f a₀) :
    integrate F.w B.toList (prod F G K r b G.edges) =
      prod F (outsideG G B he hf) (outK K e M) r (outAnchor G B b e f) (outsideG G B he hf).edges := by
  have hprod : prod F G K r b G.edges = prod F G K r b (touch G B)*prod F G K r b (extEdges G B) := by
    funext a; change prod F G K r b G.edges a=prod F G K r b (touch G B) a*prod F G K r b (extEdges G B) a
    rw [←prod_union F G K r b (touch_disj G B),touch_split G B]
  rw [hprod,int_mul_indep F.w _ _ _ (fun v hv=>ext_prod_indep F G K B r b (mem_toList.mp hv)),touch_prod_eq F G K B r b hr hEF hne]
  have hpara := int_param F.w B.toList (fun a=>(outPt F G B r b e a,outPt F G B r b f a))
    (fun p=>raw F G K B e f p.1 p.2)
    (fun v hv a s=>Prod.ext (outPt_indep F G B r b he (mem_toList.mp hv) a s) (outPt_indep F G B r b hf (mem_toList.mp hv) a s))
  have hpara' : integrate F.w B.toList (fun a=>raw F G K B e f (outPt F G B r b e a) (outPt F G B r b f a) a) =
      fun a=>integrate F.w B.toList (raw F G K B e f (outPt F G B r b e a) (outPt F G B r b f a)) a := hpara
  rw [hpara']
  funext a
  rw [outside_prod_eq F G K B r b he hf M a,hM,kernelMap_apply]
  change integralKernel F G K B e f a (outPt F G B r b e a) (outPt F G B r b f a)*_ = _
  rw [kernel_indep F G K B he hf a a₀]

end
end MS
