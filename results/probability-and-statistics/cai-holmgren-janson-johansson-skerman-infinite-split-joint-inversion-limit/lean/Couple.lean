import Affine

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def firstProduct {d:ℕ} (w:RootSpace×(ℕ→(E d×E d))):RootSpace×(ℕ→E d):=(w.1,fun i=>(w.2 i).1)
def secondProduct {d:ℕ} (w:RootSpace×(ℕ→(E d×E d))):RootSpace×(ℕ→E d):=(w.1,fun i=>(w.2 i).2)
lemma firstProduct_meas (d:ℕ):Measurable (@firstProduct d):=measurable_fst.prodMk (measurable_pi_lambda _ (fun i=>measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
lemma secondProduct_meas (d:ℕ):Measurable (@secondProduct d):=measurable_fst.prodMk (measurable_pi_lambda _ (fun i=>measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))

-- NEW countably-many-child comparison. We build the conditional joint
-- product of optimal couplings, derive countable series norms, and then
-- split the difference by finite linearity and uniqueness of L² limits.
theorem affine_compare (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) {d:ℕ} {μ:Measure RootSpace} (hm:IsProbabilityMeasure μ)
    {a v:RootSpace→ℕ→ℝ} (ha:CoeffOK μ a) (hv:CoeffOK μ v) {b c:RootSpace→E d} (hb:L2OK μ b) (hc:L2OK μ c)
    {P Q:ℕ→Law d} {k l:RootSpace→ℕ→ℕ} (hk:∀ i,Measurable (fun r=>k r i)) (hl:∀ i,Measurable (fun r=>l r i))
    {M N:ℝ} (hM:0≤M) (hN:0≤N) (hp:∀ i,second (P i)≤M) (hq:∀ i,second (Q i)≤N)
    {X Y:Law d} (hX:AffineRep μ a b P k X) (hY:AffineRep μ v c Q l Y):
    w2 X Y≤Real.sqrt (∫ r,∑' i,(a r i)^2*w2 (P (k r i)) (Q (l r i))^2 ∂μ)
      +Real.sqrt (∫ r,∑' i,(a r i-v r i)^2*second (Q (l r i)) ∂μ)+L2norm μ (fun r=>b r-c r) :=by
  obtain ⟨jx,hjx,Sx,hSx,hmapX⟩:=hX
  obtain ⟨jy,hjy,Sy,hSy,hmapY⟩:=hY
  have H (i j:ℕ):∃ C:Measure (E d×E d),IsCoupling (P i) (Q j) C ∧ cost C=w2 (P i) (Q j):=wf.optimal d (P i) (Q j)
  choose C hC hcost using H
  let κ:=pairKernel C k l
  obtain ⟨joint,hjoint⟩:=pf.exists_product μ hm κ (pairKernel_ok P Q C hC k l hk hl)
  have pjx:CondProduct μ (kernelOf P k) (Measure.map firstProduct joint):=by
    have H:=pf.project μ κ joint hjoint Prod.fst measurable_fst
    have he:(fun r i=>Measure.map Prod.fst (κ r i))=kernelOf P k:=by funext r i; exact (hC (k r i) (l r i)).2.1
    rwa [he] at H
  have pjy:CondProduct μ (kernelOf Q l) (Measure.map secondProduct joint):=by
    have H:=pf.project μ κ joint hjoint Prod.snd measurable_snd
    have he:(fun r i=>Measure.map Prod.snd (κ r i))=kernelOf Q l:=by funext r i; exact (hC (k r i) (l r i)).2.2
    rwa [he] at H
  have hxmap:Measure.map firstProduct joint=jx:=pf.unique_product μ (kernelOf P k) _ _ pjx hjx
  have hymap:Measure.map secondProduct joint=jy:=pf.unique_product μ (kernelOf Q l) _ _ pjy hjy
  have hLx:L2Limit joint (fun n=>finiteSum a id (range n)∘firstProduct) (Sx∘firstProduct):=pf.pullback_limit joint firstProduct (firstProduct_meas d) _ _ (by rwa [hxmap])
  have hLy:L2Limit joint (fun n=>finiteSum v id (range n)∘secondProduct) (Sy∘secondProduct):=pf.pullback_limit joint secondProduct (secondProduct_meas d) _ _ (by rwa [hymap])
  have hSub:=lf.sub_limit joint _ _ _ _ hLx hLy
  have hdiffOK:=pair_child_diff P Q C hC k l hk hl hM hN hp hq
  have hsndOK:=pair_child_snd P Q C hC k l hk hl hN hq
  have hcoef:=coeff_diff_ok ha hv
  obtain ⟨D,hD,_,hDnorm⟩:=series_exists pf lf hjoint ha hdiffOK
  obtain ⟨G,hG,_,hGnorm⟩:=series_exists pf lf hjoint hcoef hsndOK
  have hSum:=lf.add_limit joint _ _ _ _ hD hG
  have Hfinite:(fun n w=>finiteSum a id (range n) (firstProduct w)-finiteSum v id (range n) (secondProduct w))=
      (fun n w=>finiteSum a (fun x:E d×E d=>x.1-x.2) (range n) w+finiteSum (fun r i=>a r i-v r i) Prod.snd (range n) w):=by
    funext n w; unfold finiteSum firstProduct secondProduct
    rw [←sum_sub_distrib,←sum_add_distrib]; apply sum_congr rfl; intro i hi
    simp only [id_eq,smul_sub,sub_smul]; abel
  change L2Limit joint (fun n w=>finiteSum a id (range n) (firstProduct w)-finiteSum v id (range n) (secondProduct w)) (fun w=>Sx (firstProduct w)-Sy (secondProduct w)) at hSub
  rw [Hfinite] at hSub
  have hAE:=lf.unique joint _ _ _ hSub hSum
  have hroot:Measure.map Prod.fst joint=μ:=hjoint.2.1
  have hB:L2OK joint (fun w=>b w.1):=pf.pullback_ok joint Prod.fst measurable_fst b (by rwa [hroot])
  have hC':L2OK joint (fun w=>c w.1):=pf.pullback_ok joint Prod.fst measurable_fst c (by rwa [hroot])
  let f:=fun w=>Sx (firstProduct w)+b w.1
  let g:=fun w=>Sy (secondProduct w)+c w.1
  have hf:L2OK joint f:=lf.add_ok joint _ _ hLx.1 hB
  have hg:L2OK joint g:=lf.add_ok joint _ _ hLy.1 hC'
  have hfm:Measure.map f joint=X.μ:=by
    rw [hmapX,←hxmap]
    exact pf.map_comp_ae (firstProduct_meas d) (by rw [hxmap]; exact (lf.add_ok jx Sx (fun w=>b w.1) hSx.1 (pf.pullback_ok jx Prod.fst measurable_fst b (by rwa [hjx.2.1]))).1)
  have hgm:Measure.map g joint=Y.μ:=by
    rw [hmapY,←hymap]
    exact pf.map_comp_ae (secondProduct_meas d) (by rw [hymap]; exact (lf.add_ok jy Sy (fun w=>c w.1) hSy.1 (pf.pullback_ok jy Prod.fst measurable_fst c (by rwa [hjy.2.1]))).1)
  have hfg:=lf.law_of joint hjoint.1 f g X Y hf hg hfm hgm
  have hEq: (fun w=>f w-g w)=ᵐ[joint](fun w=>D w+G w+(b w.1-c w.1)):=by
    filter_upwards [hAE] with w hw
    change Sx (firstProduct w)-Sy (secondProduct w)=D w+G w at hw
    unfold f g; rw [←hw]; abel
  have Hbg:L2OK joint (fun w=>b w.1-c w.1):=lf.sub_ok joint _ _ hB hC'
  have hDG:=lf.add_ok joint D G hD.1 hG.1
  rw [lf.congr joint _ _ hEq] at hfg
  have Hbound:=hfg.trans ((lf.triangle joint _ _ hDG Hbg).trans (add_le_add (lf.triangle joint D G hD.1 hG.1) le_rfl))
  have hrootnorm:L2norm joint (fun w=>b w.1-c w.1)=L2norm μ (fun r=>b r-c r):=by
    have H:=pf.pullback_norm joint Prod.fst measurable_fst (fun r=>b r-c r) (by rw [hroot]; exact lf.sub_ok μ b c hb hc)
    rwa [hroot] at H
  have HD (r:RootSpace) (i:ℕ):childMoment κ (fun x:E d×E d=>x.1-x.2) r i=w2 (P (k r i)) (Q (l r i))^2:=by
    have H:=hcost (k r i) (l r i)
    unfold cost at H
    change (∫ x,‖x.1-x.2‖^2 ∂C (k r i) (l r i))=_
    rw [←H,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
  have HG (r:RootSpace) (i:ℕ):childMoment κ Prod.snd r i=second (Q (l r i)):=(coupling_proj_int (hC (k r i) (l r i))).2.2.2.2.2.2.2
  rw [hDnorm,hGnorm,hrootnorm] at Hbound
  simp_rw [scalarTotal,HD,HG] at Hbound
  exact Hbound
end SplitLimit
