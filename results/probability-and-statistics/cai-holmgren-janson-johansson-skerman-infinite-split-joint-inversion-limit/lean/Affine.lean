import Series

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def AffineRep {d:ℕ} (μ:Measure RootSpace) (a:RootSpace→ℕ→ℝ) (b:RootSpace→E d)
    (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ) (Q:Law d):Prop:=
    ∃ joint:Measure (RootSpace×(ℕ→E d)),CondProduct μ (kernelOf P k) joint ∧
      ∃ S,L2Limit joint (fun n=>finiteSum a id (range n)) S ∧ Q.μ=Measure.map (fun w=>S w+b w.1) joint

lemma int_of_L2 {Ω:Type} [MeasurableSpace Ω] {d:ℕ} {μ:Measure Ω} [IsProbabilityMeasure μ] {f:Ω→E d} (hf:L2OK μ f):Integrable f μ:=by
  apply ((integrable_const (1:ℝ)).add hf.2).mono' hf.1.aestronglyMeasurable
  exact Eventually.of_forall (fun w=>by change ‖f w‖≤1+‖f w‖^2; nlinarith [sq_nonneg (‖f w‖-1)])
lemma childOK_id {d:ℕ} (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ) (hk:∀ i,Measurable (fun r=>k r i))
    {M:ℝ} (hM:0≤M) (hbound:∀ n,second (P n)≤M):ChildOK (kernelOf P k) id:=by
  refine ⟨measurable_id,fun r i=>⟨(P (k r i)).int1,(P (k r i)).center⟩,fun r i=>(P (k r i)).int2,?_,⟨M,hM,fun r i=>hbound (k r i)⟩⟩
  intro i; exact (measurable_of_countable (fun n=>second (P n))).comp (hk i)

theorem affine_exists (pf:ProductFacts) (lf:L2Facts) {d:ℕ} {μ:Measure RootSpace} (hm:IsProbabilityMeasure μ)
    {a:RootSpace→ℕ→ℝ} (ha:CoeffOK μ a) {b:RootSpace→E d} (hb:L2OK μ b) (hbmean:(∫ r,b r ∂μ)=0)
    (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ) (hk:∀ i,Measurable (fun r=>k r i))
    {M:ℝ} (hM:0≤M) (hbound:∀ n,second (P n)≤M):∃ Q,AffineRep μ a b P k Q:=by
  obtain ⟨joint,hj⟩:=pf.exists_product μ hm (kernelOf P k) (kernelOf_ok P k hk)
  obtain ⟨S,hS,hSm,_⟩:=series_exists pf lf hj ha (childOK_id P k hk hM hbound)
  haveI:IsProbabilityMeasure joint:=hj.1
  have hB:L2OK joint (fun w=>b w.1):=by
    apply pf.pullback_ok joint Prod.fst measurable_fst b
    rwa [hj.2.1]
  have hb':(∫ w,b w.1 ∂joint)=0:=by
    have H:=pf.pullback_mean joint Prod.fst measurable_fst b (by rwa [hj.2.1]); rwa [hj.2.1,hbmean] at H
  have hSplus:L2OK joint (fun w=>S w+b w.1):=lf.add_ok joint S _ hS.1 hB
  have Hmean:(∫ w,S w+b w.1 ∂joint)=0:=by rw [integral_add (int_of_L2 hS.1) (int_of_L2 hB),hSm,hb',add_zero]
  obtain ⟨Q,hQ⟩:=lf.map_law joint hj.1 _ hSplus Hmean
  exact ⟨Q,joint,hj,S,hS,hQ⟩
lemma affine_unique (pf:ProductFacts) (lf:L2Facts) {d:ℕ} {μ:Measure RootSpace} {a:RootSpace→ℕ→ℝ} {b:RootSpace→E d}
    {P:ℕ→Law d} {k:RootSpace→ℕ→ℕ} {Q R:Law d} (hQ:AffineRep μ a b P k Q) (hR:AffineRep μ a b P k R):Q=R:=by
  obtain ⟨joint,hj,S,hS,hq⟩:=hQ; obtain ⟨joint',hj',S',hS',hr⟩:=hR
  have he:=pf.unique_product μ (kernelOf P k) joint joint' hj hj'; subst joint'
  apply Law.ext; rw [hq,hr]
  apply Measure.map_congr; filter_upwards [lf.unique joint _ S S' hS hS'] with w hw; rw [hw]

lemma coupling_proj_int {d:ℕ} {P Q:Law d} {joint:Measure (E d×E d)} (h:IsCoupling P Q joint):
    Integrable Prod.fst joint ∧ Integrable Prod.snd joint ∧
    (∫ x, x.1 ∂joint)=0 ∧ (∫ x,x.2 ∂joint)=0 ∧
    Integrable (fun x=>‖x.1‖^2) joint ∧ Integrable (fun x=>‖x.2‖^2) joint ∧
    (∫ x,‖x.1‖^2 ∂joint)=second P ∧ (∫ x,‖x.2‖^2 ∂joint)=second Q:=by
  have Hf:Measure.map Prod.fst joint=P.μ:=h.2.1
  have Hg:Measure.map Prod.snd joint=Q.μ:=h.2.2
  have hf1:Integrable Prod.fst joint:=by
    have H:Integrable (fun x:E d=>x) (Measure.map Prod.fst joint):=by rw [Hf]; exact P.int1
    exact H.comp_measurable measurable_fst
  have hg1:Integrable Prod.snd joint:=by
    have H:Integrable (fun x:E d=>x) (Measure.map Prod.snd joint):=by rw [Hg]; exact Q.int1
    exact H.comp_measurable measurable_snd
  have hf2:Integrable (fun x=>‖x.1‖^2) joint:=by
    have H:Integrable (fun x:E d=>‖x‖^2) (Measure.map Prod.fst joint):=by rw [Hf]; exact P.int2
    exact H.comp_measurable measurable_fst
  have hg2:Integrable (fun x=>‖x.2‖^2) joint:=by
    have H:Integrable (fun x:E d=>‖x‖^2) (Measure.map Prod.snd joint):=by rw [Hg]; exact Q.int2
    exact H.comp_measurable measurable_snd
  refine ⟨hf1,hg1,?_,?_,hf2,hg2,?_,?_⟩
  · rw [←integral_map (f:=fun x:E d=>x) (φ:=Prod.fst) measurable_fst.aemeasurable (by rw [Hf]; exact P.int1.aestronglyMeasurable),Hf,P.center]
  · rw [←integral_map (f:=fun x:E d=>x) (φ:=Prod.snd) measurable_snd.aemeasurable (by rw [Hg]; exact Q.int1.aestronglyMeasurable),Hg,Q.center]
  · unfold second; rw [←integral_map (f:=fun x:E d=>‖x‖^2) (φ:=Prod.fst) measurable_fst.aemeasurable (by rw [Hf]; exact P.int2.aestronglyMeasurable),Hf]
  · unfold second; rw [←integral_map (f:=fun x:E d=>‖x‖^2) (φ:=Prod.snd) measurable_snd.aemeasurable (by rw [Hg]; exact Q.int2.aestronglyMeasurable),Hg]
lemma coupling_diff_bound {d:ℕ} {P Q:Law d} {joint:Measure (E d×E d)} (h:IsCoupling P Q joint):
    Integrable (fun x=>x.1-x.2) joint ∧ (∫ x,x.1-x.2 ∂joint)=0 ∧
    Integrable (fun x=>‖x.1-x.2‖^2) joint ∧ (∫ x,‖x.1-x.2‖^2 ∂joint)≤2*(second P+second Q):=by
  obtain ⟨hf,hg,hfm,hgm,hfs,hgs,hfsm,hgsm⟩:=coupling_proj_int h
  have HB (x:E d×E d):‖x.1-x.2‖^2≤2*(‖x.1‖^2+‖x.2‖^2):=by
    have H0:=norm_sub_le x.1 x.2
    nlinarith [sq_nonneg (‖x.1‖-‖x.2‖),pow_le_pow_left₀ (norm_nonneg _) H0 2]
  have hi:Integrable (fun x=>‖x.1-x.2‖^2) joint:=by
    apply ((hfs.add hgs).const_mul 2).mono' (by fun_prop)
    exact Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact HB x)
  refine ⟨hf.sub hg,by rw [integral_sub hf hg,hfm,hgm,sub_self],hi,?_⟩
  refine (integral_mono hi ((hfs.add hgs).const_mul 2) HB).trans_eq ?_
  rw [integral_const_mul,integral_add' hfs hgs,hfsm,hgsm]

def pairKernel {d:ℕ} (coupling:ℕ→ℕ→Measure (E d×E d)) (k l:RootSpace→ℕ→ℕ):RootSpace→ℕ→Measure (E d×E d):=fun r i=>coupling (k r i) (l r i)
lemma pairKernel_ok {d:ℕ} (P Q:ℕ→Law d) (coupling:ℕ→ℕ→Measure (E d×E d)) (h:∀ i j,IsCoupling (P i) (Q j) (coupling i j)) (k l:RootSpace→ℕ→ℕ)
    (hk:∀ i,Measurable (fun r=>k r i)) (hl:∀ i,Measurable (fun r=>l r i)):KernelOK (pairKernel coupling k l):=by
  refine ⟨fun r i=>(h _ _).1,?_⟩
  intro i B hB; exact (measurable_of_countable (fun p:ℕ×ℕ=>coupling p.1 p.2 B)).comp ((hk i).prodMk (hl i))
lemma pair_child_diff {d:ℕ} (P Q:ℕ→Law d) (coupling:ℕ→ℕ→Measure (E d×E d)) (h:∀ i j,IsCoupling (P i) (Q j) (coupling i j)) (k l:RootSpace→ℕ→ℕ)
    (hk:∀ i,Measurable (fun r=>k r i)) (hl:∀ i,Measurable (fun r=>l r i)) {M N:ℝ} (hM:0≤M) (hN:0≤N) (hp:∀ i,second (P i)≤M) (hq:∀ i,second (Q i)≤N):
    ChildOK (pairKernel coupling k l) (fun x=>x.1-x.2):=by
  refine ⟨measurable_fst.sub measurable_snd,fun r i=>⟨(coupling_diff_bound (h _ _)).1,(coupling_diff_bound (h _ _)).2.1⟩,
    fun r i=>(coupling_diff_bound (h _ _)).2.2.1,?_,⟨2*(M+N),by positivity,?_⟩⟩
  · intro i; exact (measurable_of_countable (fun p:ℕ×ℕ=>∫ x,‖x.1-x.2‖^2 ∂coupling p.1 p.2)).comp ((hk i).prodMk (hl i))
  · intro r i; exact (coupling_diff_bound (h _ _)).2.2.2.trans (by linarith [hp (k r i),hq (l r i)])
lemma pair_child_snd {d:ℕ} (P Q:ℕ→Law d) (coupling:ℕ→ℕ→Measure (E d×E d)) (h:∀ i j,IsCoupling (P i) (Q j) (coupling i j)) (k l:RootSpace→ℕ→ℕ)
    (hk:∀ i,Measurable (fun r=>k r i)) (hl:∀ i,Measurable (fun r=>l r i)) {N:ℝ} (hN:0≤N) (hq:∀ i,second (Q i)≤N):
    ChildOK (pairKernel coupling k l) Prod.snd:=by
  refine ⟨measurable_snd,fun r i=>⟨(coupling_proj_int (h _ _)).2.1,(coupling_proj_int (h _ _)).2.2.2.1⟩,
    fun r i=>(coupling_proj_int (h _ _)).2.2.2.2.2.1,?_,⟨N,hN,?_⟩⟩
  · intro i; have HE:(fun r=>childMoment (pairKernel coupling k l) Prod.snd r i)=(fun r=>second (Q (l r i))):=funext (fun r=>(coupling_proj_int (h _ _)).2.2.2.2.2.2.2)
    rw [HE]; exact (measurable_of_countable (fun n=>second (Q n))).comp (hl i)
  · intro r i; exact ((coupling_proj_int (h _ _)).2.2.2.2.2.2.2).le.trans (hq (l r i))
end SplitLimit
