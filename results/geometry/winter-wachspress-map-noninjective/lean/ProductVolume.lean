import ProductCone

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

def sumB (t:ℝ):ℝ:=|bj t true|+|bj t false|
def beta (t:ℝ)(j:Bool):ℝ:=|bj t j|/sumB t

lemma sumB_pos {t:ℝ}(ht:t∈Ioo (-1) 1):0<sumB t:=by
  have ht1:=abs_pos.mpr (bj_ne_zero ht true)
  have ht2:=abs_pos.mpr (bj_ne_zero ht false)
  unfold sumB
  positivity

lemma beta_true {t:ℝ}(ht:t∈Ioo (-1) 1):beta t true=(1+t)/2:=by
  have hp:0<1-t:=by linarith [ht.2]
  have hn: -1-t<0:=by linarith [ht.1]
  have h1:0<1/(1-t):=one_div_pos.mpr hp
  have h2:1/(-1-t)<0:=one_div_neg.mpr hn
  change |1/(1-t)|/(|1/(1-t)|+|1/(-1-t)|)=(1+t)/2
  rw [abs_of_pos h1,abs_of_neg h2]
  have hden:1/(1-t)+ -(1/(-1-t))≠0:=by linarith
  field_simp [hp.ne',hn.ne,hden]
  ring

lemma beta_false {t:ℝ}(ht:t∈Ioo (-1) 1):beta t false=(1-t)/2:=by
  have hp:0<1-t:=by linarith [ht.2]
  have hn: -1-t<0:=by linarith [ht.1]
  have h1:0<1/(1-t):=one_div_pos.mpr hp
  have h2:1/(-1-t)<0:=one_div_neg.mpr hn
  change |1/(-1-t)|/(|1/(1-t)|+|1/(-1-t)|)=(1-t)/2
  rw [abs_of_pos h1,abs_of_neg h2]
  have hden:1/(1-t)+ -(1/(-1-t))≠0:=by linarith
  field_simp [hp.ne',hn.ne,hden]
  ring

lemma beta_sum {t:ℝ}(ht:t∈Ioo (-1) 1):beta t true+beta t false=1:=by
  rw [beta_true ht,beta_false ht];ring

section Generic
variable {E I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E]

def volE {F:Type*}[MeasureSpace F](A:Set F):ℝ:=(volume A).toReal

/-- Standard multidimensional pyramid volume formula on E×ℝ,
where E has Lebesgue (additive Haar) volume and real dimension d.
External exact premise, independent of any polytope or coordinate
system. The base is arbitrary measurable and height arbitrary.
This is the Fubini formula with scalar-dilation factor r^d. -/
def PyramidProductLaw (E:Type*)[NormedAddCommGroup E][NormedSpace ℝ E]
    [MeasureSpace E](d:ℕ):Prop:=
  ∀ (B:Set E)(h:ℝ),MeasurableSet B→
    volE (pyramidOver B h)=|h|/((d:ℝ)+1)*volE B

lemma dom_closed (a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(i:I):IsClosed (DomCone a i):=by
  have he:DomCone a i=({u:E | 0≤a i u}∩({u:E | a i u≤1}∩⋂ j:I,{u:E | a j u≤a i u})):=by
    ext u;simp [DomCone]
  rw [he]
  exact (isClosed_le continuous_const (hcont i)).inter
    ((isClosed_le (hcont i) continuous_const).inter
      (isClosed_iInter (fun j=>isClosed_le (hcont j) (hcont i))))

lemma evalCone_measurable (a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))
    (good:GoodEval a)(i:I)(hf:(EvalFacet a i).Nonempty):MeasurableSet (EvalCone a i):=by
  rw [evalCone_eq_domCone good hf]
  exact (dom_closed a hcont i).measurableSet

def ew (a:I→E→ₗ[ℝ]ℝ)(i:I):ℝ:=volE (EvalCone a i)
def etotal [Fintype I](a:I→E→ₗ[ℝ]ℝ):ℝ:=∑ i:I,ew a i
def ecoeff [Fintype I](a:I→E→ₗ[ℝ]ℝ)(i:I):ℝ:=ew a i/etotal a
def eMap [Fintype I](a:I→E→ₗ[ℝ]ℝ)(v:I→E):E:=∑ i:I,ecoeff a i•v i
def vprod (v:I→E)(ij:I×Bool):E×ℝ:=(v ij.1,sgn ij.2)

lemma coeff_sum [Fintype I](a:I→E→ₗ[ℝ]ℝ)(ha:etotal a≠0):∑ i:I,ecoeff a i=1:=by
  unfold ecoeff
  rw [←Finset.sum_div]
  exact div_self ha

lemma prod_cont (a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(t:ℝ)(ij:I×Bool):
    Continuous (prodEval a t ij):=
  ((hcont ij.1).comp continuous_fst).add (continuous_const.mul continuous_snd)

theorem weight_product (a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(good:GoodEval a)
    [Nonempty I] {d:ℕ}(pyr:PyramidProductLaw E d){t:ℝ}(ht:t∈Ioo (-1) 1)
    (i:I)(j:Bool)(hf:(EvalFacet a i).Nonempty):
    ew (prodEval a t) (i,j)=|bj t j|/((d:ℝ)+1)*ew a i:=by
  unfold ew
  rw [prod_eval_pyramid a good ht i j hf]
  exact pyr _ _ (evalCone_measurable a hcont good i hf)

theorem total_product [Fintype I][Nonempty I](a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(good:GoodEval a)
    {d:ℕ}(pyr:PyramidProductLaw E d){t:ℝ}(ht:t∈Ioo (-1) 1)
    (hf:∀ i,(EvalFacet a i).Nonempty):
    etotal (prodEval a t)=sumB t/((d:ℝ)+1)*etotal a:=by
  unfold etotal
  rw [Fintype.sum_prod_type]
  simp_rw [weight_product a hcont good pyr ht _ _ (hf _)]
  calc
    _=∑ i:I, (sumB t/((d:ℝ)+1))*ew a i:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool,sumB]
      ring
    _=_:=by rw [Finset.mul_sum]

theorem product_total_pos [Fintype I][Nonempty I](a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(good:GoodEval a)
    {d:ℕ}(pyr:PyramidProductLaw E d){t:ℝ}(ht:t∈Ioo (-1) 1)
    (hf:∀ i,(EvalFacet a i).Nonempty)(ha:0<etotal a):
    0<etotal (prodEval a t):=by
  rw [total_product a hcont good pyr ht hf]
  have hB:=sumB_pos ht
  positivity

theorem product_coeff [Fintype I][Nonempty I](a:I→E→ₗ[ℝ]ℝ)(hcont:∀ i,Continuous (a i))(good:GoodEval a)
    {d:ℕ}(pyr:PyramidProductLaw E d){t:ℝ}(ht:t∈Ioo (-1) 1)
    (hf:∀ i,(EvalFacet a i).Nonempty)(ha:0<etotal a)(i:I)(j:Bool):
    ecoeff (prodEval a t) (i,j)=ecoeff a i*beta t j:=by
  unfold ecoeff beta
  rw [weight_product a hcont good pyr ht i j (hf i),total_product a hcont good pyr ht hf]
  have hd:((d:ℝ)+1)≠0:=by positivity
  field_simp [hd,ha.ne',(sumB_pos ht).ne']

/-- Entire interval-product map, with arbitrary finite label set and
arbitrary t in int[-1,1]. It is a checked consequence of the actual
dual cone geometry and exactly the classical pyramid-volume formula. -/
theorem product_map [Fintype I][Nonempty I](a:I→E→ₗ[ℝ]ℝ)(v:I→E)
    (hcont:∀ i,Continuous (a i))(good:GoodEval a)
    {d:ℕ}(pyr:PyramidProductLaw E d){t:ℝ}(ht:t∈Ioo (-1) 1)
    (hf:∀ i,(EvalFacet a i).Nonempty)(ha:0<etotal a):
    eMap (prodEval a t) (vprod v)=(eMap a v,t):=by
  have hw:=product_coeff a hcont good pyr ht hf ha
  have hb:=beta_sum ht
  have hc:=coeff_sum a ha.ne'
  apply Prod.ext
  · unfold eMap vprod
    simp only [Prod.fst_sum,Prod.smul_mk,Prod.fst,Fintype.sum_prod_type]
    simp_rw [hw]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,←add_smul,←mul_add,hb,mul_one]
  · unfold eMap vprod
    simp only [Prod.snd_sum,Prod.smul_mk,Prod.snd,Fintype.sum_prod_type,smul_eq_mul]
    simp_rw [hw]
    calc
      _=∑ i:I,ecoeff a i*t:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool,beta_true ht,beta_false ht,sgn_true,sgn_false]
        ring
      _=t:=by rw [←Finset.sum_mul,hc,one_mul]

end Generic

#print axioms weight_product
#print axioms product_coeff
#print axioms product_map
end WinterW
