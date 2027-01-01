import Normal
import Law
import Bary
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
namespace RV
noncomputable section

def oneScaled (l:ℝ) (p:ℝ×R1):R1 := RM.smul (fac l p.1) (cut1 p.2)
def twoScaled (l:ℝ) (p:ℝ×R2):R2 := RM.smul (fac2 l p.1) (cut2 p.2)
lemma oneScaled_meas (l:ℝ):Measurable (oneScaled l) :=
  RM.scale_meas.comp ((fac_meas l).comp measurable_fst |>.prodMk (cut1_meas.comp measurable_snd))
lemma twoScaled_meas (l:ℝ):Measurable (twoScaled l) :=
  RM.scale_meas.comp ((fac2_meas l).comp measurable_fst |>.prodMk (cut2_meas.comp measurable_snd))

/-- The known one-dimensional marginal law, indexed by variance parameter
v=alpha^2, with actual-measure rather than one-mass scaling. -/
structure OneLaw (v:ℝ) where
  law : Measure R1
  prob : IsProbabilityMeasure law
  mean : bary law (fun μ:R1=>(μ:Measure ℝ))=volume
  full : ∀ᵐ (μ:R1) ∂law, Full (μ:Measure ℝ)
  station : ∀ a:ℝ, law.map (RM.push (shift1 a))=law
  scaling : ∀ l:ℝ, (hl:0<l) → l<1 →
    law.map (zoom1 l hl.ne')=( (nu v (logt l)).prod law).map (oneScaled l)

instance {v:ℝ} (L:OneLaw v):IsProbabilityMeasure L.law := L.prob

/-- The previously established Bacry–Muzy/Kahane one-dimensional cone chaos
in the L² range. The full support and singularity are classical properties.
No multidimensional conclusion is an input. -/
def GMCInput : Prop := ∀ v:ℝ,0<v→v<1→
    ∃ L:OneLaw v, ∀ᵐ (μ:R1) ∂L.law, Carried (μ:Measure ℝ)

/-- Haar probability on the actual orthogonal group parameter space. -/
structure HaarLaw where
  law : Measure O
  prob : IsProbabilityMeasure law
  left : ∀ q:O, law.map (compO q)=law
instance (H:HaarLaw):IsProbabilityMeasure H.law := H.prob

/-- Zero parameter is exactly Lebesgue measure, checked rather than assumed. -/
def lebLaw [MeasurableSingletonClass R1] : OneLaw 0 where
  law := Measure.dirac vol1
  prob := inferInstance
  mean := by
    ext s hs
    rw [bary_apply _ RM.coe_meas hs]
    have hm:Measurable (fun μ:R1=>(μ:Measure ℝ) s):=(Measure.measurable_coe hs).comp RM.coe_meas
    rw [lintegral_dirac' _ hm]
    rfl
  full := by
    rw [ae_dirac_eq]
    change Full (vol1:Measure ℝ)
    intro a b hab
    change 0<(volume:Measure ℝ) (Ioo a b)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  station a := by
    rw [Measure.map_dirac' (RM.push_meas _) _,shift_vol]
  scaling l hl _ := by
    rw [Measure.map_dirac' (zoom1_meas l hl.ne') _,nu_zero_parameter,Measure.dirac_prod_dirac,
      Measure.map_dirac' (oneScaled_meas _) _]
    congr 1
    rw [zoom_vol l hl,oneScaled,fac_zero]

def mixFun (x:O×(R1×R1)):R2 := make x.2 x.1
def locFun (x:O×(R1×R1)):R2 := makeLocal x.2 x.1
lemma mixFun_meas : Measurable mixFun := make_meas.comp measurable_swap
lemma locFun_meas : Measurable locFun := cut2_meas.comp mixFun_meas

def mixed (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) : Measure R2 :=
    (H.law.prod (P.law.prod Q.law)).map mixFun

instance (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) :
    IsProbabilityMeasure (mixed H P Q) := Measure.isProbabilityMeasure_map mixFun_meas.aemeasurable

lemma zoom_mixed1 (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w)
    (l:ℝ) (hl:0<l) :
    (mixed H P Q).map (zoom2 l hl.ne') =
      (H.law.prod ((P.law.map (zoom1 l hl.ne')).prod (Q.law.map (zoom1 l hl.ne')))).map locFun := by
  let f : R1×R1→R1×R1 := Prod.map (zoom1 l hl.ne') (zoom1 l hl.ne')
  have hf:Measurable f := (zoom1_meas _ _).prodMap (zoom1_meas _ _)
  have he: (P.law.prod Q.law).map f =
      (P.law.map (zoom1 l hl.ne')).prod (Q.law.map (zoom1 l hl.ne')) :=
    Law.pair _ _ (zoom1_meas _ _) (zoom1_meas _ _)
  rw [←he,← Measure.map_id (μ:=H.law),←Law.pair _ _ measurable_id hf]
  rw [mixed,Measure.map_map (zoom2_meas _ _) mixFun_meas,
    Measure.map_map locFun_meas (measurable_id.prodMap hf)]
  congr 1
  funext x
  exact zoom_make l hl.ne' x.2 x.1

/-- Move the first independent coordinate past the next one. -/
lemma move_first {A B C:Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a:Measure A) (b:Measure B) (c:Measure C) [SFinite a] [SFinite b] [SFinite c] :
    (a.prod (b.prod c)).map (fun x:A×(B×C)=>(x.2.1,(x.1,x.2.2)))=b.prod (a.prod c) := by
  calc
    _ = (((a.prod (b.prod c)).map (fun x:A×(B×C)=>((x.1,x.2.1),x.2.2))).map
          (Prod.map Prod.swap id : (A×B)×C→(B×A)×C)).map
            (fun x:(B×A)×C=>(x.1.1,x.1.2,x.2)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [Law.unassoc,Law.pair _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id,Law.assoc]


end
end RV
