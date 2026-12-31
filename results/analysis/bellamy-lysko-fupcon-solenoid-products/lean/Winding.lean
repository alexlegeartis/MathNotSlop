import Components

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def intVec {I:Type*}(z:I→ℤ):Euclid I:=fun i=>(z i:ℝ)
lemma intVec_add {I:Type*}(z w:I→ℤ):intVec (z+w)=intVec z+intVec w:=by funext i; simp [intVec]
lemma intVec_neg {I:Type*}(z:I→ℤ):intVec (-z)= -intVec z:=by funext i; simp [intVec]
lemma intVec_zero {I:Type*}:intVec (0:I→ℤ)=0:=by funext i; simp [intVec]

lemma qBase_int_zero {I:Type*}(z:I→ℤ):qBase I (intVec z)=0:=by
  funext i
  rw [qBase_apply]
  change ((z i:ℝ):T)=0
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z i,by simp⟩

/-- Integer translations preserving an open lift component. -/
def stabilizer {I:Type*}(E:Set (Euclid I)):AddSubgroup (I→ℤ) where
  carrier:={z | ∀ t:Euclid I, t∈E ↔ t+intVec z∈E}
  zero_mem':=by intro t;rw [intVec_zero,add_zero]
  add_mem':=by
    intro a b ha hb t
    rw [intVec_add,←add_assoc]
    exact (ha t).trans (hb (t+intVec a))
  neg_mem':=by
    intro a ha t
    rw [intVec_neg]
    have h:=ha (t-intVec a)
    simpa [sub_eq_add_neg,add_assoc] using h.symm

lemma stabilized_translate {I:Type*}{E:Set (Euclid I)}{z:I→ℤ}
    (hz:z∈stabilizer E){t:Euclid I}(ht:t∈E):t+intVec z∈E:=(hz t).mp ht

lemma stab_of_two_lifts {I:Type*}[Finite I] {U:Set (Torus I)}{x:Euclid I}
    (hx:x∈(qBase I)⁻¹'U)
    {t u:Euclid I} (ht:t∈connectedComponentIn ((qBase I)⁻¹'U) x)
    (hu:u∈connectedComponentIn ((qBase I)⁻¹'U) x){z:I→ℤ}(he:t=u+intVec z):
    z∈stabilizer (connectedComponentIn ((qBase I)⁻¹'U) x):=by
  have H:=translate_component (qBase I) U (qBase_int_zero z)
    (connectedComponentIn_subset _ _ hu)
  rw [←he,←connectedComponentIn_eq hu,←connectedComponentIn_eq ht] at H
  intro v
  constructor
  · intro hv
    have hh:=mem_image_of_mem (Homeomorph.addRight (intVec z)) hv
    rw [H] at hh
    exact hh
  · intro hv
    have hv':(Homeomorph.addRight (intVec z)) v∈
        (Homeomorph.addRight (intVec z)) '' connectedComponentIn ((qBase I)⁻¹'U) x:=by rw [H];exact hv
    obtain ⟨w,hw,hwe⟩:=hv'
    rwa [(Homeomorph.addRight (intVec z)).injective hwe] at hw

def liftAt {I:Type*}(E:Set (Euclid I))(i:I)(v:Torus I):ℝ:=by
  classical
  exact if h:∃ t∈E,qBase I t=v then (Classical.choose h) i else 0

lemma liftAt_correct {I:Type*}[Finite I]{U:Set (Torus I)}{x:Euclid I}
    (hx:x∈(qBase I)⁻¹'U)(i:I)
    (hzero:∀ h∈stabilizer (connectedComponentIn ((qBase I)⁻¹'U) x),h i=0)
    {t:Euclid I}(ht:t∈connectedComponentIn ((qBase I)⁻¹'U) x):
    liftAt (connectedComponentIn ((qBase I)⁻¹'U) x) i (qBase I t)=t i:=by
  classical
  let E:=connectedComponentIn ((qBase I)⁻¹'U) x
  have hh:∃ s∈E,qBase I s=qBase I t:=⟨t,ht,rfl⟩
  rw [liftAt,dif_pos hh]
  let u:=Classical.choose hh
  have hu:u∈E ∧ qBase I u=qBase I t:=Classical.choose_spec hh
  obtain ⟨z,hz⟩:=(qScale_eq_iff (fun _=>1) (fun _=>Nat.one_pos) u t).mp hu.2
  have he:u=t+intVec z:=by funext j;have H:=hz j;simp [intVec] at H ⊢;linarith
  have hstab:=stab_of_two_lifts hx hu.1 ht he
  have hi:=hzero z hstab
  change u i=t i
  rw [he]
  simp [intVec,hi]

lemma liftAt_cont {I:Type*}[Finite I]{U:Set (Torus I)}(hU:IsOpen U)(hUc:IsConnected U)
    {x:Euclid I}(hx:x∈(qBase I)⁻¹'U)(i:I)
    (hzero:∀ h∈stabilizer (connectedComponentIn ((qBase I)⁻¹'U) x),h i=0):
    ContinuousOn (liftAt (connectedComponentIn ((qBase I)⁻¹'U) x) i) U:=by
  let E:=connectedComponentIn ((qBase I)⁻¹'U) x
  have hEU:qBase I '' E=U:=by
    rw [show E=connectedComponentIn ((qBase I)⁻¹'U) x from rfl,
      image_component_eq (qBase I) (qBase_cont I) (qBase_open I) (qBase_surj I) hU hx]
    exact hUc.isPreconnected.connectedComponentIn hx
  have hEo:IsOpen E:=(hU.preimage (qBase_cont I)).connectedComponentIn
  rw [continuousOn_iff_continuous_restrict]
  rw [continuous_def]
  intro V hV
  let W:=qBase I '' (E∩(fun t:Euclid I=>t i)⁻¹' V)
  have hW:IsOpen W:=(qBase_open I) _ (hEo.inter (hV.preimage (continuous_apply i)))
  have he:(fun y:U=>liftAt E i y.val) ⁻¹' V=Subtype.val ⁻¹' W:=by
    ext y
    constructor
    · intro hy
      obtain ⟨t,ht,hte⟩: (y.val∈qBase I '' E) := by rw [hEU];exact y.property
      refine ⟨t,⟨ht,?_⟩,hte⟩
      change t i∈V
      change liftAt E i y.val ∈ V at hy
      rw [←hte,liftAt_correct hx i hzero ht] at hy
      exact hy
    · rintro ⟨t,ht,hte⟩
      change liftAt E i y.val∈V
      rw [←hte,liftAt_correct hx i hzero ht.1]
      exact ht.2
  change IsOpen ((fun y:U=>liftAt E i y.val) ⁻¹' V)
  rw [he]
  exact hW.preimage continuous_subtype_val

lemma liftAt_is_lift {I:Type*}[Finite I]{U:Set (Torus I)}(hU:IsOpen U)(hUc:IsConnected U)
    {x:Euclid I}(hx:x∈(qBase I)⁻¹'U)(i:I)
    (hzero:∀ h∈stabilizer (connectedComponentIn ((qBase I)⁻¹'U) x),h i=0)
    {z:Torus I}(hz:z∈U):
    ((liftAt (connectedComponentIn ((qBase I)⁻¹'U) x) i z:ℝ):T)=z i:=by
  let E:=connectedComponentIn ((qBase I)⁻¹'U) x
  have hEU:qBase I '' E=U:=by
    rw [show E=connectedComponentIn ((qBase I)⁻¹'U) x from rfl,
      image_component_eq (qBase I) (qBase_cont I) (qBase_open I) (qBase_surj I) hU hx]
    exact hUc.isPreconnected.connectedComponentIn hx
  obtain ⟨t,ht,rfl⟩:z∈qBase I '' E:=by rw [hEU];exact hz
  rw [liftAt_correct hx i hzero ht,qBase_apply]

/-- Every factor has nonzero integer winding in the lift stabilizer.
Otherwise it admits a bounded real coordinate lift on a full-projection
compact connected set, contrary to the injective real flow. -/
theorem full_winding {I:Type*}[Finite I](D:I→Denoms)(hD:∀ i,Unbounded (D i))
    {M:Set (Xprod D)}(hMc:IsCompact M)(hM:IsConnected M)
    (hfull:∀ i,Function.eval i '' M=univ)(N:ℕ)
    {U:Set (Torus I)}(hU:IsOpen U)(hUc:IsConnected U)(hMU:M⊆stage D N ⁻¹' U)
    {x:Euclid I}(hx:x∈(qBase I)⁻¹'U)(i:I):
    ∃ h∈stabilizer (connectedComponentIn ((qBase I)⁻¹'U) x),h i≠0:=by
  classical
  by_contra! hzero
  let E:=connectedComponentIn ((qBase I)⁻¹'U) x
  let u:Xprod D→ℝ:=fun y=>liftAt E i (stage D N y)
  have hu:ContinuousOn u M:=(liftAt_cont hU hUc hx i hzero).comp (stage_cont D N).continuousOn hMU
  let f:Xprod D→Sol (D i):=fun y=>y i-flowN (D i) N (u y)
  have hf:ContinuousOn f M:=(continuous_apply i).continuousOn.sub ((flowN_cont (D i) N).continuousOn.comp hu (fun _ _=>mem_univ _))
  have hk:∀ y∈M,coord N (f y)=0:=by
    intro y hy
    change coord N (y i-flowN (D i) N (u y))=0
    rw [coord_sub,flowN_coord]
    have hl:=liftAt_is_lift hU hUc hx i hzero (hMU hy)
    change ((u y:ℝ):T)=coord N (y i) at hl
    rw [hl,sub_self]
  have hconst:=kernel_subsingleton_at N (hM.isPreconnected.image _ hf) (by rintro _ ⟨y,hy,rfl⟩;exact hk y hy)
  obtain ⟨y0,hy0⟩:=hM.nonempty
  let z:=f y0
  have hbound:BddAbove (u '' M):=(hMc.image_of_continuousOn hu).bddAbove
  obtain ⟨B,hB⟩:=hbound
  let t:=B+1
  have htarget:z+flowN (D i) N t∈Function.eval i '' M:=by rw [hfull];trivial
  obtain ⟨y,hy,hyi⟩:=htarget
  have he:f y=z:=hconst ⟨y,hy,rfl⟩ ⟨y0,hy0,rfl⟩
  change y i-flowN (D i) N (u y)=z at he
  change y i=z+flowN (D i) N t at hyi
  rw [hyi] at he
  have hflow:flowN (D i) N t=flowN (D i) N (u y):=by
    apply sub_eq_zero.mp
    calc
      _=z+flowN (D i) N t-flowN (D i) N (u y)-z:=by abel
      _=0:=by rw [he,sub_self]
  have ht:=flowN_injective (D i) (hD i) N hflow
  have hb:=hB (mem_image_of_mem u hy)
  dsimp [t] at ht
  linarith

#print axioms full_winding
end Solenoid
