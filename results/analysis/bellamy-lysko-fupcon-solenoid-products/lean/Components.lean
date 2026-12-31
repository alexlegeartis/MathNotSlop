import Stages
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.PathConnected

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

section Generic
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalAddGroup G] [LocallyConnectedSpace G]

lemma translated_preimage (q:G→+H)(U:Set H){k:G}(hk:q k=0):
    (Homeomorph.addRight k) '' (q ⁻¹' U)=q ⁻¹' U:=by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change q (z+k)∈U
    rw [map_add,hk,add_zero]
    exact hz
  · intro hx
    refine ⟨x-k,?_,by change x-k+k=x;abel⟩
    change q (x-k)∈U
    rw [map_sub,hk,sub_zero]
    exact hx

lemma translate_component (q:G→+H)(U:Set H){k x:G}(hk:q k=0)(hx:x∈q⁻¹'U):
    (Homeomorph.addRight k) '' connectedComponentIn (q⁻¹'U) x=
      connectedComponentIn (q⁻¹'U) (x+k):=by
  rw [(Homeomorph.addRight k).image_connectedComponentIn hx,translated_preimage q U hk]
  rfl

/-- Two lift components over a common set have identical images
whenever those images intersect: translate by a kernel element. -/
lemma overlapping_images (q:G→+H)(U:Set H){x y:G}(hx:x∈q⁻¹'U)(hy:y∈q⁻¹'U)
    (hi:(q '' connectedComponentIn (q⁻¹'U) x∩q '' connectedComponentIn (q⁻¹'U) y).Nonempty):
    q '' connectedComponentIn (q⁻¹'U) x=q '' connectedComponentIn (q⁻¹'U) y:=by
  obtain ⟨v,⟨a,ha,hae⟩,⟨b,hb,hbe⟩⟩:=hi
  let k:=b-a
  have hk:q k=0:=by change q (b-a)=0; rw [map_sub,hbe,hae,sub_self]
  have haz:=connectedComponentIn_eq ha
  have hbz:=connectedComponentIn_eq hb
  have H:=translate_component q U hk (connectedComponentIn_subset _ _ ha)
  have he:a+k=b:=by dsimp [k];abel
  rw [he] at H
  rw [haz,hbz,←H,image_image]
  congr 1
  funext z
  change q z=q (z+k)
  rw [map_add,hk,add_zero]

/-- Images of lift components of an open set are exactly the connected
components downstairs. This elementary proof uses open translations,
not any presumed result about solenoids. -/
theorem image_component_eq (q:G→+H)(hc:Continuous q)(ho:IsOpenMap q)
    (hs:Surjective q){U:Set H}(hU:IsOpen U){x:G}(hx:x∈q⁻¹'U):
    q '' connectedComponentIn (q⁻¹'U) x=connectedComponentIn U (q x):=by
  let E:=connectedComponentIn (q⁻¹'U) x
  let A:=q '' E
  have ha:IsOpen A:=ho _ ((hU.preimage hc).connectedComponentIn)
  have hAx:q x∈A:=⟨x,mem_connectedComponentIn hx,rfl⟩
  have haU:A⊆U:=by rintro _ ⟨z,hz,rfl⟩;exact connectedComponentIn_subset (q⁻¹'U) x hz
  have haC:A⊆connectedComponentIn U (q x):=
    (isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn hAx haU
  have hother:IsOpen (U\A):=by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    obtain ⟨y,rfl⟩:=hs v
    have hy:y∈q⁻¹'U:=hv.1
    let B:=q '' connectedComponentIn (q⁻¹'U) y
    have hBo:IsOpen B:=ho _ ((hU.preimage hc).connectedComponentIn)
    have hBv:q y∈B:=⟨y,mem_connectedComponentIn hy,rfl⟩
    have hsub:B⊆U\A:=by
      intro z hz
      refine ⟨?_,?_⟩
      · obtain ⟨w,hw,rfl⟩:=hz
        exact connectedComponentIn_subset (q⁻¹'U) y hw
      · intro hzA
        have hAB:=overlapping_images q U hx hy ⟨z,hzA,hz⟩
        apply hv.2
        change q y ∈ q '' connectedComponentIn (q⁻¹'U) x
        rw [hAB]
        exact hBv
    exact Filter.mem_of_superset (hBo.mem_nhds hBv) hsub
  have hcover:connectedComponentIn U (q x)⊆A∪(U\A):=by
    intro z hz
    have hzu:=connectedComponentIn_subset U (q x) hz
    by_cases h:z∈A
    · exact Or.inl h
    · exact Or.inr ⟨hzu,h⟩
  have hh : (connectedComponentIn U (q x)∩A).Nonempty :=
    ⟨q x,mem_connectedComponentIn hx,hAx⟩
  have hca : connectedComponentIn U (q x)⊆A :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union ha hother
      disjoint_sdiff_right hcover hh

  exact haC.antisymm hca

end Generic

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- Coordinatewise integer-lattice quotient of Euclidean space.
Parameter a_i=1 is the usual torus, other positive a_i give its covers. -/
def qScale {I:Type*}(a:I→ℕ):Euclid I →+ Torus I where
  toFun t i:=((t i/a i:ℝ):T)
  map_zero':=by funext i; simp
  map_add' t u:=by funext i; change (((t i+u i)/a i:ℝ):T)=((t i/a i:ℝ):T)+((u i/a i:ℝ):T);rw [add_div,AddCircle.coe_add]

def qBase (I:Type*):Euclid I→+Torus I:=qScale (fun _=>1)
lemma qBase_apply {I:Type*}(t:Euclid I)(i:I):qBase I t i=(t i:T):=by simp [qBase,qScale]
lemma qScale_cont {I:Type*}(a:I→ℕ):Continuous (qScale a):=
  continuous_pi fun i=>QuotientAddGroup.continuous_mk.comp ((continuous_apply i : Continuous (fun t:Euclid I=>t i)).div_const (a i:ℝ))

lemma qScale_surj {I:Type*}(a:I→ℕ)(ha:∀ i,0<a i):Surjective (qScale a):=by
  intro z
  choose t ht htz using fun i=>AddCircle.eq_coe_Ico (p:=(1:ℝ)) (z i)
  refine ⟨fun i=>t i*a i,?_⟩
  funext i
  change (((t i*a i)/a i:ℝ):T)=z i
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast (ha i).ne')]
  exact htz i

lemma qScale_open {I:Type*}(a:I→ℕ)(ha:∀ i,0<a i):IsOpenMap (qScale a):=by
  change IsOpenMap (Pi.map (fun i (x:ℝ)=>((x/a i:ℝ):T)))
  apply IsOpenMap.piMap
  · intro i
    have hne:((a i:ℝ)⁻¹)≠0:=inv_ne_zero (by exact_mod_cast (ha i).ne')
    have HH:IsOpenMap (fun x:ℝ=>x/a i):=by
      simpa [div_eq_mul_inv] using (Homeomorph.mulRight₀ ((a i:ℝ)⁻¹) hne).isOpenMap
    exact QuotientAddGroup.isOpenMap_coe.comp HH
  · apply Filter.Eventually.of_forall
    intro i z
    obtain ⟨t,ht,hte⟩:=AddCircle.eq_coe_Ico (p:=(1:ℝ)) z
    refine ⟨t*a i,?_⟩
    change (((t*a i)/a i:ℝ):T)=z
    rw [mul_div_cancel_right₀ _ (by exact_mod_cast (ha i).ne')]
    exact hte

lemma qBase_cont (I:Type*):Continuous (qBase I):=qScale_cont _
lemma qBase_open (I:Type*):IsOpenMap (qBase I):=qScale_open _ (fun _=>Nat.one_pos)
lemma qBase_surj (I:Type*):Surjective (qBase I):=qScale_surj _ (fun _=>Nat.one_pos)

instance localConnectedR : LocallyConnectedSpace ℝ := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x r,hsub,Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
  rw [Real.ball_eq_Ioo]
  exact isConnected_Ioo (by linarith)

instance localConnectedT : LocallyConnectedSpace T :=
  (QuotientAddGroup.isOpenQuotientMap_mk (G:=ℝ) (N:=AddSubgroup.zmultiples (1:ℝ))).isQuotientMap.isCoinducing.locallyConnectedSpace

lemma qScale_eq_iff {I:Type*}(a:I→ℕ)(ha:∀ i,0<a i)(t u:Euclid I):
    qScale a t=qScale a u ↔ ∃ z:I→ℤ,∀ i,t i-u i=(a i:ℝ)*(z i:ℝ):=by
  constructor
  · intro he
    have hd:∀ i,∃ z:ℤ,t i-u i=(a i:ℝ)*(z:ℝ):=by
      intro i
      have hh:=congrFun he i
      change ((t i/a i:ℝ):T)=((u i/a i:ℝ):T) at hh
      have hz:(((t i-u i)/a i:ℝ):T)=0:=by rw [sub_div,AddCircle.coe_sub,hh,sub_self]
      obtain ⟨z,hz⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
      refine ⟨z,?_⟩
      rw [zsmul_eq_mul,mul_one] at hz
      have hp:(a i:ℝ)≠0:=by exact_mod_cast (ha i).ne'
      have h' := (eq_div_iff hp).mp hz
      linarith [h']
    choose z hz using hd
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    funext i
    change ((t i/a i:ℝ):T)=((u i/a i:ℝ):T)
    have hh:(((t i-u i)/a i:ℝ):T)=0:=by
      rw [hz i,mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (ha i).ne')]
      exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z i,by simp⟩
    rw [sub_div,AddCircle.coe_sub] at hh
    exact sub_eq_zero.mp hh

#print axioms image_component_eq
#print axioms qScale_eq_iff
end Solenoid
