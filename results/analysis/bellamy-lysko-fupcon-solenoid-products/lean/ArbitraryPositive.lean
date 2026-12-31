import FinitePositive

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

abbrev restricted {I:Type*}(D:I→Denoms)(F:Finset I):Type _:=Xprod (fun i:F=>D i.val)

def restrictProd {I:Type*}(D:I→Denoms)(F:Finset I)(x:Xprod D):restricted D F:=fun i=>x i.val
lemma restrict_cont {I:Type*}(D:I→Denoms)(F:Finset I):Continuous (restrictProd D F):=
  continuous_pi fun i=>continuous_apply i.val

lemma restrict_eq_smaller {I:Type*}(D:I→Denoms){F G:Finset I}(h:F⊆G){x y:Xprod D}
    (he:restrictProd D G x=restrictProd D G y):restrictProd D F x=restrictProd D F y:=by
  funext i
  exact congrFun he ⟨i.val,h i.property⟩

def satF {I:Type*}(D:I→Denoms)(O:Set (Xprod D))(F:Finset I):Set (restricted D F):=
    (restrictProd D F '' Oᶜ)ᶜ
lemma satF_open {I:Type*}(D:I→Denoms){O:Set (Xprod D)}(hO:IsOpen O)(F:Finset I):
    IsOpen (satF D O F):=((restrict_cont D F).isClosedMap _ hO.isClosed_compl).isOpen_compl
lemma mem_satF {I:Type*}(D:I→Denoms)(O:Set (Xprod D))(F:Finset I)(x:Xprod D):
    restrictProd D F x∈satF D O F ↔ ∀ y:Xprod D,restrictProd D F y=restrictProd D F x→y∈O:=by
  classical
  simp only [satF,mem_compl_iff,mem_image,not_exists,not_and]
  constructor
  · intro h y hy
    by_contra hn
    exact h y hn hy
  · intro h y hn hy
    exact hn (h y hy)

lemma finite_coord_cylinder {I:Type*}(D:I→Denoms){M O:Set (Xprod D)}
    (hMc:IsCompact M)(hO:IsOpen O)(hMO:M⊆O):
    ∃ F:Finset I,∃ U:Set (restricted D F),IsOpen U ∧
      M⊆restrictProd D F ⁻¹' U ∧ restrictProd D F ⁻¹' U⊆O:=by
  classical
  let A:=fun F:Finset I=>restrictProd D F ⁻¹' satF D O F
  have hAo:∀ F,IsOpen (A F):=fun F=>(satF_open D hO F).preimage (restrict_cont D F)
  have hc:M⊆⋃ F,A F:=by
    intro x hx
    obtain ⟨F,V,hV,hsub⟩:=isOpen_pi_iff.mp hO x (hMO hx)
    apply mem_iUnion.mpr
    refine ⟨F,(mem_satF D O F x).mpr ?_⟩
    intro y hy
    apply hsub
    intro i hi
    have hi':i∈F:=hi
    have he:=congrFun hy ⟨i,hi'⟩
    change y i=x i at he
    rw [he]
    exact (hV i hi').2
  obtain ⟨G,hG⟩:=hMc.elim_finite_subcover A hAo hc
  let F:=G.biUnion id
  refine ⟨F,satF D O F,satF_open D hO F,?_,?_⟩
  · intro x hx
    obtain ⟨K,hK⟩:=mem_iUnion.mp (hG hx)
    obtain ⟨hKG,hxK⟩:=mem_iUnion.mp hK
    have hKF:K⊆F:=by intro i hi;exact Finset.mem_biUnion.mpr ⟨K,hKG,hi⟩
    apply (mem_satF D O F x).mpr
    intro y hy
    exact (mem_satF D O K x).mp hxK y (restrict_eq_smaller D hKF hy)
  · intro y hy
    exact (mem_satF D O F y).mp hy y rfl

/-- Preimages under finite-coordinate restriction of a connected set
are connected because the omitted coordinates are an unrestricted
product of connected solenoids. -/
lemma restriction_connected {I:Type*}(D:I→Denoms)(F:Finset I)
    {V:Set (restricted D F)}(hV:IsConnected V):
    IsConnected (restrictProd D F ⁻¹' V):=by
  classical
  let R:=∀ i:{i:I // i∉F},Sol (D i.val)
  letI : ConnectedSpace V:=Subtype.connectedSpace hV
  let f:V×R→Xprod D:=fun p i=>if h:i∈F then p.1.val ⟨i,h⟩ else p.2 ⟨i,h⟩
  have hf:Continuous f:=by
    apply continuous_pi
    intro i
    by_cases h:i∈F
    · simp only [f,dif_pos h]
      exact (continuous_apply (⟨i,h⟩:F)).comp (continuous_subtype_val.comp (continuous_fst (X:=V) (Y:=R)))
    · simp only [f,dif_neg h]
      exact (continuous_apply (⟨i,h⟩:{i:I // i∉F})).comp (continuous_snd (X:=V) (Y:=R))
  have he:range f=restrictProd D F ⁻¹' V:=by
    ext x; constructor
    · rintro ⟨p,rfl⟩
      have hh:restrictProd D F (f p)=p.1.val:=by
        funext i
        simp [restrictProd,f,i.property]
      rw [mem_preimage,hh]
      exact p.1.property
    · intro hx
      refine ⟨(⟨restrictProd D F x,hx⟩,fun i=>x i.val),?_⟩
      funext i
      by_cases h:i∈F <;> simp [f,restrictProd,h]
  rw [←he]
  exact isConnected_range hf

theorem sufficient {I:Type*}(D:I→Denoms)(hD:∀ i,Unbounded (D i))
    (hb:∀ i j:I,i≠j→BoundedGcd (D i) (D j)):Fupcon D:=by
  intro M hMc hM hfull O hOo hMO
  obtain ⟨F,U,hU,hMU,hUO⟩:=finite_coord_cylinder D hMc hOo hMO
  let D':F→Denoms:=fun i=>D i.val
  let M':Set (Xprod D'):=restrictProd D F '' M
  have hM'c:IsCompact M':=hMc.image (restrict_cont D F)
  have hM':IsConnected M':=hM.image _ (restrict_cont D F).continuousOn
  have hfull':∀ i:F,Function.eval i '' M'=univ:=by
    intro i
    rw [show M'=restrictProd D F '' M from rfl,image_image]
    exact hfull i.val
  have hs:Fupcon D':=finite_sufficient D' (fun i=>hD i.val)
    (fun i j hne=>hb i.val j.val (fun he=>hne (Subtype.ext he)))
  have hM'U:M'⊆U:=by rintro _ ⟨x,hx,rfl⟩;exact hMU hx
  obtain ⟨V,hVo,hVc,hMV,hVU⟩:=hs M' hM'c hM' hfull' U hU hM'U
  refine ⟨restrictProd D F ⁻¹' V,hVo.preimage (restrict_cont D F),restriction_connected D F hVc,?_,?_⟩
  · intro y hy
    exact hMV (mem_image_of_mem _ hy)
  · intro y hy
    exact hUO (hVU hy)

/-- Full classification for arbitrary-cardinality products of
one-dimensional solenoids via bounded common denominators. -/
theorem classification_gcd {I:Type*}(D:I→Denoms)(hD:∀ i,Unbounded (D i)):
    Fupcon D ↔ ∀ i j:I,i≠j→BoundedGcd (D i) (D j):=
  ⟨necessary D,sufficient D hD⟩

theorem classification_tail {I:Type*}(D:I→Denoms)(hD:∀ i,Unbounded (D i)):
    Fupcon D ↔ ∀ i j:I,i≠j→PairTail (D i) (D j):=by
  rw [classification_gcd D hD]
  constructor <;> intro H i j h
  · exact (bounded_gcd_iff_tail _ _).mp (H i j h)
  · exact (bounded_gcd_iff_tail _ _).mpr (H i j h)

#print axioms sufficient
#print axioms classification_tail
end Solenoid
