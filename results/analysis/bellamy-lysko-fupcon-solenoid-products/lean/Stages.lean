import Products
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

abbrev Xprod {I:Type*}(D:I→Denoms):=∀ i,Sol (D i)
abbrev Torus (I:Type*):=I→T
abbrev Euclid (I:Type*):=I→ℝ

def stage {I:Type*}(D:I→Denoms)(n:ℕ)(x:Xprod D):Torus I:=fun i=>coord n (x i)
lemma stage_cont {I:Type*}(D:I→Denoms)(n:ℕ):Continuous (stage D n):=
  continuous_pi fun i=>(continuous_coord (D i) n).comp (continuous_apply i)
lemma stage_surj {I:Type*}(D:I→Denoms)(n:ℕ):Surjective (stage D n):=by
  intro z
  choose x hx using fun i=>coord_surj (D i) n (z i)
  exact ⟨x,funext hx⟩
lemma stage_add {I:Type*}(D:I→Denoms)(n:ℕ)(x y:Xprod D):
    stage D n (x+y)=stage D n x+stage D n y:=rfl
lemma stage_sub {I:Type*}(D:I→Denoms)(n:ℕ)(x y:Xprod D):
    stage D n (x-y)=stage D n x-stage D n y:=rfl
lemma stage_eq_earlier {I:Type*}(D:I→Denoms){n m:ℕ}(hn:n≤m){x y:Xprod D}
    (h:stage D m x=stage D m y):stage D n x=stage D n y:=by
  funext i
  have he:=congrFun h i
  change coord m (x i)=coord m (y i) at he
  change coord n (x i)=coord n (y i)
  rw [←coherent (x i) hn,←coherent (y i) hn,he]

/-- Every open product neighborhood contains a fiber at a single late
circle stage, even for an arbitrary index set. -/
theorem stage_fiber_in_open {I:Type*}{D:I→Denoms}{O:Set (Xprod D)}(hO:IsOpen O)
    {x:Xprod D}(hx:x∈O) : ∃ n:ℕ,∀ y:Xprod D,stage D n y=stage D n x→y∈O:=by
  classical
  obtain ⟨F,V,hV,hsub⟩:=isOpen_pi_iff.mp hO x hx
  choose N hN using fun i:I => fun hi:i∈F => fiber_in_open (hV i hi).1 (hV i hi).2
  let ns : I→ℕ := fun i=>if h:i∈F then N i h else 0
  let n:=F.sup ns
  refine ⟨n,fun y hy=>?_⟩
  apply hsub
  intro i hi
  have hi':i∈F:=hi
  have hn : N i hi'≤n:=by
    have H:=Finset.le_sup (f:=ns) hi'
    simpa [ns,hi'] using H
  have he:=congrFun (stage_eq_earlier D hn hy) i
  exact hN i hi' (y i) he

def sat {I:Type*}(D:I→Denoms)(O:Set (Xprod D))(n:ℕ):Set (Torus I):=
  (stage D n '' Oᶜ)ᶜ
lemma sat_open {I:Type*}(D:I→Denoms){O:Set (Xprod D)}(hO:IsOpen O)(n:ℕ):
    IsOpen (sat D O n):=((stage_cont D n).isClosedMap _ hO.isClosed_compl).isOpen_compl
lemma mem_sat_iff {I:Type*}(D:I→Denoms)(O:Set (Xprod D))(n:ℕ)(x:Xprod D):
    stage D n x∈sat D O n ↔ ∀ y:Xprod D,stage D n y=stage D n x→y∈O:=by
  classical
  simp only [sat,mem_compl_iff,mem_image,not_exists,not_and,not_not]
  constructor
  · intro h y hy
    by_contra hn
    exact h y hn hy
  · intro h y hn hy
    exact hn (h y hy)
lemma sat_subset {I:Type*}(D:I→Denoms)(O:Set (Xprod D))(n:ℕ):
    stage D n ⁻¹' sat D O n⊆O:=fun x hx=>(mem_sat_iff D O n x).mp hx x rfl

theorem compact_cylinder {I:Type*}(D:I→Denoms){M O:Set (Xprod D)}
    (hc:IsCompact M)(hO:IsOpen O)(hMO:M⊆O)(N:ℕ):
    ∃ n:ℕ,N≤n ∧ ∃ U:Set (Torus I),IsOpen U ∧ M⊆stage D n ⁻¹' U ∧ stage D n ⁻¹' U⊆O:=by
  let A:=fun n=>stage D n ⁻¹' sat D O n
  have hAe:∀ n,IsOpen (A n):=fun n=>(sat_open D hO n).preimage (stage_cont D n)
  have hcA:M⊆⋃ n,A n:=by
    intro x hx
    obtain ⟨n,hn⟩:=stage_fiber_in_open hO (hMO hx)
    exact mem_iUnion.mpr ⟨n,(mem_sat_iff D O n x).mpr hn⟩
  obtain ⟨F,hF⟩:=hc.elim_finite_subcover A hAe hcA
  let n:=max N (F.sup id)
  refine ⟨n,le_max_left _ _,sat D O n,sat_open D hO n,?_,sat_subset _ _ _⟩
  intro x hx
  obtain ⟨k,hk⟩:=mem_iUnion.mp (hF hx)
  obtain ⟨hkF,hxA⟩:=mem_iUnion.mp hk
  have hkn:k≤n:=(Finset.le_sup (f:=id) hkF).trans (le_max_right _ _)
  apply (mem_sat_iff D O n x).mpr
  intro y hy
  exact (mem_sat_iff D O k x).mp hxA _ (stage_eq_earlier D hkn hy)

def flowN (D:Denoms)(N:ℕ)(t:ℝ):Sol D:=flow D (t*D.d N)
lemma flowN_cont (D:Denoms)(N:ℕ):Continuous (flowN D N):=
  (continuous_flow D).comp (continuous_id.mul continuous_const)
lemma flowN_add (D:Denoms)(N:ℕ)(t u:ℝ):flowN D N (t+u)=flowN D N t+flowN D N u:=by
  rw [flowN,add_mul,flow_add];rfl
lemma flowN_coord (D:Denoms)(N:ℕ)(t:ℝ):
    coord N (flowN D N t)=(t:T):=by
  rw [flowN,flow_coord,mul_div_cancel_right₀ _ (by exact_mod_cast (D.pos N).ne')]
lemma flowN_coord_late (D:Denoms){N n:ℕ}(h:N≤n)(t:ℝ):
    coord n (flowN D N t)=((t/(D.d n/D.d N:ℕ):ℝ):T):=by
  rw [flowN,flow_coord]
  congr 1
  have he:((D.d n/D.d N:ℕ):ℝ)*(D.d N:ℝ)=D.d n:=by exact_mod_cast quotient_mul D h
  field_simp [(show (D.d n:ℝ)≠0 by exact_mod_cast (D.pos n).ne'),(show ((D.d n/D.d N:ℕ):ℝ)≠0 by exact_mod_cast (quotient_pos D h).ne')]
  nlinarith [congrArg (fun a:ℝ=>t*a) he]

lemma flow_injective (D:Denoms)(hu:Unbounded D):Injective (flow D):=by
  have hz:∀ t:ℝ,0<t→flow D t≠0:=by
    intro t ht he
    obtain ⟨n,hn⟩:=exists_nat_gt t
    obtain ⟨m,hm⟩:=hu n
    have hlt : t<(D.d m:ℝ):=hn.trans (by exact_mod_cast hm)
    have hc:=congrArg (coord (D:=D) m) he
    rw [flow_coord,coord_zero] at hc
    have hp:0<t/(D.d m:ℝ):=div_pos ht (by exact_mod_cast D.pos m)
    have hl:t/(D.d m:ℝ)<1:=(div_lt_one (by exact_mod_cast D.pos m)).mpr hlt
    obtain ⟨k,hk⟩:=(AddCircle.coe_eq_zero_of_pos_iff (p:=(1:ℝ)) (by norm_num) hp).mp hc
    rw [nsmul_eq_mul,mul_one] at hk
    have hp':0<k:=by exact_mod_cast (show (0:ℝ)<k by rwa [hk])
    have hh:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k from hp')
    linarith
  have hstrict:∀ t u:ℝ,u<t→flow D t≠flow D u:=by
    intro t u ht he
    have hh:flow D (t-u)=0:=by
      have h:=flow_add D (t-u) u
      rw [sub_add_cancel,he] at h
      exact add_right_cancel (show flow D (t-u)+flow D u=0+flow D u by simpa using h.symm)
    exact hz _ (sub_pos.mpr ht) hh
  intro t u he
  rcases lt_trichotomy t u with h|h|h
  · exact False.elim (hstrict u t h he.symm)
  · exact h
  · exact False.elim (hstrict t u h he)

lemma flowN_injective (D:Denoms)(hu:Unbounded D)(N:ℕ):Injective (flowN D N):=by
  intro t u he
  exact mul_right_cancel₀ (by exact_mod_cast (D.pos N).ne') (flow_injective D hu he)

/-- A fiber at any stage is totally disconnected (via all later finite
root fibers), not just at stage zero. -/
theorem kernel_subsingleton_at {D:Denoms}(N:ℕ){A:Set (Sol D)}(hA:IsPreconnected A)
    (hker:∀ x∈A,coord N x=0):A.Subsingleton:=by
  intro x hx y hy
  apply Subtype.ext; funext n
  by_cases hn:N≤n
  · let C:=coord (D:=D) n '' A
    have hc:IsPreconnected C:=hA.image _ (continuous_coord D n).continuousOn
    have hf:C.Finite:=(AddCircle.finite_torsion (1:ℝ) (quotient_pos D hn)).subset (by
      rintro z ⟨w,hw,rfl⟩
      change (D.d n/D.d N) • coord n w=0
      rw [coherent w hn,hker w hw])
    exact finite_preconnected_subsingleton hf hc ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  · have hn':n≤N:=by omega
    change coord n x=coord n y
    rw [←coherent x hn',←coherent y hn',hker x hx,hker y hy]

#print axioms compact_cylinder
#print axioms flowN_injective
#print axioms kernel_subsingleton_at
end Solenoid
