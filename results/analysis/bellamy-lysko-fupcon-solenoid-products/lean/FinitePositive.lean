import Winding
import Lattice

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def flowP {I:Type*}(D:I→Denoms)(N:ℕ)(t:Euclid I):Xprod D:=fun i=>flowN (D i) N (t i)
lemma flowP_cont {I:Type*}(D:I→Denoms)(N:ℕ):Continuous (flowP D N):=
  continuous_pi fun i=>(flowN_cont (D i) N).comp (continuous_apply i)
lemma flowP_base {I:Type*}(D:I→Denoms)(N:ℕ)(t:Euclid I):
    stage D N (flowP D N t)=qBase I t:=by
  funext i;change coord N (flowN (D i) N (t i))=qBase I t i
  rw [flowN_coord,qBase_apply]

def ratios {I:Type*}(D:I→Denoms)(N n:ℕ)(i:I):ℕ:=(D i).d n/(D i).d N
lemma ratios_pos {I:Type*}(D:I→Denoms){N n:ℕ}(hn:N≤n)(i:I):0<ratios D N n i:=quotient_pos (D i) hn
lemma flowP_stage {I:Type*}(D:I→Denoms){N n:ℕ}(hn:N≤n)(t:Euclid I):
    stage D n (flowP D N t)=qScale (ratios D N n) t:=by
  funext i; exact flowN_coord_late (D i) hn (t i)

def bond {I:Type*}(D:I→Denoms)(N n:ℕ)(z:Torus I):Torus I:=fun i=>ratios D N n i • z i
lemma bond_cont {I:Type*}(D:I→Denoms)(N n:ℕ):Continuous (bond D N n):=
  continuous_pi fun i=>(continuous_nsmul_T _).comp (continuous_apply i)
lemma bond_stage {I:Type*}(D:I→Denoms){N n:ℕ}(hn:N≤n)(x:Xprod D):
    bond D N n (stage D n x)=stage D N x:=funext fun i=>coherent (x i) hn
lemma bond_qScale {I:Type*}(D:I→Denoms){N n:ℕ}(hn:N≤n)(t:Euclid I):
    bond D N n (qScale (ratios D N n) t)=qBase I t:=by
  rw [←flowP_stage D hn,bond_stage D hn,flowP_base]

/-- At every finite stage the projected lift component is the full
component of the inverse image of the base neighborhood. -/
lemma stage_component {I:Type*}[Finite I](D:I→Denoms){N n:ℕ}(hn:N≤n)
    {U:Set (Torus I)}(hU:IsOpen U){t:Euclid I}(ht:t∈(qBase I)⁻¹'U):
    qScale (ratios D N n) '' connectedComponentIn ((qBase I)⁻¹'U) t =
      connectedComponentIn (bond D N n ⁻¹'U) (qScale (ratios D N n) t):=by
  have he:qScale (ratios D N n) ⁻¹' (bond D N n ⁻¹' U)=(qBase I)⁻¹'U:=by
    ext x; change bond D N n (qScale (ratios D N n) x)∈U↔qBase I x∈U
    rw [bond_qScale D hn]
  rw [←he]
  exact image_component_eq (qScale _) (qScale_cont _) (qScale_open _ (ratios_pos D hn))
    (qScale_surj _ (ratios_pos D hn)) (hU.preimage (bond_cont D N n)) (by rwa [he])

/-- Density of the actual real lift inside a finite-stage cylinder, once
the integer stabilizer's residue saturation has stabilized. -/
lemma late_lift_density {I:Type*}[Finite I](D:I→Denoms)(N L:ℕ)
    (E:Set (Euclid I))(hstab:∀ n≥L,∀ z:I→ℤ,
      Satisfaction (stabilizer E) (ratios D N (N+L)) z↔
      Satisfaction (stabilizer E) (ratios D N (N+n)) z)
    (v:Xprod D)(y:Xprod D)
    (hy:stage D (N+L) (y-v)∈qScale (ratios D N (N+L)) '' E):
    ∀ k:ℕ,∃ t∈E,stage D k (v+flowP D N t)=stage D k y:=by
  intro k
  let n:=max L k
  have hLn:L≤n:=le_max_left _ _
  have hkn:k≤N+n:= (le_max_right L k).trans (Nat.le_add_left _ _)
  have hn:N≤N+n:=Nat.le_add_right _ _
  have hL:N≤N+L:=Nat.le_add_right _ _
  obtain ⟨u,hu,huv⟩:=hy
  obtain ⟨t,ht⟩:=qScale_surj (ratios D N (N+n)) (ratios_pos D hn) (stage D (N+n) (y-v))
  have h1:stage D (N+n) (flowP D N t)=stage D (N+n) (y-v):=by rw [flowP_stage D hn,ht]
  have h2:=stage_eq_earlier D (Nat.add_le_add_left hLn N) h1
  rw [flowP_stage D hL,←huv] at h2
  obtain ⟨z,hz⟩:=(qScale_eq_iff _ (ratios_pos D hL) t u).mp h2
  let w:I→ℤ:=fun i=>(ratios D N (N+L) i:ℤ)*z i
  have hw:Satisfaction (stabilizer E) (ratios D N (N+L)) w:=by
    refine ⟨0,(stabilizer E).zero_mem,fun i=>?_⟩
    change (ratios D N (N+L) i:ℤ)∣(ratios D N (N+L) i:ℤ)*z i-0
    rw [sub_zero]
    exact dvd_mul_right _ _
  obtain ⟨h,hh,hhz⟩:=(hstab n hLn w).mp hw
  let t':=u+intVec h
  have ht'E:t'∈E:=stabilized_translate hh hu
  have hqq:qScale (ratios D N (N+n)) t=qScale (ratios D N (N+n)) t':=by
    apply (qScale_eq_iff _ (ratios_pos D hn) t t').mpr
    choose z' hz' using hhz
    refine ⟨z',fun i=>?_⟩
    have H:=congrArg (fun x:ℤ=>(x:ℝ)) (hz' i)
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at H
    have hwcast : (w i:ℝ) = (ratios D N (N+L) i:ℝ)*(z i:ℝ) := by simp [w]
    rw [hwcast] at H
    change (ratios D N (N+L) i:ℝ)*(z i:ℝ)-(h i:ℝ)=
        (ratios D N (N+n) i:ℝ)*(z' i:ℝ) at H
    change t i-(u i+(h i:ℝ))=_
    linarith [hz i]
  refine ⟨t',ht'E,stage_eq_earlier D hkn ?_⟩
  rw [stage_add,flowP_stage D hn,←hqq,ht,stage_sub]
  abel

theorem finite_sufficient {I:Type*}[Finite I](D:I→Denoms)(hD:∀ i,Unbounded (D i))
    (hb:∀ i j:I,i≠j→BoundedGcd (D i) (D j)):Fupcon D:=by
  intro M hMc hM hfull O hOo hMO
  obtain ⟨N0,hN0⟩:=finite_tail D hb
  obtain ⟨N,hN,U0,hU0,hMU0,hU0O⟩:=compact_cylinder D hMc hOo hMO N0
  have htail:=tail_late D hN0 hN
  obtain ⟨x0,hx0⟩:=hM.nonempty
  let U:=connectedComponentIn U0 (stage D N x0)
  have hxU0:stage D N x0∈U0:=hMU0 hx0
  have hUo:IsOpen U:=hU0.connectedComponentIn
  have hUc:IsConnected U:=isConnected_connectedComponentIn_iff.mpr hxU0
  have hxU:stage D N x0∈U:=mem_connectedComponentIn hxU0
  have hMU:M⊆stage D N ⁻¹'U:=by
    have hc:IsPreconnected (stage D N '' M):=hM.isPreconnected.image _ (stage_cont D N).continuousOn
    have hsub:stage D N '' M⊆U0:=by rintro _ ⟨y,hy,rfl⟩;exact hMU0 hy
    have hh:=hc.subset_connectedComponentIn (mem_image_of_mem _ hx0) hsub
    exact fun y hy=>hh (mem_image_of_mem _ hy)
  obtain ⟨t0,ht0⟩:=qBase_surj I (stage D N x0)
  have htU:t0∈(qBase I)⁻¹'U:=by change qBase I t0∈U;rw [ht0];exact hxU
  let E:=connectedComponentIn ((qBase I)⁻¹'U) t0
  have hEo:IsOpen E:=(hUo.preimage (qBase_cont I)).connectedComponentIn
  have hEc:IsConnected E:=isConnected_connectedComponentIn_iff.mpr htU
  have htE:t0∈E:=mem_connectedComponentIn htU
  let v:=x0-flowP D N t0
  have hv:stage D N v=0:=by
    change stage D N (x0-flowP D N t0)=0
    rw [stage_sub,flowP_base,ht0,sub_self]
  have hvx:v+flowP D N t0=x0:=by dsimp [v];abel
  have hw:=full_winding D hD hMc hM hfull N hUo hUc hMU htU
  obtain ⟨L,hL⟩:=satisfaction_stable (stabilizer E) (fun n=>ratios D N (N+n))
    (fun n i=>ratios_pos D (Nat.le_add_right N n) i)
    (fun {m n} h i=>quotient_dvd_later (D i) (Nat.le_add_right N m) (Nat.add_le_add_left h N))
    (fun n i j hij=>htail (N+n) (Nat.le_add_right N n) i j hij) hw
  let K:=N+L
  have hNK:N≤K:=Nat.le_add_right _ _
  let C:=qScale (ratios D N K) '' E
  let V:Set (Xprod D):={y|stage D K (y-v)∈C}
  have hCo:IsOpen C:=qScale_open _ (ratios_pos D hNK) _ hEo
  have hVo:IsOpen V:=hCo.preimage ((stage_cont D K).comp (continuous_id.sub continuous_const))
  have hMV:M⊆V:=by
    let B:= (fun y:Xprod D=>stage D K (y-v)) '' M
    have hBc:IsPreconnected B:=hM.isPreconnected.image _
      ((stage_cont D K).comp (continuous_id.sub continuous_const)).continuousOn
    have hsub:B⊆bond D N K ⁻¹' U:=by
      rintro _ ⟨y,hy,rfl⟩
      change bond D N K (stage D K (y-v))∈U
      rw [bond_stage D hNK,stage_sub,hv,sub_zero]
      exact hMU hy
    have hpoint:qScale (ratios D N K) t0∈B:=by
      refine ⟨x0,hx0,?_⟩
      change stage D K (x0-v)=qScale (ratios D N K) t0
      rw [←hvx,add_sub_cancel_left,flowP_stage D hNK]
    have hbc:=hBc.subset_connectedComponentIn hpoint hsub
    have he:C=connectedComponentIn (bond D N K ⁻¹'U) (qScale (ratios D N K) t0):=
      stage_component D hNK hUo htU
    intro y hy
    change stage D K (y-v)∈C
    rw [he]
    exact hbc (mem_image_of_mem _ hy)
  have hVO:V⊆O:=by
    intro y hy
    obtain ⟨t,ht,hq⟩:=hy
    have hh:stage D K (flowP D N t)=stage D K (y-v):=by rw [flowP_stage D hNK,hq]
    have he:=stage_eq_earlier D hNK hh
    rw [flowP_base,stage_sub,hv,sub_zero] at he
    have htU':qBase I t∈U:=connectedComponentIn_subset ((qBase I)⁻¹'U) t0 ht
    exact hU0O (connectedComponentIn_subset U0 _ (by rwa [he] at htU'))
  let A:=(fun t:Euclid I=>v+flowP D N t) '' E
  have hAc:IsConnected A:=hEc.image _
    (continuous_const.add (flowP_cont D N)).continuousOn
  have hAV:A⊆V:=by
    rintro y ⟨t,ht,rfl⟩
    change stage D K (v+flowP D N t-v)∈C
    rw [add_sub_cancel_left,flowP_stage D hNK]
    exact ⟨t,ht,rfl⟩
  have hVA:V⊆closure A:=by
    intro y hy
    rw [mem_closure_iff]
    intro W hWo hyW
    obtain ⟨k,hk⟩:=stage_fiber_in_open hWo hyW
    obtain ⟨t,ht,he⟩:=late_lift_density D N L E hL v y hy k
    exact ⟨v+flowP D N t,hk _ he,⟨t,ht,rfl⟩⟩
  have hVc:IsConnected V:=⟨hAc.nonempty.mono hAV,hAc.isPreconnected.subset_closure hAV hVA⟩
  exact ⟨V,hVo,hVc,hMV,hVO⟩

#print axioms late_lift_density
#print axioms finite_sufficient
end Solenoid
