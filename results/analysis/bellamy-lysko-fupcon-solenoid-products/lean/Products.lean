import Graph
import Mathlib.Topology.Algebra.Group.Pointwise

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

def Fupcon {I:Type*}(D:I→Denoms) : Prop :=
  ∀ M:Set (∀ i,Sol (D i)), IsCompact M → IsConnected M →
    (∀ i, (Function.eval i) '' M=univ) →
    ∀ O:Set (∀ i,Sol (D i)),IsOpen O → M⊆O →
      ∃ V:Set (∀ i,Sol (D i)), IsOpen V ∧ IsConnected V ∧ M⊆V ∧ V⊆O

def diagonal (I:Type*)(D:I→Denoms)(t:ℝ):∀ i,Sol (D i):=fun i=>flow (D i) t
lemma diagonal_cont (I:Type*)(D:I→Denoms):Continuous (diagonal I D):=
  continuous_pi fun i=>continuous_flow (D i)

def witness {I:Type*}(D:I→Denoms):Set (∀ i,Sol (D i)) := closure (range (diagonal I D))

lemma witness_compact {I:Type*}(D:I→Denoms):IsCompact (witness D):=isClosed_closure.isCompact
lemma witness_connected {I:Type*}(D:I→Denoms):IsConnected (witness D):=
  (isConnected_range (diagonal_cont I D)).closure
lemma witness_full {I:Type*}(D:I→Denoms)(i:I):Function.eval i '' witness D=univ:=by
  have hc:IsClosed (Function.eval i '' witness D):=
    ((witness_compact D).image (continuous_apply i)).isClosed
  have hr:range (flow (D i))⊆Function.eval i '' witness D:=by
    rintro z ⟨t,rfl⟩
    exact ⟨diagonal I D t,subset_closure ⟨t,rfl⟩,rfl⟩
  apply eq_univ_of_forall
  intro x
  exact closure_minimal hr hc ((flow_dense (D i)) x)

/-- A continuous surjective group homomorphism from a compact group
to a Hausdorff group is open: the saturation of an open set is a union
of translations by kernel elements. -/
theorem compact_hom_open {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space H]
    (f:G→+H)(hc:Continuous f)(hs:Surjective f):IsOpenMap f:=by
  intro U hU
  have he : f ⁻¹' (f '' U) = ⋃ z ∈ (f.ker:Set G), (fun x:G=>x+z) '' U := by
    ext x; constructor
    · rintro ⟨y,hy,hxy⟩
      refine mem_iUnion.mpr ⟨x-y,mem_iUnion.mpr ⟨?_,⟨y,hy,?_⟩⟩⟩
      · change f (x-y)=0
        rw [map_sub,hxy,sub_self]
      · abel
    · intro hx
      obtain ⟨z,hz⟩:=mem_iUnion.mp hx
      obtain ⟨hz',y,hy,rfl⟩:=mem_iUnion.mp hz
      exact ⟨y,hy,by rw [map_add,show f z=0 from hz',add_zero]⟩
  have ho : IsOpen (f ⁻¹' (f '' U)) := by
    rw [he]
    exact isOpen_iUnion fun z=>isOpen_iUnion fun _=>(Homeomorph.addRight z).isOpenMap _ hU
  have hclosed:IsClosed (f '' (f ⁻¹' (f '' U))ᶜ):=hc.isClosedMap _ ho.isClosed_compl
  have he' : f '' (f ⁻¹' (f '' U))ᶜ=(f '' U)ᶜ:=by
    rw [←preimage_compl]
    exact image_preimage_eq _ hs
  rw [he'] at hclosed
  exact isClosed_compl_iff.mp hclosed

def gcdChain (D E:Denoms):Denoms where
  d n:=Nat.gcd (D.d n) (E.d n)
  d0:=by simp [D.d0,E.d0]
  pos n:=Nat.gcd_pos_of_pos_left _ (D.pos n)
  dvd {i j} hij:=Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (D.dvd hij)) ((Nat.gcd_dvd_right _ _).trans (E.dvd hij))

lemma gcd_div_left (D E:Denoms):Divides (gcdChain D E) D:=fun _=>Nat.gcd_dvd_left _ _
lemma gcd_div_right (D E:Denoms):Divides (gcdChain D E) E:=fun _=>Nat.gcd_dvd_right _ _

def difference {I:Type*}(D:I→Denoms)(i j:I) :
    (∀ k,Sol (D k)) →+ Sol (gcdChain (D i) (D j)) where
  toFun x:=factor (D i) _ (gcd_div_left (D i) (D j)) (x i)-
    factor (D j) _ (gcd_div_right (D i) (D j)) (x j)
  map_zero':=by
    change factorHom (D i) _ (gcd_div_left (D i) (D j)) 0-factorHom (D j) _ (gcd_div_right (D i) (D j)) 0=0
    simp
  map_add' x y:=by
    change _ = _
    simp only [Pi.add_apply, factor_add]
    abel

lemma difference_cont {I:Type*}(D:I→Denoms)(i j:I):Continuous (difference D i j):=
  ((factor_cont (D i) _ _).comp (continuous_apply i)).sub
    ((factor_cont (D j) _ _).comp (continuous_apply j))

lemma difference_surj {I:Type*}(D:I→Denoms){i j:I}(hne:i≠j):Surjective (difference D i j):=by
  classical
  intro z
  obtain ⟨x,hx⟩:=factor_surj (D i) (gcdChain (D i) (D j)) (gcd_div_left (D i) (D j)) z
  let v : ∀ k,Sol (D k):=Function.update 0 i x
  refine ⟨v,?_⟩
  change factorHom (D i) _ (gcd_div_left (D i) (D j)) (v i)-factorHom (D j) _ (gcd_div_right (D i) (D j)) (v j)=z
  rw [show v i=x by simp [v],show v j=0 by simp [v,hne.symm],map_zero,sub_zero]
  exact hx

lemma difference_diagonal {I:Type*}(D:I→Denoms)(i j:I)(t:ℝ):difference D i j (diagonal I D t)=0:=by
  change factor (D i) _ _ (flow (D i) t)-factor (D j) _ _ (flow (D j) t)=0
  rw [factor_flow,factor_flow,sub_self]

theorem common_quotient_obstruction {I:Type*}(D:I→Denoms){i j:I}(hne:i≠j)
    (hu:Unbounded (gcdChain (D i) (D j))):¬Fupcon D:=by
  intro H
  let f:=difference D i j
  let O:=f ⁻¹' strip (gcdChain (D i) (D j))
  have ho:IsOpen O:=(strip_open _).preimage (difference_cont D i j)
  have hker : witness D⊆f ⁻¹' ({0}:Set (Sol (gcdChain (D i) (D j)))):=by
    apply closure_minimal _ (isClosed_singleton.preimage (difference_cont D i j))
    rintro z ⟨t,rfl⟩
    exact difference_diagonal D i j t
  have hWO : witness D⊆O:=fun x hx=>by
    change f x∈strip _
    have he:f x=0:=hker hx
    rw [he]
    exact zero_mem_strip _
  obtain ⟨V,hVo,hVc,hWV,hVO⟩:=H (witness D) (witness_compact D) (witness_connected D)
    (witness_full D) O ho hWO
  have hfopen:=compact_hom_open f (difference_cont D i j) (difference_surj D hne)
  exact no_open_in_strip hu (hfopen _ hVo) (hVc.image _ (difference_cont D i j).continuousOn)
    (by rintro _ ⟨x,hx,rfl⟩; exact hVO hx)

theorem necessary {I:Type*}(D:I→Denoms)(H:Fupcon D):
    ∀ i j:I,i≠j→ ∃ B:ℕ,∀ n:ℕ,Nat.gcd ((D i).d n) ((D j).d n)≤B:=by
  intro i j hne
  by_contra! h
  exact common_quotient_obstruction D hne (fun n=>h n) H

#print axioms common_quotient_obstruction
#print axioms necessary
end Solenoid
