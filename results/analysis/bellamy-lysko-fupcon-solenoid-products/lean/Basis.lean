import Model
import Mathlib.Topology.Constructions

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- At each point every open neighborhood contains an entire fiber of
one sufficiently late coordinate. The proof uses the actual product basis. -/
theorem fiber_in_open {D:Denoms} {O:Set (Sol D)} (hO:IsOpen O) {x:Sol D} (hx:x∈O) :
    ∃ n:ℕ, ∀ y:Sol D, coord n y = coord n x → y∈O := by
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp hO
  have hxU : x.val ∈ U := by rw [←he] at hx; exact hx
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x.val hxU
  let n:=I.sup id
  refine ⟨n,fun y hy => ?_⟩
  rw [←he]
  apply hsub
  intro i hi
  have hi' : i∈I := hi
  have hin : i≤n := Finset.le_sup (f:=id) hi'
  have hei : coord i y=coord i x := by rw [←coherent y hin,←coherent x hin,hy]
  change coord i y ∈ V i
  rw [hei]
  exact (hV i hi').2

theorem fiber_in_open_late {D:Denoms}{O:Set (Sol D)}(hO:IsOpen O){x:Sol D}(hx:x∈O)(N:ℕ) :
    ∃ n:ℕ, N≤n ∧ ∀ y:Sol D, coord n y=coord n x → y∈O := by
  obtain ⟨k,hk⟩ := fiber_in_open hO hx
  refine ⟨max k N,le_max_right _ _,fun y he => hk y ?_⟩
  rw [←coherent y (le_max_left k N),←coherent x (le_max_left k N),he]

theorem flow_dense (D:Denoms) : DenseRange (flow D) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := fiber_in_open hU hx
  obtain ⟨t,ht,hte⟩ := AddCircle.eq_coe_Ico (p:=(1:ℝ)) (coord n x)
  let t' := t * D.d n
  have hc : coord n (flow D t')=coord n x := by
    rw [flow_coord,show t'=t*D.d n from rfl,mul_div_cancel_right₀ _ (by exact_mod_cast (D.pos n).ne')]
    exact hte
  exact ⟨flow D t',⟨hn _ hc,⟨t',rfl⟩⟩⟩

instance connectedSol (D:Denoms) : ConnectedSpace (Sol D) := by
  letI : PreconnectedSpace (Sol D) := (flow_dense D).preconnectedSpace (continuous_flow D)
  exact ⟨⟨0⟩⟩

lemma dense_matching_subset {D:Denoms}{A B:Set (Sol D)}
    (h:∀ x∈B,∀ n:ℕ,∃ y∈A,coord n y=coord n x) : B⊆closure A := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨n,hn⟩ := fiber_in_open hU hxU
  obtain ⟨y,hy,he⟩ := h x hx n
  exact ⟨y,hn _ he,hy⟩

#print axioms flow_dense
#print axioms fiber_in_open
end Solenoid
