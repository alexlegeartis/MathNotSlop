import Quotient

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

def FupconPair (X Y:Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ M:Set (X×Y), IsCompact M → IsConnected M →
    Prod.fst '' M=univ → Prod.snd '' M=univ →
    ∀ O:Set (X×Y),IsOpen O → M⊆O →
      ∃ V:Set (X×Y), IsOpen V ∧ IsConnected V ∧ M⊆V ∧ V⊆O

def graphSet (D E:Denoms)(he:Divides E D) : Set (Sol D×Sol E) :=
    range (fun x:Sol D=>(x,factor D E he x))

def shear (D E:Denoms)(he:Divides E D) : Sol D×Sol E ≃ₜ Sol D×Sol E where
  toFun p := (p.1,p.2-factor D E he p.1)
  invFun p := (p.1,p.2+factor D E he p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub ((factor_cont D E he).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add ((factor_cont D E he).comp continuous_fst))

lemma graph_compact (D E:Denoms)(he:Divides E D):IsCompact (graphSet D E he) :=
  isCompact_range (continuous_id.prodMk (factor_cont D E he))

lemma graph_connected (D E:Denoms)(he:Divides E D):IsConnected (graphSet D E he) :=
  isConnected_range (continuous_id.prodMk (factor_cont D E he))

lemma graph_full (D E:Denoms)(he:Divides E D):
    Prod.fst '' graphSet D E he=univ ∧ Prod.snd '' graphSet D E he=univ:=by
  constructor
  · apply eq_univ_of_forall
    intro x; exact ⟨(x,factor D E he x),⟨x,rfl⟩,rfl⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩:=factor_surj D E he y
    exact ⟨(x,factor D E he x),⟨x,rfl⟩,hx⟩

lemma shear_graph (D E:Denoms)(he:Divides E D):
    shear D E he '' graphSet D E he = (univ:Set (Sol D)) ×ˢ ({0}:Set (Sol E)):=by
  ext p
  constructor
  · rintro ⟨q,⟨x,rfl⟩,rfl⟩
    simp [shear]
  · rintro ⟨_,h⟩
    have hz:p.2=0:=h
    refine ⟨(p.1,factor D E he p.1),⟨p.1,rfl⟩,?_⟩
    apply Prod.ext <;> simp [shear,hz]

theorem graph_obstruction (D E:Denoms)(he:Divides E D)(hu:Unbounded E):
    ¬FupconPair (Sol D) (Sol E):=by
  intro H
  let s:=shear D E he
  let O:=s ⁻¹' (Prod.snd ⁻¹' strip E)
  have ho:IsOpen O:=((strip_open E).preimage continuous_snd).preimage s.continuous
  have hMO:graphSet D E he⊆O:=by
    rintro p ⟨x,rfl⟩
    change (factor D E he x-factor D E he x) ∈ strip E
    rw [sub_self]
    exact zero_mem_strip _
  obtain ⟨V,hVo,hVc,hMV,hVO⟩:=H (graphSet D E he) (graph_compact D E he) (graph_connected D E he)
    (graph_full D E he).1 (graph_full D E he).2 O ho hMO
  let P:=Prod.snd '' (s '' V)
  have hp:IsOpen P:=isOpenMap_snd _ (s.isOpenMap _ hVo)
  have hc:IsConnected P:=(hVc.image _ s.continuous.continuousOn).image _ continuous_snd.continuousOn
  have hs:P⊆strip E:=by
    rintro y ⟨p,⟨q,hq,rfl⟩,rfl⟩
    exact hVO hq
  exact no_open_in_strip hu hp hc hs

/-- Established topological classification (Bing, McCord, Aarts–Fokkink):
infinite prime multiplicities are invariants of the underlying space.
Only this prior, not the FUPCON assertion, remains external. -/
def InfinitePrime (D:Denoms)(p:ℕ):Prop :=
  ∀ k:ℕ,∃ n:ℕ,p^k∣D.d n
def HomeomorphismInvariant : Prop :=
  ∀ D E:Denoms,Unbounded D → Unbounded E →
    Nonempty (Sol D ≃ₜ Sol E) → ∀ p:ℕ,p.Prime →
      (InfinitePrime D p ↔ InfinitePrime E p)

theorem six_two_not_homeomorphic (H:HomeomorphismInvariant) :
    ¬Nonempty (Sol six ≃ₜ Sol two):=by
  intro hh
  have h6:InfinitePrime six 3:=by
    intro k; exact ⟨k,pow_dvd_pow_of_dvd (by decide:3∣6) k⟩
  have hu6:Unbounded six:=geom_unbounded (by decide)
  have hu2:Unbounded two:=geom_unbounded (by decide)
  have h2:InfinitePrime two 3:=(H six two hu6 hu2 hh 3 (by decide)).mp h6
  obtain ⟨n,hn⟩:=h2 1
  change 3^1∣2^n at hn
  rw [pow_one] at hn
  have hd:3∣2:=(show Nat.Prime 3 by decide).dvd_of_dvd_pow hn
  exact (by decide : ¬ 3∣2) hd

/-- Literal negative answer to Bellamy–Łysko Question (4), with the
actual 6-adic and 2-adic solenoids. -/
theorem literal_counterexample (H:HomeomorphismInvariant):
    (¬Nonempty (Sol six ≃ₜ Sol two)) ∧ ¬FupconPair (Sol six) (Sol two) :=
  ⟨six_two_not_homeomorphic H, graph_obstruction six two two_div_six (geom_unbounded (by decide))⟩

#print axioms graph_obstruction
#print axioms literal_counterexample
end Solenoid
