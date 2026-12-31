import Sampling
import TokenBridge
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ENNReal.Real
open Finset Filter Topology
open scoped BigOperators
namespace ALS

/-- A finite nonempty connected simple regular graph, with arbitrary finite
vertex labels. The degree is witnessed by an equivalence with Fin r. -/
structure RegularGraph (r : ℕ) where
  V : Type
  fv : Fintype V
  nv : Nonempty V
  adj : V→V→Prop
  sym : ∀ {x y}, adj x y→adj y x
  irrefl : ∀ x, ¬ adj x x
  degree : ∀ x, Nonempty (Fin r ≃ {y:V // adj x y})
  connected : ∀ x y, Relation.ReflTransGen adj x y

noncomputable def blockGraph (B r : ℕ) (hB : 0<B) (hr : 2≤r) : RegularGraph r where
  V := BV B r
  fv := inferInstance
  nv := ⟨⟨⟨0,hB⟩,false,⟨0,by omega⟩⟩⟩
  adj := Blocks.Adj
  sym := Blocks.sym
  irrefl := Blocks.irrefl
  degree x := ⟨Blocks.degree x⟩
  connected := Blocks.connected hr

noncomputable def order {r : ℕ} (G : RegularGraph r) : ℕ :=
  @Fintype.card G.V G.fv

theorem block_order (B r : ℕ) (hB : 0<B) (hr : 2≤r) :
    order (blockGraph B r hB hr)=2*r*B := by
  change Fintype.card (BV B r)=2*r*B
  simp [BV,Blocks.V,Fintype.card_prod]
  <;> ring

/-- Exactly the ordinary finite-rank/finite-clock experiment attached to a
switched block graph. Types are bundled only to permit varying graph size. -/
structure BlockRealization (B r m : ℕ) where
  R : Type
  Ω : Type
  E : Type
  fr : Fintype R
  fo : Fintype Ω
  de : DecidableEq E
  experiment : @BlockExperiment B r m R Ω E fr fo de

noncomputable def blockDensity {B r m : ℕ} (L : BlockRealization B r m) : ℝ :=
  @density B r m L.R L.Ω L.E L.fr L.fo L.de L.experiment

/-- Explicit external input, the established token/first-clock law of
Aldous–Lanoue–Salez, arXiv:1406.1214v1 Corollary 2.4 (p.9) and §3.1 p.14;
version of record DOI 10.1214/EJP.v20-3582, Corollary 2.5 p.8,
§3 (3.1) p.10, §3.1 p.12,
together with uniform ordered sampling from a specified subset. rho denotes
the source expected terminal solvent fraction, not a bound for it.
No survival estimate, extremal-graph claim, or limit is an input. -/
structure SourceCG where
  rho : (r:ℕ)→RegularGraph r→ℝ
  rho_nonneg : ∀ r G, 0≤rho r G
  rho_le_one : ∀ r G, rho r G≤1
  token : ∀ B r m (hB:0<B) (hr:2≤r), m≤2*r →
    ∃ L:BlockRealization B r m, rho r (blockGraph B r hB hr)=blockDensity L

/-- Cofinal sequences of connected simple r-regular graphs. The source
takes the supremum of limsups as their orders grow. -/
structure GraphSequence (r : ℕ) where
  G : ℕ→RegularGraph r
  goesToInfinity : Tendsto (fun n=>order (G n)) atTop atTop

noncomputable def aStar (S : SourceCG) (r : ℕ) : ℝ :=
  sSup (Set.range (fun A:GraphSequence r=>limsup (fun n=>S.rho r (A.G n)) atTop))

theorem aStar_ge (S : SourceCG) {r : ℕ} (A : GraphSequence r) :
    limsup (fun n=>S.rho r (A.G n)) atTop ≤ aStar S r := by
  apply le_csSup
  · use 1
    rintro x ⟨A,rfl⟩
    apply limsup_le_of_le
    · use 0
      intro b hb
      change ∀ᶠ n:ℕ in atTop,S.rho r (A.G n)≤b at hb
      obtain ⟨n,hn⟩:=hb.exists
      exact (S.rho_nonneg r (A.G n)).trans hn
    · exact Eventually.of_forall (fun n=>S.rho_le_one r (A.G n))
  · exact Set.mem_range_self A

noncomputable def blockSequence (r : ℕ) (hr : 2≤r) : GraphSequence r where
  G := fun n=>blockGraph (n+1) r (by omega) hr
  goesToInfinity := by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>n) _ tendsto_id
    intro n
    rw [block_order]
    have h : 0<2*r := by omega
    exact le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ h)

/-- The entire probabilistic/combinatorial lower bound transfers to the
source rho, using only the actual finite model identity. -/
theorem rho_lower (S : SourceCG) (N n B : ℕ) (hB:0<B) (hr:2≤n+1) (hm:N+16≤2*(n+1)) :
    prefixLower N n/(2*(n+1):ℝ) ≤ S.rho (n+1) (blockGraph B (n+1) hB hr) := by
  letI : NeZero (N+16) := ⟨by omega⟩
  obtain ⟨L,hL⟩ := S.token B (n+1) (N+16) hB hr hm
  letI : Fintype L.R := L.fr
  letI : Fintype L.Ω := L.fo
  letI : DecidableEq L.E := L.de
  have h := block_sum_lower L.experiment (N:=N) (le_refl (N+16))
  change (B:ℝ)*prefixLower N n≤_ at h
  rw [hL]
  change prefixLower N n/(2*(n+1):ℝ)≤expectation L.experiment.ranks
    (fun a=>expectation L.experiment.clocks (fun ω=>(terminal L.experiment a ω).card))/(2*(↑(n+1):ℝ)*B)
  have hc : (0:ℝ)<2*((n+1:ℕ):ℝ)*B := by positivity
  apply (le_div_iff₀ hc).2
  have hn : (0:ℝ)<2*(n+1) := by positivity
  have hEq : prefixLower N n/(2*(n+1):ℝ)*(2*((n+1:ℕ):ℝ)*B)=(B:ℝ)*prefixLower N n := by
    push_cast
    field_simp
    <;> ring
  rw [hEq]
  exact h

theorem star_lower (S : SourceCG) (N n : ℕ) (hr:2≤n+1) (hm:N+16≤2*(n+1)) :
    prefixLower N n/2≤((n+1:ℕ):ℝ)*aStar S (n+1) := by
  let A := blockSequence (n+1) hr
  have h : prefixLower N n/(2*(n+1):ℝ)≤limsup (fun k=>S.rho (n+1) (A.G k)) atTop := by
    apply le_limsup_of_le
    · use 1
      change ∀ᶠ k:ℕ in atTop,S.rho (n+1) (A.G k)≤1
      exact Eventually.of_forall (fun k=>S.rho_le_one (n+1) (A.G k))
    · intro b hb
      obtain ⟨k,hk⟩ := hb.exists
      exact (rho_lower S N n (k+1) (by omega) hr hm).trans hk
  have hh := h.trans (aStar_ge S A)
  have hm' := mul_le_mul_of_nonneg_left hh (show 0≤((n+1:ℕ):ℝ) by positivity)
  have hEq : ((n+1:ℕ):ℝ)*(prefixLower N n/(2*(n+1):ℝ))=prefixLower N n/2 := by
    push_cast
    field_simp
    <;> ring
  rw [hEq] at hm'
  exact hm' 

theorem source_eventual (S : SourceCG) (d : ℝ) (hd : d<C/2) :
    ∀ᶠ r:ℕ in atTop, d≤(r:ℝ)*aStar S r := by
  have hmean := mean_limit
  have hlt : 2*d<C := by linarith
  obtain ⟨N,hN⟩ := (hmean.eventually (lt_mem_nhds hlt)).exists
  have hs : ∀ᶠ n:ℕ in atTop, 2*d<prefixLower N n := (sampling_limit N).eventually (lt_mem_nhds hN)
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hs
  apply eventually_atTop.2
  refine ⟨n0+N+17,?_⟩
  intro r hr
  have hp := star_lower S N (r-1) (by omega) (by omega)
  have he := hn0 (r-1) (by omega)
  have hr' : r-1+1=r := by omega
  rw [hr'] at hp
  linarith

/-- The literal asymptotic conjecture entails r a*(r) -> 2. The proven
eventual lower bound contradicts that limit, and gives the stronger
liminf bound C/2 in its ordinary extended-real interpretation. -/
theorem conjecture_false (S : SourceCG) :
    ¬ Tendsto (fun r:ℕ=>(r:ℝ)*aStar S r) atTop (𝓝 2) := by
  have hvalue : (2:ℝ)<C/2 := by linarith [constant_strict]
  let d := ((2:ℝ)+C/2)/2
  have hd1 : (2:ℝ)<d := by dsimp [d]; linarith
  have hd2 : d<C/2 := by dsimp [d]; linarith
  intro H
  obtain ⟨r,hr1,hr2⟩ := ((source_eventual S d hd2).and (H.eventually_lt_const hd1)).exists
  exact (not_lt_of_ge hr1) hr2

end ALS
