import DensityMass

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

theorem finite_fraction_window (K N : ℕ) (hK : 0<K) (hN : 0<N) :
    1-1/(K:ℝ) ≤ ∑ k∈Finset.range K, originalFraction k N ∧
    (∑ k∈Finset.range K, originalFraction k N)≤1 := by
  let a := (∑ k ∈ Finset.range K, ((Finset.range N).filter (fun y => (preimages (y+1)).card=k)).card)
  let b := ((Finset.range N).filter (fun y => K≤(preimages (y+1)).card)).card
  have H := finite_low_levels K N
  have H₀ : a+b=N := H.1
  have H₁ : K*b≤N := H.2
  have h₀ : (a:ℝ)+(b:ℝ)=N := by exact_mod_cast H₀
  have h₁ : (K:ℝ)*(b:ℝ)≤N := by exact_mod_cast H₁
  have kpos : 0<(K:ℝ) := by exact_mod_cast hK
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have hba : (b:ℝ)/N≤1/(K:ℝ) := by
    apply (div_le_div_iff₀ npos kpos).2
    simpa [mul_comm] using h₁
  have eq : (a:ℝ)/N+(b:ℝ)/N=1 := by rw [←add_div,h₀,div_self npos.ne']
  have hb : (0:ℝ)≤(b:ℝ)/N := by positivity
  have hef : (∑ k∈Finset.range K, originalFraction k N) = (a:ℝ)/N := by
    simp [originalFraction,a,div_eq_mul_inv,Finset.sum_mul]
  rw [hef]
  constructor <;> linarith

theorem original_density_probability :
    ∃ β : ℕ → ℝ, (∀ k, Tendsto (originalFraction k) atTop (𝓝 (β k))) ∧
      (∀ k, 0≤β k) ∧ HasSum β 1 := by
  classical
  choose β hb using original_density_every_multiplicity
  have hp (k : ℕ) : 0≤β k := by
    exact ge_of_tendsto (hb k) (.of_forall fun _ => by unfold originalFraction;positivity)
  have hsum (K : ℕ) (hK : 0<K) :
      1-1/(K:ℝ) ≤ (∑ k∈Finset.range K, β k) ∧
      (∑ k∈Finset.range K, β k) ≤ 1 := by
    have H := tendsto_finsetSum (s:=Finset.range K) (fun k _ => hb k)
    have HL : ∀ᶠ N : ℕ in atTop, 1-1/(K:ℝ) ≤ ∑ k∈Finset.range K, originalFraction k N := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      exact (finite_fraction_window K N hK (by omega)).1
    have HU : ∀ᶠ N : ℕ in atTop, (∑ k∈Finset.range K, originalFraction k N) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      exact (finite_fraction_window K N hK (by omega)).2
    exact ⟨ge_of_tendsto H HL,le_of_tendsto H HU⟩
  have hs : Summable β := summable_of_sum_range_le (c := 1) hp (fun K => by
    by_cases h : K=0
    · simp [h]
    · exact (hsum K (Nat.pos_of_ne_zero h)).2)
  have ht := hs.hasSum.tendsto_sum_nat
  have C₁ : ∀ᶠ K : ℕ in atTop, (∑ k∈Finset.range K, β k)≤1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with K hK
    exact (hsum K (by omega)).2
  have C₂ : ∀ᶠ K : ℕ in atTop, 1-1/(K:ℝ)≤∑ k∈Finset.range K, β k := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with K hK
    exact (hsum K (by omega)).1
  have hU : (∑' k, β k)≤1 := le_of_tendsto ht C₁
  have hl : Tendsto (fun n : ℕ => 1-1/(n:ℝ)) atTop (𝓝 1) := by
    simpa [one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) (a := (1:ℝ))
  have hL : 1≤(∑' k, β k) := le_of_tendsto_of_tendsto hl ht C₂
  exact ⟨β,hb,hp,(le_antisymm hU hL) ▸ hs.hasSum⟩

#print axioms original_density_probability
end ErdosMultiplicity
