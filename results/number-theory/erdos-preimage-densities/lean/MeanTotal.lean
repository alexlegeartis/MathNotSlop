import MeanEndpoint

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

theorem short_mean_identity (K N : ℕ) :
    (∑ k∈Finset.range K, (k:ℝ)*originalFraction k N) =
      (∑ y ∈ (Finset.range N).filter (fun y => (preimages (y+1)).card<K),
        ((preimages (y+1)).card:ℝ))/N := by
  let T := Finset.range N
  let r := fun y => (preimages (y+1)).card
  let U := T.filter (fun y => r y<K)
  have f (k : ℕ) (hk : k ∈ Finset.range K) : U.filter (fun y => r y=k) = T.filter (fun y => r y=k) := by
    ext y
    simp only [U,Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,_⟩,b⟩
      exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,by rw [b]; exact Finset.mem_range.mp hk⟩,b⟩
  have H := Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.range K) (g:=r)
    (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
    (fun y => (r y:ℝ))
  have hsum : (∑ y∈U,(r y:ℝ)) =
      ∑ k∈Finset.range K, (k:ℝ) * ((T.filter (fun y => r y=k)).card:ℝ) := by
    rw [←H]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      _ = ∑ y∈U.filter (fun y => r y=k), (k:ℝ) :=
        Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      _ = _ := by rw [f k hk]; simp [mul_comm]
  unfold originalFraction
  change _ = (∑ y∈U,(r y:ℝ))/N
  rw [hsum]
  simp [T,r,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem short_mean_upper (K N : ℕ) :
    (∑ k∈Finset.range K, (k:ℝ)*originalFraction k N) ≤ empiricalMean N := by
  rw [short_mean_identity]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

theorem short_mean_lower (D N : ℕ) (hD : 0<D) (hN : 0<N) :
    empiricalMean N-4*tailWeight D ≤
      ∑ k∈Finset.range (2*D), (k:ℝ)*originalFraction k N := by
  let S := Finset.range N
  let T := S.image Nat.succ
  let r := fun y => (preimages (y+1)).card
  let U := S.filter (fun y => 2*D≤r y)
  let r' := fun y => (fibre S shiftActual y).card
  let V := T.filter (fun y => 2*D≤r' y)
  have H := heavy_fibre_tail D N hD
  dsimp only at H
  have hbij : U.image Nat.succ = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hh := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hh.1,?_⟩
      have hN := Finset.mem_range.mp hh.1
      change 2*D≤(fibre (Finset.range N) shiftActual (x+1)).card
      rw [←preimages_card_fibre (show x+1≤N by omega)]
      exact hh.2
    · intro h
      obtain ⟨hy,hv⟩ := Finset.mem_filter.mp h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      have hN := Finset.mem_range.mp hx
      simpa only [r,preimages_card_fibre (show x+1≤N by omega)] using hv
  have hs : (∑ y∈U,(r y:ℝ)) = ∑ y∈V,(r' y:ℝ) := by
    rw [←hbij,Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
    apply Finset.sum_congr rfl
    intro y hy
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    exact congrArg (fun n : ℕ => (n:ℝ)) (preimages_card_fibre (show y+1≤N by omega))
  have he : (∑ y ∈ S.filter (fun y => r y<2*D), (r y:ℝ)) +
      (∑ y∈U,(r y:ℝ)) = ∑ y∈S,(r y:ℝ) := by
    simpa [U,not_lt] using Finset.sum_filter_add_sum_filter_not S (fun y => r y<2*D) (fun y => (r y:ℝ))
  have ht : (∑ y∈U,(r y:ℝ)) ≤ 4*((N:ℝ)*tailWeight D) := hs.le.trans H
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have hh : (∑ y∈S,(r y:ℝ))-4*((N:ℝ)*tailWeight D) ≤
      ∑ y∈S.filter (fun y => r y<2*D), (r y:ℝ) := by linarith
  have hd := (div_le_div_iff_of_pos_right hp).2 hh
  rw [sub_div, mul_comm 4, mul_assoc, mul_div_cancel_left₀ _ hp.ne'] at hd
  rw [short_mean_identity]
  simpa [empiricalMean,S,r,mul_comm] using hd

theorem original_density_mean_one :
    ∃ β : ℕ → ℝ, (∀ k, Tendsto (originalFraction k) atTop (𝓝 (β k))) ∧
      (∀ k, 0≤β k) ∧ HasSum β 1 ∧ HasSum (fun k : ℕ => (k:ℝ)*β k) 1 := by
  obtain ⟨β,hβ,hβ₀,hβsum⟩ := original_density_probability
  let w := fun k : ℕ => (k:ℝ)*β k
  have hw (k : ℕ) : 0≤w k := mul_nonneg (by positivity) (hβ₀ k)
  have ht (K : ℕ) : Tendsto (fun N => ∑ k∈Finset.range K, (k:ℝ)*originalFraction k N)
      atTop (𝓝 (∑ k∈Finset.range K, w k)) := by
    exact tendsto_finsetSum (s:=Finset.range K) (fun k _ => (hβ k).const_mul (k:ℝ))
  have hu (K : ℕ) : (∑ k∈Finset.range K,w k)≤1 :=
    le_of_tendsto_of_tendsto (ht K) empiricalMean_tendsto
     (.of_forall fun N => short_mean_upper K N)
  have sw : Summable w := summable_of_sum_range_le hw hu
  have hupper : (∑' k,w k)≤1 := le_of_tendsto sw.hasSum.tendsto_sum_nat (.of_forall hu)
  have hl (D : ℕ) (hd : 0<D) : 1-4*tailWeight D ≤ (∑' k,w k) := by
    have hb : ∀ᶠ N : ℕ in atTop, empiricalMean N-4*tailWeight D ≤
         ∑ k∈Finset.range (2*D), (k:ℝ)*originalFraction k N := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      exact short_mean_lower D N hd (by omega)
    have h := le_of_tendsto_of_tendsto (empiricalMean_tendsto.sub_const (4*tailWeight D)) (ht (2*D)) hb
    exact h.trans (sw.sum_le_tsum (Finset.range (2*D)) (fun k _ => hw k))
  have H : Tendsto (fun d => 1-4*tailWeight d) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tailWeight_tendsto.const_mul (4:ℝ)) (a := (1:ℝ))
  have hlower : 1≤(∑' k,w k) := by
    apply le_of_tendsto H
    filter_upwards [eventually_ge_atTop (1:ℕ)] with D hD
    exact hl D (by omega)
  exact ⟨β,hβ,hβ₀,hβsum,(le_antisymm hupper hlower) ▸ sw.hasSum⟩

#print axioms original_density_mean_one
end ErdosMultiplicity
