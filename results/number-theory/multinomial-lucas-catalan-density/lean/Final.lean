import Power
open Finset Filter
open scoped Topology
namespace LucasDensity

def goodPos (U : ℕ → ℤ) (l N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => (catalan U l n).den = 1)

theorem goodPos_exact {U : ℕ → ℤ} {l N n : ℕ} :
    n ∈ goodPos U l N ↔ 1 ≤ n ∧ n ≤ N ∧ Integral (catalan U l n) := by
  have hh : Integral (catalan U l n) ↔ (catalan U l n).den = 1 := by
    constructor
    · rintro ⟨z,hz⟩; rw [← hz, Rat.den_intCast]
    · intro hd; exact ⟨_, Rat.coe_int_num_of_den_eq_one hd⟩
  simp [goodPos,hh,and_assoc]

theorem good_bad (U : ℕ → ℤ) (l N : ℕ) :
    (goodPos U l N).card + (badPos U l N).card = N := by
  unfold goodPos badPos
  rw [card_filter_add_card_filter_not, Nat.card_Icc]
  omega

theorem conjecture28 (source : RankSource) (P Q : ℤ) (hreg : Regular P Q) (l : ℕ) (hl : 0 < l) :
    Tendsto (fun N : ℕ => ((goodPos (lucas P Q) l N).card : ℝ)/(N:ℝ)) atTop (𝓝 1) := by
  have ht := density_one source P Q hreg l hl
  have ht' : Tendsto (fun N : ℕ => 1-((badPos (lucas P Q) l N).card : ℝ)/(N:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : ((goodPos (lucas P Q) l N).card : ℝ) + ((badPos (lucas P Q) l N).card : ℝ) = N := by
    exact_mod_cast good_bad (lucas P Q) l N
  field_simp
  linarith

theorem power_saving_real (source : RankSource) (P Q : ℤ) (hreg : Regular P Q) (l : ℕ) (hl : 0 < l) :
    ∃ eta C : ℝ, 0 < eta ∧ 0 < C ∧
      ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x ≥ x0,
        ((badPos (lucas P Q) l ⌊x⌋₊).card : ℝ) ≤ C*x^(1-eta) := by
  obtain ⟨eta,C,he,he1,hC,N0,hN0,hh⟩ := power_saving source P Q hreg l hl
  refine ⟨eta,C,he,hC,N0,by exact_mod_cast hN0,?_⟩
  intro x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hN : N0 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 hx
  apply (hh ⌊x⌋₊ hN).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0) (by linarith)) hC.le

end LucasDensity
