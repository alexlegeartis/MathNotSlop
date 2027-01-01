import Global
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
open Finset Filter
open scoped Topology
namespace LucasDensity

def badPos (U : ℕ → ℤ) (l N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => (catalan U l n).den ≠ 1)

theorem badPos_exact {U : ℕ → ℤ} {l N n : ℕ} :
    n ∈ badPos U l N ↔ 1 ≤ n ∧ n ≤ N ∧ ¬ Integral (catalan U l n) := by
  have h : Integral (catalan U l n) ↔ (catalan U l n).den = 1 := by
    constructor
    · rintro ⟨z,hz⟩; rw [← hz, Rat.den_intCast]
    · intro hd; exact ⟨_, Rat.coe_int_num_of_den_eq_one hd⟩
  simp [badPos,h,and_assoc]

theorem badPos_subset (U : ℕ → ℤ) (l N : ℕ) :
    badPos U l N ⊆ bad U l (N+1) := by
  intro n hn
  obtain ⟨h1,h2,h3⟩ := badPos_exact.mp hn
  exact bad_iff_not_integral.mpr ⟨by omega,h3⟩

theorem block_to_power (d C K : ℕ) (hd : 0 < d) {b : ℕ → ℕ}
    (h : ∀ k X : ℕ, K ≤ k → (2^d)^k ≤ X → 2^k*b X ≤ C*X) :
    ∀ X : ℕ, (2^d)^K ≤ X → (b X : ℝ) ≤ 2*(C:ℝ)*(X:ℝ)^(1-(1/(d:ℝ))) := by
  intro X hX
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbase : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  have hpos : 0 < X := (Nat.pow_pos (by omega : 0 < 2^d)).trans_le hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hpos
  let k := Nat.log (2^d) X
  have hk : K ≤ k := Nat.le_log_of_pow_le hbase hX
  have hlow : (2^d)^k ≤ X := Nat.pow_log_le_self _ hpos.ne'
  have hhigh : X < (2^d)^(k+1) := Nat.lt_pow_succ_log_self hbase X
  have hc : (2:ℝ)^k*(b X : ℝ) ≤ (C:ℝ)*(X:ℝ) := by exact_mod_cast h k X hk hlow
  let eta : ℝ := 1/(d:ℝ)
  have he : 0 < eta := by dsimp [eta]; positivity
  have hu : (X:ℝ)^eta ≤ (2:ℝ)^(k+1) := by
    have hh : (X:ℝ) ≤ (2:ℝ)^(d*(k+1)) := by
      rw [pow_mul]
      exact_mod_cast hhigh.le
    calc
      _ ≤ ((2:ℝ)^(d*(k+1)))^eta := Real.rpow_le_rpow hXR.le hh he.le
      _ = (2:ℝ)^((d*(k+1):ℕ)*eta) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
      _ = (2:ℝ)^(k+1) := by
        rw [← Real.rpow_natCast]
        congr 1
        dsimp [eta]
        push_cast
        field_simp
  have hnum : (b X : ℝ)*(X:ℝ)^eta ≤ 2*(C:ℝ)*(X:ℝ) := by
    calc
      _ ≤ (b X : ℝ)*(2:ℝ)^(k+1) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2*((2:ℝ)^k*(b X : ℝ)) := by rw [pow_succ]; ring
      _ ≤ _ := by linarith
  have hdv : 0 < (X:ℝ)^eta := Real.rpow_pos_of_pos hXR _
  change (b X : ℝ) ≤ 2*(C:ℝ)*(X:ℝ)^(1-eta)
  rw [Real.rpow_sub hXR, Real.rpow_one, ← mul_div_assoc]
  exact (le_div_iff₀ hdv).2 hnum

theorem power_saving (source : RankSource) (P Q : ℤ) (hreg : Regular P Q) (l : ℕ) (hl : 0 < l) :
    ∃ eta C : ℝ, 0 < eta ∧ eta ≤ 1 ∧ 0 < C ∧
      ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N ≥ N0,
        ((badPos (lucas P Q) l N).card : ℝ) ≤ C*(N:ℝ)^(1-eta) := by
  obtain ⟨d,C,K,hd,hC,h⟩ := global_blocks source P Q hreg l hl
  let eta : ℝ := 1/(d:ℝ)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : 0 < eta := by dsimp [eta]; positivity
  have he1 : eta ≤ 1 := by dsimp [eta]; exact (div_le_iff₀ (by linarith)).2 (by linarith)
  refine ⟨eta, 4*(C:ℝ), he, he1, by positivity, (2^d)^K+1, by omega, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hN1R : 1 ≤ (N:ℝ) := by exact_mod_cast hN1
  have hN0 : (2^d)^K ≤ N+1 := by omega
  have hp := block_to_power d C K hd h (N+1) hN0
  have hsubset : ((badPos (lucas P Q) l N).card : ℝ) ≤
      ((bad (lucas P Q) l (N+1)).card : ℝ) := by
    exact_mod_cast card_le_card (badPos_subset (lucas P Q) l N)
  have hg : ((N+1:ℕ):ℝ)^(1-eta) ≤ (2:ℝ)*(N:ℝ)^(1-eta) := by
    calc
      _ ≤ ((2:ℝ)*(N:ℝ))^(1-eta) := Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith) (by linarith)
      _ = (2:ℝ)^(1-eta)*(N:ℝ)^(1-eta) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) (show 1-eta≤1 by linarith))
        (Real.rpow_nonneg (by positivity) _)
  exact hsubset.trans (hp.trans (by
    change 2*(C:ℝ)*((N+1:ℕ):ℝ)^(1-eta) ≤ _
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(C:ℝ) by positivity)
    linarith))

theorem density_one (source : RankSource) (P Q : ℤ) (hreg : Regular P Q) (l : ℕ) (hl : 0 < l) :
    Tendsto (fun N : ℕ => ((badPos (lucas P Q) l N).card : ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  obtain ⟨eta,C,he,he1,hC,N0,hN0,h⟩ := power_saving source P Q hreg l hl
  have ht : Tendsto (fun N : ℕ => C*(N:ℝ)^(-eta)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [eventually_ge_atTop N0] with N hN
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hh := div_le_div_of_nonneg_right (h N hN) hn.le
    calc
      _ ≤ C*(N:ℝ)^(1-eta)/(N:ℝ) := hh
      _ = C*(N:ℝ)^(-eta) := by
        rw [show (1-eta:ℝ) = -eta+1 by ring, Real.rpow_add_one hn.ne']
        field_simp

end LucasDensity
