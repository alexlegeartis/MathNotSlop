import Inversion
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Finset Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos945

def primeDict (S : ℕ) : Finset (Multiset ℕ) :=
  ((univ : Finset (Nat.Partition S)).filter
    (fun p => ∀ q ∈ p.parts, q.Prime ∧ q ≠ 2)).image Nat.Partition.parts

theorem mem_primeDict {S : ℕ} {l : Multiset ℕ} :
    l ∈ primeDict S ↔ l.sum = S ∧ ∀ q ∈ l, q.Prime ∧ q ≠ 2 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.1 h
    exact ⟨p.parts_sum,(mem_filter.1 hp).2⟩
  · rintro ⟨h,hq⟩
    exact mem_image.2 ⟨⟨l,fun hy => (hq _ hy).1.pos,h⟩,mem_filter.2 ⟨mem_univ _,hq⟩,rfl⟩

noncomputable def piCount (k : ℕ) : ℝ := (primesLE k).card
noncomputable def theta (k : ℕ) : ℝ := ∑ p ∈ primesLE k, Real.log p

def PrimeNumberInputs : Prop :=
  Tendsto (fun k : ℕ => piCount k * Real.log k / k) atTop (𝓝 1) ∧
  Tendsto (fun k : ℕ => theta k / k) atTop (𝓝 1)

def HardyRamanujanInput : Prop :=
  Tendsto (fun S : ℕ => Real.log ((primeDict S).card) /
    (2*Real.pi* Real.sqrt ((S:ℝ)/(3*Real.log S)))) atTop (𝓝 1)

theorem pnt_eventually (pnt : PrimeNumberInputs) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) ≤ 2*(piCount k * Real.log k) ∧
      piCount k*Real.log k ≤ 2*k ∧ theta k ≤ 2*k := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [pnt.1.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
    pnt.1.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    pnt.2.eventually_lt_const (show (1:ℝ)<2 by norm_num),hn.eventually_gt_atTop 0]
    with k h₁ h₂ h₃ hk
  have he := (lt_div_iff₀ hk).1 h₁
  exact ⟨by linarith,(div_lt_iff₀ hk).1 h₂ |>.le,(div_lt_iff₀ hk).1 h₃ |>.le⟩

theorem primePool (k U S : ℕ) (_hk : 0 < k) (_hU : 0 < U)
    (hu : 16*k ≤ U)
    (enough : (k:ℝ)*((S:ℝ)+16) ≤ piCount U) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, 16*k < p ∧ p.Prime ∧ p ≤ U) ∧ k*S ≤ Q.card := by
  let Q := primesLE U \ primesLE (16*k)
  have hm (r p : ℕ) : p ∈ primesLE r ↔ p ≤ r ∧ p.Prime := by simp [primesLE]
  refine ⟨Q, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.1 hp
    obtain ⟨h₃,h₄⟩ := (hm U p).1 h₁
    exact ⟨lt_of_not_ge (fun h => h₂ ((hm _ _).2 ⟨h,h₄⟩)),h₄,h₃⟩
  · have hs : primesLE (16*k) ⊆ primesLE U := fun p hp =>
      (hm _ _).2 ⟨((hm _ _).1 hp).1.trans hu,((hm _ _).1 hp).2⟩
    have hc : (primesLE (16*k)).card ≤ 16*k := by
      have hh : primesLE (16*k) ⊆ Icc 1 (16*k) := fun p hp => mem_Icc.2
        ⟨((hm _ _).1 hp).2.pos,((hm _ _).1 hp).1⟩
      simpa using card_le_card hh
    have he : k*(S+16) ≤ (primesLE U).card := by
      unfold piCount at enough
      exact_mod_cast enough
    rw [show Q = primesLE U \ primesLE (16*k) from rfl, card_sdiff_of_subset hs]
    rw [mul_add] at he
    omega

theorem hr_eventually (hr : HardyRamanujanInput) (q : ℝ) (_hq : 0 < q)
    (hqp : q < 2*Real.pi) :
    ∀ᶠ S : ℕ in atTop, q*Real.sqrt ((S:ℝ)/(3*Real.log S)) ≤
      Real.log ((primeDict S).card) := by
  let r := q/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have h := hr.eventually_const_lt ((div_lt_iff₀ hp).2 (by simpa using hqp) : r < 1)
  have hn := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [h,hn.eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with S h₁ h₂ h₃
  have hs : 0 < Real.sqrt ((S:ℝ)/(3*Real.log S)) := by positivity
  have hd : 0 < 2*Real.pi*Real.sqrt ((S:ℝ)/(3*Real.log S)) := mul_pos hp hs
  have hh := (lt_div_iff₀ hd).1 h₁
  have he : r * (2*Real.pi* Real.sqrt ((S:ℝ)/(3*Real.log S))) = q*Real.sqrt ((S:ℝ)/(3*Real.log S)) := by
    dsimp [r]
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact he ▸ hh.le

#print axioms pnt_eventually
#print axioms hr_eventually
end Erdos945
