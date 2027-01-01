import Digits
import Block
open Finset
namespace LucasDensity

def poorN (p rho m k X : ℕ) : Finset ℕ :=
  (range X).filter (fun n => H p m (n/rho) ≤ k)

theorem one_period (p rho m k : ℕ) (hr : 0 < rho) :
    (poorN p rho m k (rho*p^m)).card ≤ rho*(poor p m k).card := by
  let f : ℕ → ℕ × ℕ := fun n => (n/rho,n%rho)
  have hi : Function.Injective f := by
    intro n n' hh
    have hq : n/rho = n'/rho := congrArg Prod.fst hh
    have hr' : n%rho = n'%rho := congrArg Prod.snd hh
    have e := Nat.mod_add_div n rho
    rw [hq,hr',Nat.mod_add_div] at e
    exact e.symm
  have hs : (poorN p rho m k (rho*p^m)).image f ⊆
      (poor p m k) ×ˢ range rho := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hn2⟩,
      mem_range.mpr (Nat.mod_lt _ hr)⟩
    exact (Nat.div_lt_iff_lt_mul hr).2 (by simpa [Nat.mul_comm] using mem_range.mp hn1)
  simpa only [card_image_of_injective _ hi,card_product,card_range, Nat.mul_comm] using card_le_card hs

theorem poor_reduce (p rho m k X : ℕ) (hp : 0 < p) (hr : 0 < rho) :
    poorN p rho m k X =
      (range X).filter (fun n => n%(rho*p^m) ∈ poorN p rho m k (rho*p^m)) := by
  ext n
  unfold poorN
  simp only [mem_filter,mem_range]
  rw [Nat.mod_mul_right_div_self, H_mod]
  have h := Nat.mod_lt n (show 0 < rho*p^m by positivity)
  tauto

theorem poorN_bound (p rho k X : ℕ) (hp : 2 ≤ p) (hr : 0 < rho) :
    2^k*(poorN p rho (8*k) k X).card ≤ X+rho*p^(8*k) := by
  let m := 8*k
  let R := rho*p^m
  have hR : 0 < R := by dsimp [R]; positivity
  have hcount : (poorN p rho m k X).card ≤ (X/R+1)*(poorN p rho m k R).card := by
    rw [poor_reduce p rho m k X (by omega) hr]
    exact residue_bound X R hR _
  have h1 := Nat.mul_le_mul_right (X/R+1) (one_period p rho m k hr)
  have h2 := poor_bound p k hp
  calc
    _ ≤ 2^k*((X/R+1)*(poorN p rho m k R).card) := Nat.mul_le_mul_left _ hcount
    _ ≤ 2^k*((X/R+1)*(rho*(poor p m k).card)) := by gcongr; exact one_period p rho m k hr
    _ = (X/R+1)*rho*(2^k*(poor p m k).card) := by ring
    _ ≤ (X/R+1)*rho*p^m := Nat.mul_le_mul_left _ h2
    _ = X/R*R+R := by dsimp [R]; ring
    _ ≤ X+R := Nat.add_le_add_right (Nat.div_mul_le_self X R) _
    _ = _ := rfl
end LucasDensity
