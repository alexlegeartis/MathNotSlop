import Fly
namespace Readdy.Fly
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem chosen_lower : ∀ a b : Fin 18, b ∈ chosen → leB a b = true → a ∈ chosen := by
  decide +kernel
theorem split_rank : (5 : Fin 18) ∈ chosen ∧ (7 : Fin 18) ∉ chosen ∧
    rk 5 = rk 7 := by decide +kernel
theorem degreeCert : ∀ i : Fin 5,
    (∀ x : Fin 18, rk x = i.val →
     (univ.filter (fun y : Fin 18 => rk y = i.val + 1 ∧ leB x y = true)).card =
       (if i.val = 0 then 4 else if i.val = 4 then 1 else 2)) ∧
    (∀ y : Fin 18, rk y = i.val + 1 →
     (univ.filter (fun x : Fin 18 => rk x = i.val ∧ leB x y = true)).card =
       (if i.val = 0 then 1 else if i.val = 4 then 4 else 2)) := by decide +kernel

variable {P : Type} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
lemma nonprefix_optimal (g : RankData P) (I : Finset P)
    (he : Eulerian g) (hr : 0 < g.R) (hn : ∀ i ≤ g.R, (rankSet g i).Nonempty)
    (hb : ∀ i < g.R, biregular g i)
    (hp : ∀ k < g.R, |(idealMu g (prefixIdeal g k) : ℝ)| ≤ 3)
    (hi : lowerIdeal I) (hw : idealMu g I = 3)
    {a b : P} (ha : a ∈ I) (hnb : b ∉ I) (hab : g.ρ a = g.ρ b) :
    lowerIdeal I ∧ (∀ k, I ≠ prefixIdeal g k) ∧
    ∀ J, lowerIdeal J → |(idealMu g J : ℝ)| ≤ |(idealMu g I : ℝ)| := by
  refine ⟨hi,?_,?_⟩
  · intro k hk
    rw [hk,mem_prefix] at ha
    apply hnb
    rwa [hk,mem_prefix,← hab]
  · obtain ⟨k,hk,_,H⟩ := eulerian_biregular_max hr he hn hb
    intro J hj
    rw [hw]
    simp only [Int.cast_ofNat, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact (H J hj).trans (hp k hk)
end Readdy.Fly
