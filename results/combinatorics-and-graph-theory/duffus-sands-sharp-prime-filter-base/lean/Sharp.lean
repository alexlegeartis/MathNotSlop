import Cases
import UniqueMin
import Witness
import Upper
noncomputable section
open Finset Set Function Filter Topology
open scoped BigOperators Classical
namespace DS
universe u

theorem sharp_at_root_aux (q : ℝ) (hq : p1<q) (hroot : pol q=0) (n : ℕ) :
    ∀ (α : Type u) [Fintype α] [PartialOrder α],Fintype.card α=n →
    (n:ℝ)≤score q α ∧ (score q α=n ↔ Anti α ∨ Star α) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hn
    have hq1 : 1<q := by unfold p1 at hq; linarith
    have hp0 : 1<p0 := by norm_num [p0]
    have hpq : p0≤q := by unfold p0 p1 at *; linarith
    by_cases hanti : Anti α
    · have h := antichain_score hanti q
      rw [hn] at h; simp [h,hanti]
    by_cases hstar : Star α
    · have h := star_score (q:=q) hstar
      have hcard := star_card hstar
      have hs := (star_root_iff hq1).mp hroot
      rw [hs] at h
      rw [hn] at hcard
      simp [h,hcard,hstar]
    have hr := rest_pos_iff.mpr hanti
    have hparts := parts_card (α:=α)
    have ht := t_pos (α:=α) (by omega)
    have strict : (Fintype.card α:ℝ)<score q α := by
      by_cases ht1 : t α=1
      · have hrn : r α<n := by omega
        have hR := (ih (r α) hrn (Rem α) (rem_card (α:=α))).1
        exact unique_min_step hq1 ht1 hr (by simpa only [rem_card] using hR)
      · by_cases hlarge : 4≤t α ∨ t α=2 ∧ 6≤r α ∨ t α=3 ∧ 3≤r α
        · exact score_large_cases hq.le hr hlarge
        · have ht23 : t α=2 ∨ t α=3 := by omega
          by_cases hchain : ChainRest α
          · rcases ht23 with h2|h3
            · have h5 : r α≤5 := by omega
              exact score_transfer_strict hp0 hpq (two_chain_strict hchain h2 (by omega) h5)
            · have hR : r α≤2 := by omega
              by_cases hf : FullPred α
              · have hr2 : r α=2 := by
                  by_contra! h
                  have hr1 : r α=1 := by omega
                  exact hstar (star_of_full h3 hr1 hf)
                exact score_transfer_strict hp0 hpq (three_full_two_strict hchain hf h3 hr2)
              · exact score_transfer_strict hp0 hpq (three_small_strict hchain h3 (by omega) hR hf)
          · have h2 : 2≤r α := by
              by_contra! h
              exact hchain (chain_if_small (by omega))
            exact score_nonchain_cases hq.le h2 ht23 hchain
    rw [hn] at strict
    exact ⟨strict.le,by simp [hanti,hstar,strict.ne']⟩

theorem sharp_at_root (q : ℝ) (hq : p1<q) (hroot : pol q=0)
    (α : Type u) [Fintype α] [PartialOrder α] :
    (Fintype.card α:ℝ)≤score q α ∧
    (score q α=Fintype.card α ↔ Anti α ∨ Star α) :=
  sharp_at_root_aux q hq hroot _ α rfl

def PosetUniversal (q : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],(Fintype.card α:ℝ)≤score q α

theorem poset_optimal {q0 q : ℝ} (hq0 : p1<q0) (hroot : pol q0=0) (hq : 1<q) :
    PosetUniversal q ↔ q0≤q := by
  have hp0 : 1<q0 := by unfold p1 at hq0; linarith
  constructor
  · intro H
    let A := Fan 3 1
    have hstar : Star A := star_of_full (Fan.count_min (m:=3) (by decide) 1)
      (Fan.count_rest (m:=3) (by decide) 1) (Fan.full (m:=3) (by decide) 1)
    have hh := H A
    rw [star_score hstar,star_card hstar] at hh
    exact (star_base_iff hp0 hroot hq).mp (by norm_num at hh ⊢; exact hh)
  · intro he α _ _
    exact score_transfer hp0 he (sharp_at_root q0 hq0 hroot α).1

theorem size_conditional (α : Type u) [Fintype α] [PartialOrder α]
    {q : ℝ} (hn : 2≤Fintype.card α) (hq : (Fintype.card α:ℝ)^(1/((Fintype.card α:ℝ)-1))≤q) :
    (Fintype.card α:ℝ)≤score q α := by
  have ht := t_pos (α:=α) (by omega)
  have hc := parts_card (α:=α)
  have hq1 : 1≤q := by
    have hn' : (1:ℝ)<Fintype.card α := by exact_mod_cast (show 1<Fintype.card α by omega)
    exact (Real.one_le_rpow hn'.le (by positivity)).trans hq
  have H := upper_scalar hn (show 1≤t α by omega) (show t α≤Fintype.card α by omega) hq
  have he : Fintype.card α-t α=r α := by omega
  rw [he] at H
  exact H.trans ((min_lower hq1).trans (by rw [score_split]; apply le_add_of_nonneg_right; exact Finset.sum_nonneg fun _ _=>zpow_nonneg (by linarith) _))

end DS
