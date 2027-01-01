import Split
import Arithmetic
noncomputable section
namespace T13
open Nat
variable (G : Type*) [Group G] [Fintype G]
-- Tărnăuceanu's generalized totient: exact finite count.
def maxOrderSet : Finset G :=
  Finset.univ.filter (fun g : G => orderOf g = Monoid.exponent G)
def phi : ℕ := (maxOrderSet G).card

variable (C H : Type*) [CommGroup C] [Group H] [Fintype C] [Fintype H] [IsCyclic C]

def genPairs : Finset (C × H) :=
  (Finset.univ.filter (fun c : C => orderOf c = Fintype.card C)) ×ˢ Finset.univ

lemma exponent_product (hd : Monoid.exponent H ∣ Fintype.card C) :
    Monoid.exponent (C × H) = Fintype.card C := by
  rw [Monoid.exponent_prod, IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card]
  exact Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl hd) (Nat.dvd_lcm_left _ _)

lemma genPairs_card :
    (genPairs C H).card = (Fintype.card C).totient * Fintype.card H := by
  rw [genPairs, Finset.card_product, IsCyclic.card_orderOf_eq_totient dvd_rfl, Finset.card_univ]

lemma genPairs_subset (hd : Monoid.exponent H ∣ Fintype.card C) :
    genPairs C H ⊆ maxOrderSet (C × H) := by
  intro x hx
  have hc : orderOf x.1 = Fintype.card C := by simpa [genPairs] using hx
  have hdiv : orderOf x.2 ∣ Fintype.card C :=
    dvd_trans (Monoid.order_dvd_exponent _) hd
  simp [maxOrderSet, Prod.orderOf, exponent_product C H hd, hc,
    Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl hdiv) (Nat.dvd_lcm_left _ _)]

lemma strict_subset (hd : Monoid.exponent H ∣ Fintype.card C)
    (S : Strict (Fintype.card C) (Monoid.exponent H)) :
    maxOrderSet (C × H) ⊆ genPairs C H := by
  intro x hx
  have hL : Nat.lcm (orderOf x.1) (orderOf x.2) = Fintype.card C := by
    simpa [maxOrderSet, Prod.orderOf, exponent_product C H hd] using hx
  have hm : Fintype.card C ≠ 0 := Fintype.card_ne_zero
  have hE : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have K := strict_forces_full hm hE (orderOf_pos x.1).ne' (orderOf_pos x.2).ne'
    (orderOf_dvd_card (x := x.1)) (Monoid.order_dvd_exponent x.2) S hL
  simpa [genPairs, K]

lemma exists_cyclic_order {d : ℕ} (h : d ∣ Fintype.card C) (hd : 0 < d) :
    ∃ c : C, orderOf c = d := by
  have hcard := IsCyclic.card_orderOf_eq_totient (α := C) h
  have hpos : 0 < (Finset.univ.filter (fun c : C => orderOf c = d)).card := by
    rw [hcard]; exact Nat.totient_pos.2 hd
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

lemma extra_pair (hd : Monoid.exponent H ∣ Fintype.card C)
    (S : ¬ Strict (Fintype.card C) (Monoid.exponent H)) :
    ∃ x : C × H, x ∈ maxOrderSet (C × H) ∧ x ∉ genPairs C H := by
  have hm : Fintype.card C ≠ 0 := Fintype.card_ne_zero
  have hE : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
  obtain ⟨p,hp,pd,_,he⟩ := missing_prime hm hE hd S
  obtain ⟨h,hh⟩ := hp.exists_orderOf_eq_pow_factorization_exponent H
  have hval : (orderOf h).factorization p = (Fintype.card C).factorization p := by
    rw [hh, Nat.factorization_pow_self hp, he]
  have hdiv : orderOf h ∣ Fintype.card C :=
    dvd_trans (Monoid.order_dvd_exponent h) hd
  obtain ⟨hlt,hlcm⟩ := dropPrime (Nat.pos_of_ne_zero hm) hp pd hdiv hval
  have hpos : 0 < Fintype.card C / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pd) hp.pos
  obtain ⟨c,hc⟩ := exists_cyclic_order C (Nat.div_dvd_of_dvd pd) hpos
  refine ⟨(c,h),?_,?_⟩
  · simp [maxOrderSet, Prod.orderOf_mk, exponent_product C H hd, hc, hlcm]
  · simp [genPairs, hc, hlt.ne]

theorem phi_lower (hd : Monoid.exponent H ∣ Fintype.card C) :
    (Fintype.card C).totient * Fintype.card H ≤ phi (C × H) := by
  simpa only [genPairs_card, phi] using Finset.card_le_card (genPairs_subset C H hd)

theorem phi_strict (hd : Monoid.exponent H ∣ Fintype.card C)
    (S : ¬ Strict (Fintype.card C) (Monoid.exponent H)) :
    (Fintype.card C).totient * Fintype.card H < phi (C × H) := by
  have hsub := genPairs_subset C H hd
  obtain ⟨x,hx,hn⟩ := extra_pair C H hd S
  have hss : genPairs C H ⊂ maxOrderSet (C × H) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => hn (e.symm ▸ hx)⟩
  simpa only [genPairs_card,phi] using Finset.card_lt_card hss

theorem phi_eq_iff (hd : Monoid.exponent H ∣ Fintype.card C) :
    phi (C × H) = (Fintype.card C).totient * Fintype.card H ↔
      Strict (Fintype.card C) (Monoid.exponent H) := by
  constructor
  · intro E
    by_contra S
    exact (phi_strict C H hd S).ne' E
  · intro S
    unfold phi
    rw [← genPairs_card C H, le_antisymm (strict_subset C H hd S) (genPairs_subset C H hd)]

-- Main all-group criterion (the complete perfect assumptions are exact hypotheses).
theorem equality_criterion (hp : Perfect H) (hc : Complete H)
    (hd : Monoid.exponent H ∣ Fintype.card C) :
    phi (C × H) = Nat.card (MulAut (C × H)) ↔
      Strict (Fintype.card C) (Monoid.exponent H) := by
  rw [card_aut_prod (C := C) hp hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact phi_eq_iff C H hd
end T13
