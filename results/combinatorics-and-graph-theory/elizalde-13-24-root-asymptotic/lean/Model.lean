import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
open scoped BigOperators
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

abbrev Perm (n:ℕ):= Equiv.Perm (Fin n)

/-- The permutation is read as the position map, i.e. inverse of the
usual word of values in consecutive positions. -/
def Next {n:ℕ} (p:Perm n) (a b:Fin n):Prop :=
  (p a).val+1=(p b).val

def Avoids {n:ℕ} (p:Perm n):Prop :=
  ∀ a b c d:Fin n, a<b→b<c→c<d→Next p a c→Next p b d→p c<p b→False

abbrev Avoider (n:ℕ):={p:Perm n // Avoids p}
def A (n:ℕ):ℕ:=Fintype.card (Avoider n)

lemma next_lt {n:ℕ} {p:Perm n} {a b:Fin n} (h:Next p a b):p a<p b:=by
  change (p a).val+1=(p b).val at h
  exact Fin.lt_iff_val_lt_val.mpr (by omega)

lemma next_no_middle {n:ℕ} {p:Perm n} {a b:Fin n} (h:Next p a b) (c:Fin n):
    ¬(p a<p c ∧ p c<p b):=by
  rintro ⟨h1,h2⟩
  change (p a).val+1=(p b).val at h
  change (p a).val<(p c).val at h1
  change (p c).val<(p b).val at h2
  omega

lemma next_of_no_middle {n:ℕ} {p:Perm n} {a b:Fin n} (h:p a<p b)
    (hmid:∀ c:Fin n,¬(p a<p c ∧ p c<p b)):Next p a b:=by
  by_contra! hn
  unfold Next at hn
  have hh:(p a).val+1<(p b).val:=by
    change (p a).val<(p b).val at h
    omega
  let j:Fin n:=⟨(p a).val+1,hh.trans (p b).isLt⟩
  have hj:=hmid (p.symm j)
  rw [Equiv.apply_symm_apply] at hj
  exact hj ⟨Fin.lt_iff_val_lt_val.mpr (by simp [j]),hh⟩

/-- The literal same avoidance condition in the conventional word
representation, quantified over consecutive position pairs. -/
def WordAvoids {n:ℕ} (w:Perm n):Prop:=
  ∀ i i' j j':Fin n,i.val+1=i'.val→j.val+1=j'.val→i'<j→
    w i<w j→w j<w i'→w i'<w j'→False

theorem avoids_iff_word {n:ℕ} (p:Perm n):Avoids p↔WordAvoids p.symm:=by
  constructor
  · intro h i i' j j' h1 h2 hj ha hb hc
    exact h _ _ _ _ ha hb hc (by simp [Next,h1]) (by simp [Next,h2]) (by simpa using hj)
  · intro h a b c d hab hbc hcd h1 h2 hj
    exact h (p a) (p c) (p b) (p d) h1 h2 hj (by simpa using hab)
      (by simpa using hbc) (by simpa using hcd)

lemma reverse_avoids (n:ℕ):Avoids (Fin.revPerm (n:=n)):=by
  intro a b c d hab hbc hcd h1 h2 h3
  have h:=next_lt h1
  have he:a<c:=hab.trans hbc
  simpa using (not_lt_of_gt (Fin.rev_lt_rev.mpr he)) h

lemma A_pos (n:ℕ):0<A n:=by
  unfold A
  exact Fintype.card_pos_iff.mpr ⟨⟨Fin.revPerm,reverse_avoids n⟩⟩

lemma A_le_factorial (n:ℕ):A n≤n.factorial:=by
  unfold A
  simpa [Fintype.card_perm] using (Fintype.card_subtype_le (Avoids (n:=n)))

/-- Pair-rank comparability event in the note. -/
def GoodRanks {r:ℕ} (α β:Perm r):Prop:=
  ∀ i j:Fin r,i<j→α i<α j→β i<β j→False

abbrev RankPair (r:ℕ):={ab:Perm r×Perm r // GoodRanks ab.1 ab.2}
def Gcount (r:ℕ):ℕ:=Fintype.card (RankPair r)

lemma Gcount_pos (r:ℕ):0<Gcount r:=by
  unfold Gcount
  refine Fintype.card_pos_iff.mpr ⟨⟨(Equiv.refl _,Fin.revPerm),?_⟩⟩
  intro i j hi ha hb
  exact (not_lt_of_ge (Fin.rev_lt_rev.mpr hi).le) hb

/-- Reversing the values of β converts the event exactly to inclusion
of inversion sets in α, i.e. to the prior weak Bruhat order count. -/
def InvIncluded {r:ℕ} (α β:Perm r):Prop:=
  ∀ i j:Fin r,i<j→β j<β i→α j<α i

lemma goodRanks_inv {r:ℕ} (α β:Perm r):GoodRanks α β↔
    InvIncluded α (β.trans Fin.revPerm):=by
  constructor
  · intro h i j hij hβ
    have hβ':β i<β j:=Fin.rev_lt_rev.mp hβ
    rcases lt_trichotomy (α j) (α i) with hα|he|hα
    · exact hα
    · exact False.elim ((ne_of_gt hij) (α.injective he))
    · exact False.elim (h i j hij hα hβ')
  · intro h i j hij hα hβ
    exact (not_lt_of_gt hα) (h i j hij (Fin.rev_lt_rev.mpr hβ))

#print axioms avoids_iff_word
#print axioms A_pos
#print axioms goodRanks_inv
end Elizalde
