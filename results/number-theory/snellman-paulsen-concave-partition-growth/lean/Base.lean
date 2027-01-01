import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
open scoped BigOperators
namespace SP
noncomputable section

abbrev V := ℕ × ℕ
def positive (v : V) : Prop := 0<v.1 ∧ 0<v.2
def before (v w : V) : Prop := v.1*w.2 < w.1*v.2
instance (v w : V) : Decidable (before v w) := inferInstanceAs (Decidable (_ < _))
instance (v : V) : Decidable (positive v) := inferInstanceAs (Decidable (_ ∧ _))
def Valid (S : Finset V) : Prop :=
  (∀ v∈S,positive v) ∧ ∀ v∈S,∀ w∈S,v≠w → before v w ∨ before w v
lemma valid_subset {S T : Finset V} (h : Valid S) (hT : T⊆S) : Valid T :=
  ⟨fun v hv=>h.1 v (hT hv),fun v hv w hw he=>h.2 v (hT hv) w (hT hw) he⟩
lemma before_irrefl (v : V) : ¬before v v := lt_irrefl _
lemma before_asymm {v w : V} (h : before v w) : ¬before w v := lt_asymm h

def sumA (S : Finset V) : ℕ := ∑ v∈S,v.1
def sumB (S : Finset V) : ℕ := ∑ v∈S,v.2
def pref (S : Finset V) (v : V) : ℕ := ∑ w∈S.filter (fun w=>before w v),w.1
def tailB (S : Finset V) (v : V) : ℕ := ∑ w∈S.filter (before v),w.2
def blockcol (v : V) (i : ℕ) : ℕ :=
  ⌈ (v.2:ℝ)*((v.1:ℝ)-(i:ℝ))/(v.1:ℝ) ⌉₊
def block (v : V) : ℕ := ∑ i∈Finset.range v.1,blockcol v i
def cross (S : Finset V) : ℕ := ∑ v∈S,∑ w∈S,if before v w then v.1*w.2 else 0
def mass (S : Finset V) : ℕ := (∑ v∈S,block v)+cross S
def cost2 (S : Finset V) : ℕ := ∑ v∈S,∑ w∈S,min (v.1*w.2) (w.1*v.2)
/-- The actual integer column height of the concatenated chain.  Distinct
slopes order the nonoverlapping blocks by their cumulative preceding width. -/
def column (S : Finset V) (i : ℕ) : ℕ :=
  ∑ v∈S,if (pref S v ≤ i ∧ i < pref S v + v.1) then tailB S v+blockcol v (i-pref S v) else 0

/-- Literal source criterion, Snellman–Paulsen Lemma 2.1 (4).
We index the first part by 0 and multiply through by the positive k−i.
The finite support is exactly the finite-partition condition. -/
def Concave (v : ℕ→₀ℕ) : Prop :=
  Antitone v ∧ ∀ i j k : ℕ,i<j → j<k →
    v j*(k-i)<(k-i)+v i*(k-j)+v k*(j-i)
abbrev Part := {v : ℕ→₀ℕ // Concave v}
def size (p : Part) : ℕ := ∑ i∈p.val.support,p.val i
abbrev Parts (n : ℕ) := {p : Part // size p=n}
def pc (n : ℕ) : ℕ := Nat.card (Parts n)
/-- Classical exact lattice-block encoding (Crispin Quiñonez 2002,
Thm 3.8, Eq. (3.3), after merging equal slopes; source criterion above).
The column formula is the translated single-block boundary, not a
claim about an asymptotic or a colength estimate.  Transpose the axes
so that column heights list the parts of the partition. -/
structure ChainPrior where
  e : {S : Finset V // Valid S} ≃ Part
  shape : ∀ (S : {S : Finset V // Valid S}) i, (e S).val i=column S.val i

end
end SP
