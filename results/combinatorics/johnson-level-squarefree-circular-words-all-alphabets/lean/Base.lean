import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open List
namespace Johnson

-- Actual circular words: a split into two lists is cut and rejoined in
-- reverse order, and a square is a nonempty repeated contiguous factor.
def CSF {α : Type*} (w : List α) : Prop :=
  ∀ a b u : List α, w=a++b → u≠[] → ¬ (u++u) <:+: (b++a)

def Level {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ a b : α, w.count a ≤ w.count b+1

def allowedCore (n : ℕ) : Prop :=
  n≠5 ∧ n≠7 ∧ n≠9 ∧ n≠10 ∧ n≠14 ∧ n≠17

-- Currie–Johnson, arXiv:2005.06235v4, Main Theorem (p.2, proof §8 p.22).
-- The actual alphabet is Fin 3; counts include any absent letters.
def TernaryExistence : Prop :=
  ∀ n : ℕ, 0<n → allowedCore n →
    ∃ w : List (Fin 3), w.length=n ∧ Level w ∧ CSF w

theorem csf_iff_rotations {α : Type*} (w : List α) :
    CSF w ↔ ∀ (i : ℕ) (u : List α), u≠[] → ¬ (u++u) <:+: w.rotate i := by
  constructor
  · intro h i u hu
    rw [List.rotate_eq_drop_append_take_mod]
    exact h (w.take (i%w.length)) (w.drop (i%w.length)) u (List.take_append_drop _ _).symm hu
  · intro h a b u hw hu
    have e : w.rotate a.length=b++a := by rw [hw,List.rotate_append_length_eq]
    rw [←e]
    exact h a.length u hu

theorem csf_of_prefix_test {α : Type*} (w : List α)
    (test : ∀ i : ℕ,∀ u : List α,u≠[] → ¬ (u++u) <+: w.rotate i) : CSF w := by
  apply (csf_iff_rotations w).2
  intro i u hu h
  obtain ⟨p,s,he⟩ := h
  have he' : p++((u++u)++s)=w.rotate i := by simpa only [List.append_assoc] using he
  have H : w.rotate (i+p.length) = ((u++u)++s)++p := by
    rw [←List.rotate_rotate,←he',List.rotate_append_length_eq]
  exact test (i+p.length) u hu ⟨s++p,by rw [H]; simp only [List.append_assoc]⟩

theorem csf_nodup {α : Type*} {w : List α} (hw : w.Nodup) : CSF w := by
  intro a b u hab hu hfac
  have hnd : (b++a).Nodup := List.nodup_append_comm.mp (hab ▸ hw)
  have hn := hfac.nodup hnd
  obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil hu
  have hm : x∈u := by rw [hx]; simp
  exact (List.nodup_append.mp hn).2.2 x hm x hm rfl

theorem csf_equiv {α β : Type*} (e : α ≃ β) {w : List α} (h : CSF w) :
    CSF (w.map e) := by
  intro a b u hab hu hf
  have he := congrArg (List.map e.symm) hab
  have hsplit : w=a.map e.symm++b.map e.symm := by
    simpa [List.map_map,Function.comp_def] using he
  have hu' : u.map e.symm≠[] := by simpa using hu
  have hs : (u.map e.symm++u.map e.symm) <:+: (b.map e.symm++a.map e.symm) := by
    obtain ⟨p,s,he'⟩ := hf
    refine ⟨p.map e.symm,s.map e.symm,?_⟩
    simpa only [List.map_append] using congrArg (List.map e.symm) he'
  exact h _ _ _ hsplit hu' hs

end Johnson
