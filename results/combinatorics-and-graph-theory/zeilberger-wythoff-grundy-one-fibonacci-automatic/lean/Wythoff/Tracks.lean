import Wythoff.PairChecks
import Wythoff.Numbers

namespace Wythoff
noncomputable section

/-- Digit runs with arbitrary common leading zero padding. -/
inductive Run : Nat → Nat → Nat → Prop where
  | root : Run 0 0 0
  | step {x y p u v} : Run x y p → u < width (Q x) → v < width (Q y) →
      Run (S x+u) (S y+v) (delta p u v)

private theorem digit_lt {x b : Nat} (h : b < width (Q x)) : b < 2 :=
  Nat.lt_of_lt_of_le h (row_ok (q_lt x)).2.1

private theorem split_digit {x y u v : Nat} (h : S x+u = S y+v)
    (hu : u < width (Q x)) (hv : v < width (Q y)) : x = y ∧ u = v := by
  by_cases e : x = y
  · subst y; omega
  by_cases hl : x < y
  · have ht := S_grows (show x+1 ≤ y by omega)
    rw [S_step] at ht
    omega
  · have ht := S_grows (show y+1 ≤ x by omega)
    rw [S_step] at ht
    omega

private theorem flip_f (p : Nat) : final (flip p) = final p := by
  by_cases h : p < 825
  · have := checked flips h
    simp only [flipTest, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.2
  · simp [flip,h,final]

private theorem flip_d {p x y : Nat} (hx : x < 2) (hy : y < 2) :
    delta (flip p) y x = flip (delta p x y) := by
  by_cases h : p < 825
  · have := checked flips h
    simp only [flipTest, Bool.and_eq_true] at this
    exact beq_iff_eq.mp (checked (checked this.2 hx) hy)
  · simp [flip,h,delta]

theorem Run.swap {x y p : Nat} (h : Run x y p) : Run y x (flip p) := by
  induction h with
  | root => exact Run.root
  | step _ hu hv ih =>
    rw [← flip_d (digit_lt hu) (digit_lt hv)]
    exact ih.step hv hu

private theorem slot_final {i k : Nat} (hi : i < zones) (hk : k < size i)
    (h : final (slot i k) = true) : k = accepting i := by
  have hv := checked (checked zones_ok hi) hk
  simp only [Bool.and_eq_true, h, Bool.not_true, Bool.false_or, beq_iff_eq] at hv
  exact hv.1

private theorem slot_step {i k x y : Nat} (hi : i < zones) (hk : k < size i)
    (hx : x < 2) (hy : y < 2) (h : delta (slot i k) x y < 825) :
    nextZone i x < zones ∧ target i x k y < size (nextZone i x) ∧
    slot (nextZone i x) (target i x k y) = delta (slot i k) x y ∧
    source i x (target i x k y) = 2*k+y := by
  have hv := checked (checked zones_ok hi) hk
  simp only [Bool.and_eq_true] at hv
  have he := checked (checked hv.2 hx) hy
  simp only [edgeTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  omega

/-- Equal numerical second inputs imply equal states. In live states,
equal slots imply equal second inputs. -/
private def Agree (y z p q : Nat) : Prop :=
  (y = z → p = q) ∧ (p < 825 → q < 825 →
    ∃ i k l, i < zones ∧ k < size i ∧ l < size i ∧ slot i k = p ∧ slot i l = q ∧
      (k = l → y = z))

private theorem start : Agree 0 0 0 0 := by
  exact ⟨fun _ => rfl,fun _ _ => ⟨0,0,0,by decide,by decide,by decide,rfl,rfl,fun _ => rfl⟩⟩

private theorem Agree.symm {y z p q} (h : Agree y z p q) : Agree z y q p := by
  refine ⟨fun e => (h.1 e.symm).symm,fun hq hp => ?_⟩
  obtain ⟨i,k,l,hi,hk,hl,a,b,e⟩ := h.2 hp hq
  exact ⟨i,l,k,hi,hl,hk,b,a,fun eq => (e eq.symm).symm⟩

private theorem live {p u v : Nat} (h : delta p u v < 825) : p < 825 := by
  unfold delta at h
  split at h <;> omega

private theorem Agree.step {y z p q u v w : Nat} (h : Agree y z p q) (hu : u < 2)
    (hv : v < width (Q y)) (hw : w < width (Q z)) :
    Agree (S y+v) (S z+w) (delta p u v) (delta q u w) := by
  constructor
  · intro e
    obtain ⟨e1,e2⟩ := split_digit e hv hw
    rw [h.1 e1,e2]
  intro hp hq
  obtain ⟨i,k,l,hi,hk,hl,rfl,rfl,e⟩ := h.2 (live hp) (live hq)
  have hv' := digit_lt hv
  have hw' := digit_lt hw
  obtain ⟨hi',hk',a,sa⟩ := slot_step hi hk hu hv' hp
  obtain ⟨_,hl',b,sb⟩ := slot_step hi hl hu hw' hq
  refine ⟨_,_,_,hi',hk',hl',a,b,fun he => ?_⟩
  rw [he] at sa
  rw [e (by omega),show v = w by omega]

private theorem agree_zero {x y p : Nat} (h : Run x y p) (hx : x = 0) : Agree 0 y 0 p := by
  induction h with
  | root => exact start
  | @step x y p u v h hu hv ih =>
    have := S_ge x
    have he : u = 0 := by omega
    subst u
    have h0 : 0 < width (Q 0) := (row_ok (q_lt 0)).1
    have e := (ih (by omega)).step (by decide : 0 < 2) h0 hv
    rw [S_zero] at e
    exact e

private theorem agree {x y p z q : Nat} (h : Run x y p) (g : Run x z q) : Agree y z p q := by
  suffices aux : ∀ s t r, Run s t r → x = s → Agree y t p r from aux _ _ _ g rfl
  clear g
  induction h with
  | root => exact fun _ _ _ g e => agree_zero g e.symm
  | @step x y p u v h hu hv ih =>
    intro s t r g e
    cases g with
    | root => exact (agree_zero (h.step hu hv) e).symm
    | step g ha hb =>
      obtain ⟨e1,e2⟩ := split_digit e hu ha
      subst_vars
      exact (ih _ _ _ g rfl).step (digit_lt hu) hv hb

theorem Run.unique {x y p q} (h : Run x y p) (g : Run x y q) : p = q := (agree h g).1 rfl

theorem Run.functional {x y z p q} (h : Run x y p) (g : Run x z q)
    (hp : final p = true) (hq : final q = true) : y = z := by
  have hpl : p < 825 := by have hh := hp; simp [final] at hh; exact hh.1
  have hr : q < 825 := by have hh := hq; simp [final] at hh; exact hh.1
  obtain ⟨i,k,l,hi,hk,hl,rfl,rfl,e⟩ := (agree h g).2 hpl hr
  exact e ((slot_final hi hk hp).trans (slot_final hi hl hq).symm)

def Accept (x y : Nat) := ∃ p, Run x y p ∧ final p = true

theorem Accept.swap {x y} (h : Accept x y) : Accept y x := by
  obtain ⟨p,h,hp⟩ := h
  exact ⟨_,h.swap,(flip_f p).trans hp⟩

end
end Wythoff
