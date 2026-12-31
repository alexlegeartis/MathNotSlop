import Pairing

namespace FHT
open Finset
noncomputable section

/-- An actual involutive permutation of the finite ordered set. An involutive
function is automatically a bijection. We index positions from zero. -/
abbrev Inv (n : ℕ) := {p : Fin n → Fin n // Function.Involutive p}

def asPermutation {n : ℕ} (p : Inv n) : Equiv.Perm (Fin n) :=
  ⟨p.1,p.1,p.2,p.2⟩

def PrefixAt {n : ℕ} (k : Fin (n+1)) (p : Inv n) : Prop :=
  ∀ x : Fin n, x < p.1 x ↔ x.val < k.val

abbrev StructuredAt {n : ℕ} (k : Fin (n+1)) :=
  {p : Inv n // PrefixAt k p}
abbrev Structured (n : ℕ) := {p : Inv n // ∃ k : Fin (n+1), PrefixAt k p}

def leftPos {n : ℕ} (k : Fin (n+1)) (i : Fin k.val) : Fin n :=
  ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩
def rightPos {n : ℕ} (k : Fin (n+1)) (j : Fin (n-k.val)) : Fin n :=
  ⟨n-1-j.val, by have := j.isLt; omega⟩
def rightIndex {n : ℕ} (k : Fin (n+1)) (x : Fin n) (hx : k.val ≤ x.val) : Fin (n-k.val) :=
  ⟨n-1-x.val, by have := x.isLt; omega⟩

@[simp] theorem leftPos_val {n : ℕ} (k : Fin (n+1)) (i : Fin k.val) :
    (leftPos k i).val = i.val := rfl
@[simp] theorem rightPos_val {n : ℕ} (k : Fin (n+1)) (j : Fin (n-k.val)) :
    (rightPos k j).val = n-1-j.val := rfl

theorem rightPos_ge {n : ℕ} (k : Fin (n+1)) (j : Fin (n-k.val)) :
    k.val ≤ (rightPos k j).val := by
  have := j.isLt
  simp only [rightPos_val]
  omega

@[simp] theorem rightIndex_rightPos {n : ℕ} (k : Fin (n+1)) (j : Fin (n-k.val))
    (h : k.val ≤ (rightPos k j).val) : rightIndex k (rightPos k j) h = j := by
  apply Fin.ext
  change n-1-(n-1-j.val)=j.val
  have := j.isLt
  omega

@[simp] theorem rightPos_rightIndex {n : ℕ} (k : Fin (n+1)) (x : Fin n)
    (h : k.val ≤ x.val) : rightPos k (rightIndex k x h) = x := by
  apply Fin.ext
  change n-1-(n-1-x.val)=x.val
  have := x.isLt
  omega

theorem left_lt_right {n : ℕ} (k : Fin (n+1)) (i : Fin k.val) (j : Fin (n-k.val)) :
    leftPos k i < rightPos k j := by
  have := rightPos_ge k j
  have := i.isLt
  change i.val < (rightPos k j).val
  omega

/-- Pair every left position with its designated right position. An unused
tail position is fixed. -/
def pairingFn {n : ℕ} {k : Fin (n+1)} (e : Fin k.val ↪ Fin (n-k.val))
    (x : Fin n) : Fin n := by
  classical
  exact if hx : x.val < k.val then rightPos k (e ⟨x.val,hx⟩)
    else if h : ∃ i, e i = rightIndex k x (Nat.le_of_not_gt hx) then
      leftPos k (Classical.choose h)
    else x

@[simp] theorem pairingFn_left {n : ℕ} {k : Fin (n+1)}
    (e : Fin k.val ↪ Fin (n-k.val)) (i : Fin k.val) :
    pairingFn e (leftPos k i) = rightPos k (e i) := by
  unfold pairingFn
  rw [dif_pos (show (leftPos k i).val < k.val from i.isLt)]
  rfl

theorem pairingFn_matched {n : ℕ} {k : Fin (n+1)}
    (e : Fin k.val ↪ Fin (n-k.val)) (i : Fin k.val) :
    pairingFn e (rightPos k (e i)) = leftPos k i := by
  unfold pairingFn
  have hx : ¬ (rightPos k (e i)).val < k.val := Nat.not_lt_of_ge (rightPos_ge k (e i))
  rw [dif_neg hx]
  simp only [rightIndex_rightPos]
  have h : ∃ a, e a = e i := ⟨i,rfl⟩
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

theorem pairingFn_free {n : ℕ} {k : Fin (n+1)}
    (e : Fin k.val ↪ Fin (n-k.val)) (j : Fin (n-k.val)) (h : ¬ ∃ i, e i = j) :
    pairingFn e (rightPos k j) = rightPos k j := by
  unfold pairingFn
  have hx : ¬ (rightPos k j).val < k.val := Nat.not_lt_of_ge (rightPos_ge k j)
  rw [dif_neg hx]
  simp [h]

theorem pairingFn_involutive {n : ℕ} {k : Fin (n+1)}
    (e : Fin k.val ↪ Fin (n-k.val)) : Function.Involutive (pairingFn e) := by
  intro x
  by_cases hx : x.val < k.val
  · let i : Fin k.val := ⟨x.val,hx⟩
    have ex : x = leftPos k i := rfl
    rw [ex,pairingFn_left,pairingFn_matched]
  · let j := rightIndex k x (Nat.le_of_not_gt hx)
    have ex : x = rightPos k j := (rightPos_rightIndex k x _).symm
    rw [ex]
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,hi⟩ := h
      rw [← hi,pairingFn_matched,pairingFn_left]
    · rw [pairingFn_free e j h,pairingFn_free e j h]

theorem pairingFn_prefix {n : ℕ} {k : Fin (n+1)}
    (e : Fin k.val ↪ Fin (n-k.val)) : PrefixAt k ⟨pairingFn e,pairingFn_involutive e⟩ := by
  intro x
  by_cases hx : x.val < k.val
  · let i : Fin k.val := ⟨x.val,hx⟩
    have ex : x = leftPos k i := rfl
    change x < pairingFn e x ↔ x.val < k.val
    rw [ex,pairingFn_left]
    exact ⟨fun _ => hx,fun _ => left_lt_right k i (e i)⟩
  · let j := rightIndex k x (Nat.le_of_not_gt hx)
    have ex : x = rightPos k j := (rightPos_rightIndex k x _).symm
    change x < pairingFn e x ↔ x.val < k.val
    refine iff_of_false ?_ hx
    rw [ex]
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,hi⟩ := h
      rw [← hi,pairingFn_matched]
      exact not_lt_of_ge (le_of_lt (left_lt_right k i (e i)))
    · rw [pairingFn_free e j h]
      exact lt_irrefl _

def decodePairing {n : ℕ} (k : Fin (n+1)) (e : Fin k.val ↪ Fin (n-k.val)) :
    StructuredAt k :=
  ⟨⟨pairingFn e,pairingFn_involutive e⟩,pairingFn_prefix e⟩

theorem partner_ge {n : ℕ} {k : Fin (n+1)} (p : StructuredAt k) (i : Fin k.val) :
    k.val ≤ (p.1.1 (leftPos k i)).val := by
  have h : leftPos k i < p.1.1 (leftPos k i) := (p.2 _).2 i.isLt
  have h' : ¬ p.1.1 (leftPos k i) < p.1.1 (p.1.1 (leftPos k i)) := by
    rw [p.1.2]
    exact not_lt_of_ge (le_of_lt h)
  exact Nat.le_of_not_gt (fun hf => h' ((p.2 _).2 hf))

/-- Recover the target of each initial left endpoint. -/
def encodePairing {n : ℕ} (k : Fin (n+1)) (p : StructuredAt k) :
    Fin k.val ↪ Fin (n-k.val) where
  toFun i := rightIndex k (p.1.1 (leftPos k i)) (partner_ge p i)
  inj' := by
    intro i j h
    have hh := congrArg (rightPos k) h
    simp only [rightPos_rightIndex] at hh
    exact Fin.ext (congrArg (fun z : Fin n => z.val) (p.1.2.injective hh))

@[simp] theorem encodePairing_decode {n : ℕ} (k : Fin (n+1))
    (e : Fin k.val ↪ Fin (n-k.val)) : encodePairing k (decodePairing k e) = e := by
  apply Function.Embedding.ext
  intro i
  change rightIndex k (pairingFn e (leftPos k i)) (partner_ge (decodePairing k e) i) = e i
  simp

theorem decodePairing_encode {n : ℕ} (k : Fin (n+1)) (p : StructuredAt k) :
    decodePairing k (encodePairing k p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change pairingFn (encodePairing k p) x = p.1.1 x
  by_cases hx : x.val < k.val
  · let i : Fin k.val := ⟨x.val,hx⟩
    have ex : x = leftPos k i := rfl
    rw [ex,pairingFn_left]
    exact rightPos_rightIndex k _ (partner_ge p i)
  · let j := rightIndex k x (Nat.le_of_not_gt hx)
    have ex : x = rightPos k j := (rightPos_rightIndex k x _).symm
    by_cases h : ∃ i, encodePairing k p i = j
    · obtain ⟨i,hi⟩ := h
      have hh : p.1.1 (leftPos k i) = x := by
        have h' := congrArg (rightPos k) hi
        change rightPos k (rightIndex k (p.1.1 (leftPos k i)) (partner_ge p i)) = rightPos k j at h'
        rwa [rightPos_rightIndex, ← ex] at h'
      rw [ex, ← hi, pairingFn_matched, hi, ← ex, ← hh, p.1.2]
    · rw [ex,pairingFn_free _ _ h,← ex]
      by_contra hne
      have hns : ¬ x < p.1.1 x := fun hlt => hx ((p.2 x).mp hlt)
      have hlt : p.1.1 x < x := lt_of_le_of_ne (le_of_not_gt hns) (Ne.symm hne)
      have hs : p.1.1 x < p.1.1 (p.1.1 x) := by rwa [p.1.2]
      let i : Fin k.val := ⟨(p.1.1 x).val,(p.2 _).mp hs⟩
      have ei : leftPos k i = p.1.1 x := rfl
      apply h
      refine ⟨i,?_⟩
      change rightIndex k (p.1.1 (leftPos k i)) (partner_ge p i) = j
      apply Fin.ext
      change n-1-(p.1.1 (leftPos k i)).val = n-1-x.val
      rw [ei,p.1.2]

def pairingFiberEquiv {n : ℕ} (k : Fin (n+1)) :
    (Fin k.val ↪ Fin (n-k.val)) ≃ StructuredAt k :=
  ⟨decodePairing k,encodePairing k,encodePairing_decode k,decodePairing_encode k⟩

theorem prefix_unique {n : ℕ} {k l : Fin (n+1)} {p : Inv n}
    (hk : PrefixAt k p) (hl : PrefixAt l p) : k=l := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let x : Fin n := ⟨k.val, by have := l.isLt; omega⟩
    have hx : x.val < l.val := hlt
    have H := (hk x).mp ((hl x).mpr hx)
    exact (lt_irrefl k.val) H
  · let x : Fin n := ⟨l.val, by have := k.isLt; omega⟩
    have hx : x.val < k.val := hgt
    have H := (hl x).mp ((hk x).mpr hx)
    exact (lt_irrefl l.val) H

/-- Forgetting the cut is reversible because the set of smaller endpoints
uniquely determines it. -/
def forgetCut (n : ℕ) : (Σ k : Fin (n+1), StructuredAt k) ≃ Structured n := by
  let f : (Σ k : Fin (n+1), StructuredAt k) → Structured n :=
    fun p => ⟨p.2.1, ⟨p.1,p.2.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨k,p⟩ ⟨l,q⟩ h
    have hp : p.1 = q.1 := congrArg Subtype.val h
    have hk : PrefixAt l p.1 := hp ▸ q.2
    have e := prefix_unique p.2 hk
    subst l
    have : p = q := Subtype.ext hp
    subst q
    rfl
  · rintro ⟨p,⟨k,hk⟩⟩
    exact ⟨⟨k,⟨p,hk⟩⟩,rfl⟩

def tilingStructuredEquiv (n : ℕ) : Tiling n ≃ Structured n :=
  (tilingPairEquiv n).trans ((Equiv.sigmaCongrRight pairingFiberEquiv).trans (forgetCut n))

end
end FHT
