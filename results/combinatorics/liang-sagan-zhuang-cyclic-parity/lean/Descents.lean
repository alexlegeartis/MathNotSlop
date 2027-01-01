import Compatibility

namespace CyclicParity

/-- The characteristic word of cyclic descent positions; a Boolean at
    index i records whether the letter at i exceeds its cyclic successor. -/
def descWord (w : List ℕ) : List Bool :=
  List.zipWith (fun a b => decide (b<a)) w (w.rotate 1)

@[simp] theorem descWord_length (w : List ℕ) : (descWord w).length=w.length := by
  simp [descWord]

theorem descWord_rotate (w : List ℕ) (n : ℕ) :
    descWord (w.rotate n) = (descWord w).rotate n := by
  unfold descWord
  rw [List.rotate_rotate, List.zipWith_rotate_distrib _ _ _ _ (by simp),
    List.rotate_rotate, Nat.add_comm n 1]

theorem descWord_rotation {u v : List ℕ} (h : u.IsRotated v) :
    (descWord u).IsRotated (descWord v) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n,(descWord_rotate _ _).symm⟩

theorem descWord_map_local_aux (f : ℕ→ℕ) (u v : List ℕ)
    (h : ∀ a∈u,∀ b∈v, f b<f a ↔ b<a) :
    List.zipWith (fun a b => decide (b<a)) (u.map f) (v.map f) =
    List.zipWith (fun a b => decide (b<a)) u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.map_cons,List.zipWith_cons_cons]
      rw [ih v (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))]
      have H := h a (by simp) b (by simp)
      by_cases hba : b<a
      · simp [hba,H.mpr hba]
      · have hba' : ¬ f b < f a := fun hh => hba (H.mp hh)
        simp [hba,hba']

theorem descWord_order_invariant (f : ℕ→ℕ) (u : List ℕ)
    (h : ∀ a∈u,∀ b∈u, f a<f b ↔ a<b) :
    descWord (u.map f)=descWord u := by
  unfold descWord
  rw [←List.map_rotate]
  exact descWord_map_local_aux f u (u.rotate 1) (fun a ha b hb => h b (List.mem_rotate.mp hb) a ha)

def descProfile (w : List ℕ) : List (List Bool) :=
  w.cyclicPermutations.map descWord

/-- This really is the multiset of all rotated descent-position words. -/
theorem descProfile_eq (w : List ℕ) :
    descProfile w = (descWord w).cyclicPermutations := by
  apply List.ext_getElem
  · unfold descProfile
    rw [List.length_map]
    cases w with
    | nil => rfl
    | cons a w =>
      have H : descWord (a::w) ≠ [] := by
        intro he
        have hh := descWord_length (a::w)
        rw [he] at hh; simp at hh
      rw [List.length_cyclicPermutations_of_ne_nil _ H,descWord_length,
        List.length_cyclicPermutations_cons,List.length_cons]
  · intro i hi hj
    simp only [descProfile] at hi ⊢
    rw [List.getElem_map,List.getElem_cyclicPermutations,List.getElem_cyclicPermutations,descWord_rotate]

/-- Equality of rotation classes is exactly equality of the full
    cyclic descent multisets, with no loss of multiplicity. -/
theorem descent_profile_equiv (u v : List ℕ) :
    (descWord u).IsRotated (descWord v) ↔ (descProfile u).Perm (descProfile v) := by
  rw [descProfile_eq,descProfile_eq]
  constructor
  · intro h; exact h.cyclicPermutations.perm
  · intro h
    exact List.mem_cyclicPermutations_iff.mp (h.mem_iff.mp (List.mem_cyclicPermutations_self _))

def DescentStatistic {α : Type*} (s : List ℕ→α) : Prop :=
  ∀ u v, u.Nodup → v.Nodup → u.length=v.length →
    (descWord u).IsRotated (descWord v) → s u=s v

def witnessA (k : ℕ) : List ℕ := [1,2,4,3,5] ++ List.range' 6 k
def witnessB (k : ℕ) : List ℕ := [1,3,4,2,5] ++ List.range' 6 k

theorem witnessA_nodup (k : ℕ) : (witnessA k).Nodup := by
  unfold witnessA
  apply List.Nodup.append (by decide) (List.nodup_range')
  rw [List.disjoint_left]
  intro a ha hb
  simp at ha
  have hh := (List.mem_range'_1.mp hb).1
  omega

theorem witnessB_nodup (k : ℕ) : (witnessB k).Nodup := by
  unfold witnessB
  apply List.Nodup.append (by decide) (List.nodup_range')
  rw [List.disjoint_left]
  intro a ha hb
  simp at ha
  have hh := (List.mem_range'_1.mp hb).1
  omega

@[simp] theorem witnessA_length (k : ℕ) : (witnessA k).length=5+k := by simp [witnessA] <;> omega
@[simp] theorem witnessB_length (k : ℕ) : (witnessB k).length=5+k := by simp [witnessB] <;> omega

theorem witness_descs (k : ℕ) : descWord (witnessA k)=descWord (witnessB k) := by
  simp [descWord,witnessA,witnessB,List.rotate_cons_succ,List.zipWith]

theorem below_zero {a : ℕ} {l : List ℕ} (h : ∀ b∈l, a≤b) : below a l=0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp [Nat.not_lt_of_ge (h b (by simp)),ih (fun b hb => h b (by simp [hb]))]

theorem inv_append_ordered (u v : List ℕ) (h : ∀ a∈u,∀ b∈v,a≤b) :
    inv (u++v)=inv u+inv v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, inv_cons, below_append]
    rw [below_zero (fun b hb => h a (by simp) b hb),
      ih (fun b hb c hc => h b (by simp [hb]) c hc)]
    omega

theorem witness_inv_A (k : ℕ) : inv (witnessA k)=1+inv (List.range' 6 k) := by
  unfold witnessA
  rw [inv_append_ordered]
  · rfl
  · intro a ha b hb
    simp at ha
    have hh := (List.mem_range'_1.mp hb).1
    omega

theorem witness_inv_B (k : ℕ) : inv (witnessB k)=2+inv (List.range' 6 k) := by
  unfold witnessB
  rw [inv_append_ordered]
  · rfl
  · intro a ha b hb
    simp at ha
    have hh := (List.mem_range'_1.mp hb).1
    omega

theorem witness_signs (k : ℕ) (hk : k%2=0) :
    cycSign (witnessA k)≠cycSign (witnessB k) := by
  have H : (5+k)%2=1 := by omega
  rw [cycSign_eq_linSign_of_odd (by simpa using H),cycSign_eq_linSign_of_odd (by simpa using H)]
  unfold linSign
  rw [witness_inv_A,witness_inv_B]
  split <;> split <;> omega

theorem witnesses_every_odd_length (n : ℕ) (hn : 5≤n) (hodd : n%2=1) :
    ∃ u v : List ℕ, u.Nodup ∧ v.Nodup ∧ u.length=n ∧ v.length=n ∧
      (descWord u).IsRotated (descWord v) ∧ cycSign u≠cycSign v := by
  let k := n-5
  refine ⟨witnessA k,witnessB k,witnessA_nodup k,witnessB_nodup k,?_,?_,?_,?_⟩
  · simp [k] <;> omega
  · simp [k] <;> omega
  · rw [witness_descs]
  · exact witness_signs k (by dsimp [k] <;> omega)

theorem cycSign_not_descent : ¬ DescentStatistic cycSign := by
  intro H
  obtain ⟨u,v,hu,hv,hu5,hv5,he,hn⟩ := witnesses_every_odd_length 5 (by decide) (by decide)
  exact hn (H u v hu hv (hu5.trans hv5.symm) he)

theorem question_6_4_negative :
    ∃ s : List ℕ→ℤ, CyclicStatistic s ∧ Compatible s ∧ ¬ DescentStatistic s :=
  ⟨cycSign,cycSign_statistic,cycSign_compatible,cycSign_not_descent⟩

end CyclicParity
