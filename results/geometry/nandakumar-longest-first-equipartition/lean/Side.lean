import Arc
open Set
namespace GreedyCut
variable {n : ℕ} {v : Fin n → Pt}
def side (a b c : Pt) := det (b-a) (c-a)
lemma rotS (a b c : Pt) : side a b c = side b c a := by
  simp [side,det] <;> ring
lemma nxt (i : Fin n) :
    (next i).val = i.val+1 ∨ ((next i).val = 0 ∧ i.val+1 = n) := by
  change (i.val+1)%n = _ ∨ ((i.val+1)%n = _ ∧ _)
  by_cases h : i.val + 1 < n
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have e : i.val + 1 = n := by omega
    exact Or.inr ⟨by rw [e,Nat.mod_self],e⟩
lemma orientS (h : cyclicCCW v) (a b c : Fin n)
    (o : (a<b ∧ b<c) ∨ (b<c ∧ c<a) ∨ (c<a ∧ a<b)) :
    0 < side (v a) (v b) (v c) := by
  rcases o with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact h.2.2 a b c p q
  · rw [rotS]; exact h.2.2 b c a p q
  · rw [rotS,rotS (v b)]; exact h.2.2 c a b p q
lemma edgeSide (h : cyclicCCW v) (i k : Fin n) (hi : k ≠ i) (hn : k ≠ next i) :
    0 < side (v i) (v (next i)) (v k) := by
  have hn3 := h.1
  have ne := nxt i
  apply orientS h
  omega
lemma weakS (h : cyclicCCW v) (a b c : Fin n)
    (o : (a≤b ∧ b≤c) ∨ (b≤c ∧ c≤a) ∨ (c≤a ∧ a≤b)) :
    0 ≤ side (v a) (v b) (v c) := by
  by_cases p : a=b
  · subst b; simp [side,det]
  by_cases q : b=c
  · subst c; simp [side,det, mul_comm]
  by_cases r : c=a
  · subst c; simp [side,det]
  exact (orientS h a b c (by omega)).le
lemma mixS (a b c d z : Pt) (s t : ℝ) :
    side (mix a b s) (mix c d t) z =
    (1-s)*((1-t)*side a c z + t*side a d z) +
      s*((1-t)*side b c z + t*side b d z) := by
  simp [side,det,mix] <;> ring
lemma arcSide (h : cyclicCCW v) {i j : Fin n} {s t : ℝ} (ij : i < j)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (k : Fin n) :
    (k ∈ Ioc i j → side (edge v i s) (edge v j t) (v k) ≤ 0) ∧
    (k ∉ Ioc i j → 0 ≤ side (edge v i s) (edge v j t) (v k)) := by
  have ni := nxt i
  have nj := nxt j
  have h1 := sub_nonneg.mpr hs.2
  have h2 := sub_nonneg.mpr ht.2
  unfold edge
  rw [mixS]
  constructor
  · intro hk
    rw [mem_Ioc] at hk
    have neg (a b : Fin n) (ha : a=i ∨ a=next i) (hb : b=j ∨ b=next j) :
        side (v a) (v b) (v k) ≤ 0 := by
      have e : side (v a) (v b) (v k) = -side (v a) (v k) (v b) := by
        simp [side,det] <;> ring
      rw [e]
      exact neg_nonpos.mpr (weakS h a k b (by omega))
    apply add_nonpos
    · apply mul_nonpos_of_nonneg_of_nonpos h1
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h2 (neg _ _ (.inl rfl) (.inl rfl)))
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (neg _ _ (.inl rfl) (.inr rfl)))
    · apply mul_nonpos_of_nonneg_of_nonpos hs.1
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h2 (neg _ _ (.inr rfl) (.inl rfl)))
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (neg _ _ (.inr rfl) (.inr rfl)))
  · intro hk
    rw [mem_Ioc] at hk
    exact add_nonneg (mul_nonneg h1 (add_nonneg
      (mul_nonneg h2 (weakS h i j k (by omega))) (mul_nonneg ht.1 (weakS h i (next j) k (by omega)))))
      (mul_nonneg hs.1 (add_nonneg (mul_nonneg h2 (weakS h (next i) j k (by omega)))
      (mul_nonneg ht.1 (weakS h (next i) (next j) k (by omega)))))
end GreedyCut
