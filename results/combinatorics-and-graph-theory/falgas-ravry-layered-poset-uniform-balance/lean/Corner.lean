import GapSum

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ)

theorem bit_eq_true (c : Code n) (i : Coord n) :
    bit n c i = true ↔ i.2 ∈ labels n c i.1 := by simp [bit]

theorem bit_injective : Function.Injective (bit n) := by
  intro c d h
  apply labels_injective n
  funext j
  ext i
  have hh := congrFun h ⟨j,i⟩
  simpa [bit] using hh

def PreservesLayers (π : Equiv.Perm (Coord n)) : Prop :=
  ∀ i, (π i).1 = i.1

theorem preserves_symm {π : Equiv.Perm (Coord n)} (hπ : PreservesLayers n π) :
    PreservesLayers n π.symm := by
  intro i
  have h := hπ (π.symm i)
  simpa using h.symm

noncomputable def pulledLabels (π : Equiv.Perm (Coord n)) (c : Code n) (j : Fin s) :
    Finset (Fin (n j)) :=
  open Classical in univ.filter (fun i => bit n c (π ⟨j,i⟩) = true)

theorem pulled_admissible (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π)
    (c : Code n) : admissible n (pulledLabels n π c) := by
  classical
  intro j k hjk hj
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hj
  have hbi := (mem_filter.mp hi).2
  have hne : labels n c j ≠ ∅ := by
    intro he
    have hh := (bit_eq_true n c (π ⟨j,i⟩)).mp hbi
    have hL : (π ⟨j,i⟩).1 = j := hπ _
    rw [← hL] at he
    rw [he] at hh
    simpa using hh
  have hfull := labels_admissible n c j k hjk hne
  apply eq_univ_of_forall
  intro v
  apply mem_filter.mpr
  refine ⟨mem_univ _,(bit_eq_true n c _).mpr ?_⟩
  have hL : (π ⟨k,v⟩).1 = k := hπ _
  rw [← hL] at hfull
  rw [hfull]
  exact mem_univ _

noncomputable def pullCode (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π)
    (c : Code n) : Code n :=
  (labelEquiv n).symm ⟨pulledLabels n π c,pulled_admissible n π hπ c⟩

theorem pull_labels (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π) (c : Code n) :
    labels n (pullCode n π hπ c) = pulledLabels n π c := by
  exact congrArg Subtype.val ((labelEquiv n).apply_symm_apply
    ⟨pulledLabels n π c,pulled_admissible n π hπ c⟩)

theorem pull_bit (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π) (c : Code n)
    (i : Coord n) : bit n (pullCode n π hπ c) i = bit n c (π i) := by
  classical
  cases i with
  | mk j i =>
    have h := congrFun (pull_labels n π hπ c) j
    simp only [bit,h,pulledLabels,mem_filter,mem_univ,true_and]
    cases bit n c (π ⟨j,i⟩) <;> simp

noncomputable def pullEquiv (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π) :
    Equiv.Perm (Code n) where
  toFun := pullCode n π hπ
  invFun := pullCode n π.symm (preserves_symm n hπ)
  left_inv := by
    intro c
    apply bit_injective n
    funext i
    rw [pull_bit,pull_bit,π.apply_symm_apply]
  right_inv := by
    intro c
    apply bit_injective n
    funext i
    rw [pull_bit,pull_bit,π.symm_apply_apply]

theorem pull_agrees (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π)
    (Q : Finset (Coord n)) (c d : Code n) :
    agrees n Q (pullEquiv n π hπ c) (pullEquiv n π hπ d) ↔
      agrees n (Q.map π.toEmbedding) c d := by
  classical
  simp only [agrees,pullEquiv,Equiv.coe_fn_mk,pull_bit]
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact h j hj
  · intro h i hi
    exact h (π i) (mem_map.mpr ⟨i,hi,rfl⟩)

def LayerInvariant (p : Law (Code n)) : Prop :=
  ∀ (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π) (c : Code n),
    p.p (pullEquiv n π hπ c) = p.p c

theorem uniform_invariant : LayerInvariant n (uniform (Code n)) := by intro π hπ c; rfl

theorem entropy_invariant (p : Law (Code n)) (hp : LayerInvariant n p)
    (π : Equiv.Perm (Coord n)) (hπ : PreservesLayers n π)
    (Q : Finset (Coord n)) :
    entropy n p (Q.map π.toEmbedding) = entropy n p Q := by
  classical
  let e := pullEquiv n π hπ
  have he (c : Code n) :
      (fiber n (Q.map π.toEmbedding) c).map e.toEmbedding = fiber n Q (e c) := by
    ext d
    constructor
    · intro hd
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hd
      rw [mem_fiber] at hx ⊢
      exact (pull_agrees n π hπ Q c x).mpr hx
    · intro hd
      refine mem_map.mpr ⟨e.symm d,?_ ,e.apply_symm_apply d⟩
      rw [mem_fiber] at hd ⊢
      apply (pull_agrees n π hπ Q c (e.symm d)).mp
      change agrees n Q (e c) (e (e.symm d))
      simpa only [e.apply_symm_apply] using hd
  have hm (c : Code n) :
      ∑ d ∈ fiber n (Q.map π.toEmbedding) c, p.p d =
      ∑ d ∈ fiber n Q (e c), p.p d := by
    rw [← he c,sum_map]
    simp only [Equiv.coe_toEmbedding]
    apply sum_congr rfl
    intro x hx
    exact (hp π hπ x).symm
  unfold entropy
  apply Fintype.sum_equiv e
  intro c
  rw [hm]
  change -p.p c * _ = -p.p (e c) * _
  rw [show p.p (e c) = p.p c from hp π hπ c]

theorem swap_preserves (x y : Coord n) (h : x.1 = y.1) :
    PreservesLayers n (Equiv.swap x y) := by
  classical
  intro i
  by_cases hi : i = x
  · subst i; simp [h]
  · by_cases hi' : i = y
    · subst i; simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hi']

theorem swap_map (Q : Finset (Coord n)) (x y : Coord n) (hx : x ∈ Q) (hy : y ∉ Q) :
    Q.map (Equiv.swap x y).toEmbedding = insert y (Q.erase x) := by
  classical
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    by_cases hux : u = x
    · subst u; simp
    · have huy : u ≠ y := fun h => hy (h ▸ hu)
      simp [Equiv.swap_apply_of_ne_of_ne hux huy,hux,hu]
  · intro hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_map.mpr ⟨x,hx,by simp⟩
    · have hu := mem_erase.mp hz
      have hzy : z ≠ y := fun h => hy (h ▸ hu.2)
      exact mem_map.mpr ⟨z,hu.2,Equiv.swap_apply_of_ne_of_ne hu.1 hzy⟩

theorem corner_minimum (p : Law (Code n)) (hp : LayerInvariant n p)
    (submod : ShannonSubmodular n) (k : ℝ) :
    ∃ S : Finset (Fin s), ∀ Q : Finset (Coord n),
      objective n p k (whole n S) ≤ objective n p k Q := by
  classical
  let F := objective n p k
  obtain ⟨Q0,_,hQ0⟩ := (univ : Finset (Finset (Coord n))).exists_min_image F univ_nonempty
  let B : Finset (Finset (Coord n)) := univ.filter (fun Q => F Q = F Q0)
  have hB : B.Nonempty := ⟨Q0,by simp [B]⟩
  obtain ⟨Q,hQB,hQmax⟩ := B.exists_max_image (fun R => R.card) hB
  have hQmin : ∀ R, F Q ≤ F R := by
    intro R
    rw [(mem_filter.mp hQB).2]
    exact hQ0 R (mem_univ _)
  have hNo (x y : Coord n) (hx : x ∈ Q) (hy : y ∉ Q) (hxy : x.1 = y.1) : False := by
    let Q' := insert y (Q.erase x)
    have hswap := swap_map n Q x y hx hy
    have eH : entropy n p Q' = entropy n p Q := by
      dsimp [Q']
      rw [← hswap,entropy_invariant n p hp _ (swap_preserves n x y hxy)]
    have eCard : Q'.card = Q.card := by dsimp [Q']; rw [← hswap,card_map]
    have eF : F Q' = F Q := by simp only [F,objective]; rw [eH,eCard]
    have hu : Q ∪ Q' = insert y Q := by
      ext z; simp [Q']; by_cases hz : z = x <;> simp_all
    have hi : Q ∩ Q' = Q.erase x := by
      ext z
      by_cases hz : z = y
      · subst z; simp [hy]
      · simp [Q',hz,and_left_comm,and_comm]
    have hsub := submod p Q Q'
    have hcards : (((Q ∪ Q').card : ℕ) : ℝ) + (Q ∩ Q').card =
        (Q.card : ℝ) + Q'.card := by exact_mod_cast card_union_add_card_inter Q Q'
    have hf : F (Q ∪ Q') + F (Q ∩ Q') ≤ F Q + F Q' := by
      simp only [F,objective]
      linarith [congrArg (fun t : ℝ => k*t) hcards]
    have hminu := hQmin (Q ∪ Q')
    have hmini := hQmin (Q ∩ Q')
    have heu : F (Q ∪ Q') = F Q := by linarith
    have hBu : Q ∪ Q' ∈ B := mem_filter.mpr ⟨mem_univ _,heu.trans (mem_filter.mp hQB).2⟩
    have hmax := hQmax (Q ∪ Q') hBu
    rw [hu,card_insert_of_notMem hy] at hmax
    omega
  let S := Q.image Sigma.fst
  have hwhole : Q = whole n S := by
    ext i
    rw [mem_whole]
    constructor
    · intro hi; exact mem_image.mpr ⟨i,hi,rfl⟩
    · intro hi
      obtain ⟨x,hx,he⟩ := mem_image.mp hi
      by_contra hn
      exact hNo x i hx hn he
  exact ⟨S,fun R => by rw [← hwhole]; exact hQmin R⟩

end Layered

