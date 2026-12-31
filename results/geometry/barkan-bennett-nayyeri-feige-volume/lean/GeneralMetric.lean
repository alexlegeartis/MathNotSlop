import StarVolumes
namespace BBN
open Set Finset
open scoped BigOperators

variable {Y : Type*} [MetricSpace Y]

theorem finite_separation [Fintype Y] : ∃ ε : ℝ, 0<ε ∧ ∀ x y : Y, x≠y → ε≤dist x y := by
  classical
  let S := (Finset.univ : Finset (Y×Y)).filter (fun xy=>xy.1≠xy.2)
  by_cases h : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S (fun xy : Y×Y=>dist xy.1 xy.2) h
    have H : p.1≠p.2 := (Finset.mem_filter.mp hp).2
    exact ⟨dist p.1 p.2,dist_pos.mpr H,fun x y hxy=>hmin (x,y) (Finset.mem_filter.mpr ⟨mem_univ _,hxy⟩)⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x y hxy
    exact False.elim (h ⟨(x,y),Finset.mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)

theorem AV_pos_of_injective [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y)
    (hs : Function.Injective s) : 0<AV d s := by
  classical
  obtain ⟨ε,hε,hsep⟩ := (finite_separation (Y:=Y))
  let r : ℝ := ε/2
  have hr : 0<r := by unfold r; positivity
  let f : Y→ED d := fun y=>if h : ∃ i : Fin d, s i.succ=y then r • eVec d (Classical.choose h) else 0
  have hnorm (y : Y) : ‖f y‖≤r := by
    unfold f
    split
    · simp [norm_smul,eVec_norm,Real.norm_eq_abs,abs_of_pos hr]
    · simpa using hr.le
  have hf : Contract f := by
    intro x y
    by_cases h : x=y
    · subst y; simp
    · rw [dist_eq_norm]
      calc
        _ ≤ ‖f x‖+‖f y‖ := norm_sub_le _ _
        _ ≤ r+r := add_le_add (hnorm x) (hnorm y)
        _ = ε := by unfold r; ring
        _ ≤ _ := hsep x y h
  have hf0 : f (s 0)=0 := by
    unfold f
    apply dif_neg
    rintro ⟨i,h⟩
    exact Fin.succ_ne_zero i (hs h)
  have hfi (i : Fin d) : f (s i.succ)=r • eVec d i := by
    unfold f
    rw [dif_pos ⟨i,rfl⟩]
    congr 2
    apply Fin.succ_injective _
    exact hs (Classical.choose_spec (show ∃ j : Fin d, s j.succ=s i.succ from ⟨i,rfl⟩))
  have he : f ∘ s=fun i=>r • orthSimplex d i := by
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · simp [hf0,orthSimplex]
    · exact hfi i
  have H := volume_le_AV d hd s f hf
  rw [he,volume_smul _ r hr.le,orthSimplex_volume] at H
  exact lt_of_lt_of_le (by positivity) H

theorem IV_pos_of_injective [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y)
    (hs : Function.Injective s) : 0<IV d s := (AV_pos_of_injective d hd s hs).trans_le (AV_le_IV d hd s)

theorem AV_eq_zero_iff [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    AV d s=0 ↔ ¬Function.Injective s := by
  constructor
  · intro h h'
    exact (ne_of_gt (AV_pos_of_injective d hd s h')) h
  · intro h
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨i,j,hij,hne⟩ := h
    exact AV_repeat d hd s i j hne hij

theorem IV_repeat (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) (i j : Fin (d+1)) (hij : i≠j)
    (h : s i=s j) : IV d s=0 := by
  apply le_antisymm _ (IV_nonneg d hd s)
  apply IV_le
  intro p hp
  have H := hp i j
  rw [h,dist_self] at H
  have he : p i=p j := dist_eq_zero.mp (le_antisymm H dist_nonneg)
  rw [volume_repeat p i j hij he]

theorem IV_eq_zero_iff [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    IV d s=0 ↔ ¬Function.Injective s := by
  constructor
  · intro h h'
    exact (ne_of_gt (IV_pos_of_injective d hd s h')) h
  · intro h
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨i,j,hij,hne⟩ := h
    exact IV_repeat d hd s i j hne hij

-- Literal arity-k strong metric properties in a canonical oriented real-chain basis.
def IsStrong (d : Nat) (V : (Fin (d+1)→Y)→ℝ) : Prop :=
    (∀ s, 0≤V s) ∧
    (∀ s, V s=0 ↔ ¬Function.Injective s) ∧
    (∀ s (σ : Equiv.Perm (Fin (d+1))), V (s ∘ σ)=V s) ∧
    (∀ (m : Nat) (τ : Fin m→Fin (d+1)→Y) (a : Fin m→ℝ) (s : Fin (d+1)→Y),
      chainBoundary d τ a=simplexBoundary d s → V s≤∑ i,|a i| * V (τ i))

theorem ambient_isStrong [Fintype Y] (d : Nat) (hd : 0<d) : IsStrong d (AV (Y:=Y) d) := by
  exact ⟨AV_nonneg d hd,AV_eq_zero_iff d hd,AV_perm d hd,
    fun m τ a s h=>ambient_strong_chain d hd τ a s h⟩

theorem volume_arity_two (p : Fin 2→ED 1) : volume p=dist (p 0) (p 1) := by
  unfold volume rawVolume
  rw [Matrix.det_unique]
  simp [Matrix.gram_apply,edges,dist_eq_norm,norm_sub_rev]

theorem AV_arity_two (s : Fin 2→Y) : AV 1 s=dist (s 0) (s 1) := by
  apply le_antisymm
  · apply AV_le
    intro f hf
    rw [volume_arity_two]
    exact hf _ _
  · let f : Y→ED 1 := fun x=>EuclideanSpace.single 0 (dist x (s 0))
    have hf : Contract f := by
      intro x y
      change dist (EuclideanSpace.single 0 (dist x (s 0)) : ED 1)
        (EuclideanSpace.single 0 (dist y (s 0)))≤dist x y
      rw [PiLp.dist_single_same,Real.dist_eq]
      exact abs_dist_sub_le _ _ _
    have H := volume_le_AV 1 (by decide) s f hf
    rw [volume_arity_two] at H
    simpa [f,PiLp.dist_single_same,dist_comm] using H

theorem IV_arity_two (s : Fin 2→Y) : IV 1 s=dist (s 0) (s 1) := by
  apply le_antisymm
  · apply IV_le
    intro p hp
    rw [volume_arity_two]
    exact hp 0 1
  · rw [←AV_arity_two]
    exact AV_le_IV 1 (by decide) s

#print axioms ambient_isStrong
#print axioms IV_eq_zero_iff
#print axioms AV_arity_two
#print axioms IV_arity_two
end BBN
