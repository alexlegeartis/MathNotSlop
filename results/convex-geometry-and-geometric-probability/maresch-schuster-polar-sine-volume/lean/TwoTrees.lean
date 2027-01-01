import Tree
open scoped BigOperators
namespace MS
noncomputable section

variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (G : MultiGraph) (K : ℕ→Bilin H) (r : ℕ) (b : ℕ→Bool→H)
def eval (l : List ℕ) : Fun S ℕ := integrate F.w l (prod F G K r b G.edges)

lemma prod_union {T U : Finset ℕ} (h : Disjoint T U) (a : ℕ→S) :
    prod F G K r b (T∪U) a=prod F G K r b T a*prod F G K r b U a := Finset.prod_union h
lemma prod_split {T : Finset ℕ} (h : T⊆G.edges) (a : ℕ→S) :
    prod F G K r b G.edges a=prod F G K r b T a*prod F G K r b (G.edges\T) a := by
  have he : T∪(G.edges\T)=G.edges := Finset.union_sdiff_of_subset h
  have hd : Disjoint T (G.edges\T) := Finset.disjoint_left.mpr fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx
  rw [←prod_union F G K r b hd,he]
lemma abs_prod_le_restrict (hb : ∀ e s,‖b e s‖≤1) {T : Finset ℕ} (hT : T⊆G.edges) (a : ℕ→S) :
    |prod F G K r b G.edges a|≤|prod F G K r b T a| := by
  rw [prod_split F G K r b hT,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (prod_bound F G K r b hb ..)
lemma int_neg {V : Type} [DecidableEq V] (w : S→ℝ) (l : List V) (f : Fun S V) :
    integrate w l (fun a=> -f a) = fun a=> -(integrate w l f a) := by
  simpa only [neg_one_mul] using int_mul_const w l f (-1)
lemma avg_squares (l : List ℕ) (f g : Fun S ℕ) (a : ℕ→S) :
    integrate F.w l (fun a=>(f a ^ 2+g a ^ 2)/2) a =
      (integrate F.w l (fun a=>f a^2) a+integrate F.w l (fun a=>g a^2) a)/2 := by
  have he : (fun a=>(f a^2+g a^2)/2)=fun a=>(1/2:ℝ)*((fun a=>f a^2)+(fun a=>g a^2)) a := by funext a; simp [Pi.add_apply]; ring
  rw [he,int_mul_const,int_add]; simp [Pi.add_apply]; ring

theorem two_trees_bound (hb : ∀ e s,‖b e s‖≤1) {l l₁ l₂ : List ℕ} {T U : Finset ℕ}
    (hT : Tree G r l₁ T) (hU : Tree G r l₂ U) (hD : Disjoint T U) (h1 : l.Perm l₁) (h2 : l.Perm l₂) (a : ℕ→S) :
    |eval F G K r b l a|≤1 := by
  let f := prod F G K r b T
  let g := prod F G K r b U
  let h := fun a=>(f a^2+g a^2)/2
  have hs : ∀ a, |prod F G K r b G.edges a|≤h a := by
    intro a
    have H := abs_prod_le_restrict F G K r b hb (Finset.union_subset hT.subset hU.subset) a
    rw [prod_union F G K r b hD,abs_mul] at H
    exact H.trans (by unfold h f g; nlinarith [sq_nonneg (|prod F G K r b T a|-|prod F G K r b U a|), sq_abs (prod F G K r b T a),sq_abs (prod F G K r b U a)])
  have hh : integrate F.w l h a≤1 := by
    unfold h; rw [avg_squares F, int_perm F.w h1, int_perm F.w h2]
    exact (by linarith [tree_square F G K r b hb hT a,tree_square F G K r b hb hU a])
  have hp := int_mono F.w F.nonneg l (fun a=>(le_abs_self _).trans (hs a)) a
  have hn := int_mono F.w F.nonneg l (fun a=>(neg_le_abs _).trans (hs a)) a
  rw [int_neg] at hn
  change -integrate F.w l (prod F G K r b G.edges) a ≤ _ at hn
  unfold eval
  exact abs_le.2 ⟨by linarith, hp.trans hh⟩

end
end MS
