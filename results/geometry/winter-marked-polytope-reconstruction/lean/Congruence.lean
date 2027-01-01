import Linear
open scoped BigOperators
namespace Winter
noncomputable section

def markedSpan {V : Type} [Fintype V] {d : ℕ} (p : V → Pt d) : Set (Pt d) :=
  Set.range (combo p)

theorem combo_eq_transfer {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (h : gram p=gram q) {v w : V → ℝ}
    (he : combo p v=combo p w) : combo q v=combo q w := by
  have hh (i : V) (_ : i ∈ (Finset.univ : Finset V)) (j : V)
      (_ : j ∈ (Finset.univ : Finset V)) : ip (p i) (p j)=ip (q i) (q j) :=
    congrFun (congrFun h i) j
  have supp (a : V → ℝ) : supported Finset.univ a := by
    intro i hi; exact False.elim (hi (Finset.mem_univ _))
  have hr : r2 (combo p (v-w))=r2 (combo q (v-w)) :=
    gram_combo (Finset.Subset.refl Finset.univ) hh (supp _) (supp _)
  rw [combo_sub,combo_sub,he,sub_self] at hr
  have hz : combo q v-combo q w=0 := r2_eq_zero.mp
    (hr.symm.trans (r2_eq_zero.mpr rfl))
  exact sub_eq_zero.mp hz

theorem combo_dist_transfer {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (h : gram p=gram q) (v w : V → ℝ) :
    d2 (combo p v) (combo p w)=d2 (combo q v) (combo q w) := by
  have hh (i : V) (_ : i ∈ (Finset.univ : Finset V)) (j : V)
      (_ : j ∈ (Finset.univ : Finset V)) : ip (p i) (p j)=ip (q i) (q j) :=
    congrFun (congrFun h i) j
  have supp (a : V → ℝ) : supported Finset.univ a := by
    intro i hi; exact False.elim (hi (Finset.mem_univ _))
  rw [d2_r2_sub,d2_r2_sub,← combo_sub,← combo_sub]
  exact gram_combo (Finset.Subset.refl Finset.univ) hh (supp _) (supp _)

theorem combo_zero {V : Type} [Fintype V] {d : ℕ} (p : V → Pt d) :
    combo p (0 : V → ℝ)=0 := by
  funext k
  simp [combo]

theorem combo_vertex {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (i : V) : combo p (fun j => if j=i then 1 else 0)=p i := by
  funext k
  simp [combo]

def spanZero {V : Type} [Fintype V] {d : ℕ} (p : V → Pt d) : markedSpan p :=
  ⟨0,⟨0,combo_zero p⟩⟩
def spanVertex {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (p : V → Pt d) (i : V) :
    markedSpan p := ⟨p i,⟨_,combo_vertex p i⟩⟩

/-- Equality of Gram matrices is exactly marked congruence in the joint affine
    spans of the vertices and the mark, independently of ambient dimension. -/
theorem gram_isometry {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (h : gram p=gram q) :
    ∃ f : markedSpan p ≃ markedSpan q,
      f (spanZero p)=spanZero q ∧ (∀ i, f (spanVertex p i)=spanVertex q i) ∧
      ∀ a b, d2 a.1 b.1=d2 (f a).1 (f b).1 := by
  classical
  let w (a : markedSpan p) := Classical.choose a.2
  let v (b : markedSpan q) := Classical.choose b.2
  have hw (a : markedSpan p) : combo p (w a)=a.1 := Classical.choose_spec a.2
  have hv (b : markedSpan q) : combo q (v b)=b.1 := Classical.choose_spec b.2
  let f : markedSpan p → markedSpan q := fun a => ⟨combo q (w a),⟨w a,rfl⟩⟩
  let g : markedSpan q → markedSpan p := fun b => ⟨combo p (v b),⟨v b,rfl⟩⟩
  have hg (a : markedSpan p) : g (f a)=a := by
    apply Subtype.ext
    have hh : combo q (v (f a))=combo q (w a) := hv _
    exact (combo_eq_transfer q p h.symm hh).trans (hw a)
  have hf (b : markedSpan q) : f (g b)=b := by
    apply Subtype.ext
    have hh : combo p (w (g b))=combo p (v b) := hw _
    exact (combo_eq_transfer p q h hh).trans (hv b)
  let eq : markedSpan p ≃ markedSpan q := ⟨f,g,hg,hf⟩
  refine ⟨eq,?_,?_,?_⟩
  · apply Subtype.ext
    change combo q (w (spanZero p))=0
    have hh : combo p (w (spanZero p))=combo p 0 :=
      (hw _).trans (combo_zero p).symm
    exact (combo_eq_transfer p q h hh).trans (combo_zero q)
  · intro i
    apply Subtype.ext
    change combo q (w (spanVertex p i))=q i
    have hh : combo p (w (spanVertex p i))=combo p (fun j => if j=i then 1 else 0) :=
      (hw _).trans (combo_vertex p i).symm
    exact (combo_eq_transfer p q h hh).trans (combo_vertex q i)
  · intro a b
    change d2 a.1 b.1=d2 (combo q (w a)) (combo q (w b))
    rw [← hw a,← hw b]
    exact combo_dist_transfer p q h _ _

end
end Winter
