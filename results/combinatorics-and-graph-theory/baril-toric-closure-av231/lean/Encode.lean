import Tree
open Set
namespace Toric
noncomputable section

def Flags := Bool × Bool × Bool
instance : Fintype Flags := inferInstanceAs (Fintype (Bool × Bool × Bool))

def bx (t : Tree Flags) (v : t.shape.V) := (t.lab v).1
def byy (t : Tree Flags) (v : t.shape.V) := (t.lab v).2.1
def below (t : Tree Flags) (v : t.shape.V) := (t.lab v).2.2
def rotated (t : Tree Flags) : Two t.shape.V := (treeOrders t.shape).cut (bx t) (byy t)

def Valid (t : Tree Flags) : Prop :=
  Initial (treeOrders t.shape).x (bx t) ∧
  Initial (treeOrders t.shape).y (byy t) ∧
  Initial (rotated t).y (below t)

/-- Append one point with exactly the marked initial segment below it. -/
def InsertRel {α : Type*} (o : SO α) (b : α → Bool) : Option α → Option α → Prop
  | none,none => False
  | none,some a => b a=false
  | some a,none => b a=true
  | some a,some c => o.rel a c

def SO.insert {α : Type*} (o : SO α) (b : α → Bool) (hb : Initial o b) : SO (Option α) where
  rel := InsertRel o b
  irrefl a := by cases a <;> simp [InsertRel,o.irrefl]
  trans := by
    intro a c d h1 h2
    cases a with
    | none =>
      cases c with
      | none => exact False.elim h1
      | some c =>
        cases d with
        | none =>
          change b c=false at h1
          change b c=true at h2
          simp_all
        | some d =>
          change b c=false at h1
          change o.rel c d at h2
          change b d=false
          cases hd : b d with
          | false => rfl
          | true =>
            have hh := hb c d h2 hd
            simp_all
    | some a =>
      cases c with
      | none =>
        cases d with
        | none => exact False.elim h2
        | some d =>
          change b a=true at h1
          change b d=false at h2
          change o.rel a d
          have hne : a≠d := fun he => by subst d; simp_all
          rcases o.total hne with hh|hh
          · exact hh
          · have hb' := hb d a hh h1
            simp_all
      | some c =>
        cases d with
        | none => exact hb a c h1 h2
        | some d => exact o.trans h1 h2
  total := by
    intro a c h
    cases a <;> cases c <;> simp only [InsertRel] at *
    · exact (h rfl).elim
    · rename_i c; cases b c <;> simp
    · rename_i a; cases b a <;> simp
    · exact o.total (fun he => h (congrArg some he))

def decoded (t : Tree Flags) (h : Valid t) : Two (Option t.shape.V) :=
  ⟨(rotated t).x.insert (fun _ => true) (by simp [Initial]),
    (rotated t).y.insert (below t) h.2.2⟩

def BasisCode (t : Tree Flags) : Prop :=
  ∃ h : Valid t, Minimal (Torus Av231) (canon (decoded t h))

theorem decoded_size (t : Tree Flags) (h : Valid t) : (canon (decoded t h)).1=t.size+1 := by
  simp [canon_size,Fintype.card_option,Shape.card_V,Tree.size]

theorem minimal_transfer {C : Set Perm} (hC : Hereditary C) {P Q : Perm}
    (hPQ : Contains P Q) (hQP : Contains Q P) :
    Minimal C P ↔ Minimal C Q := by
  have hn : P.1=Q.1 := le_antisymm (contains_size hPQ) (contains_size hQP)
  constructor
  · intro h
    refine ⟨fun hQ => h.1 (hC hQ hPQ),?_⟩
    intro R hr hRQ
    exact h.2 R (by rwa [hn]) (contains_trans hRQ hQP)
  · intro h
    refine ⟨fun hP => h.1 (hC hP hQP),?_⟩
    intro R hr hRP
    exact h.2 R (by rwa [← hn]) (contains_trans hRP hPQ)

theorem SO.max_finset {α : Type*} (o : SO α) (s : Finset α) (h : s.Nonempty) :
    ∃ a ∈ s, ∀ b∈s, b≠a → o.rel b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m,hm,hmax⟩ := ih hs
      have hne : a≠m := fun he => ha (he ▸ hm)
      rcases o.total hne with ham|hma
      · refine ⟨m,Finset.mem_insert_of_mem hm,?_⟩
        intro b hb hbm
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact ham
        · exact hmax b hb hbm
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro b hb hba
        have hb' := (Finset.mem_insert.mp hb).resolve_left hba
        by_cases he : b=m
        · simpa [he] using hma
        · exact o.trans (hmax b hb' he) hma
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨a,by simp,?_⟩
      intro b hb hba
      simp at hb
      exact (hba hb).elim

theorem SO.max_all {α : Type*} [Fintype α] [Nonempty α] (o : SO α) :
    ∃ a, ∀ b, b≠a → o.rel b a := by
  classical
  obtain ⟨a,_,h⟩ := o.max_finset Finset.univ Finset.univ_nonempty
  exact ⟨a,fun b hb => h b (Finset.mem_univ _) hb⟩

theorem empty_mem_torus (P : Perm) (h : P.1=0) : P∈Torus Av231 := by
  apply close_contains true true
  intro a
  exact Fin.elim0 (Fin.cast h a)

theorem complete_encoding (tree : Tree231Input) {P : Perm}
    (hP : Minimal (Torus Av231) P) :
    ∃ t : Tree Flags, ∃ h : Valid t, BasisCode t ∧
      Contains (canon (decoded t h)) P ∧ Contains P (canon (decoded t h)) := by
  classical
  let C := Torus Av231
  have hC : Hereditary C := close_hereditary av231_hereditary true true
  have hn : 0<P.1 := by
    by_contra! h
    exact hP.1 (empty_mem_torus P (by omega))
  letI : Nonempty (Fin P.1) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,ha⟩ := P.2.x.max_all
  have hcanon : Minimal C (canon P.2) :=
    (minimal_transfer hC (original_canon_contains P) (canon_original_contains P)).mp hP
  obtain ⟨_,hdel⟩ := (deleting_membership_iff_minimal hC P.2).mp hcanon
  let Q := canon (delete P.2 a)
  have hQ : Q∈C := hdel a
  obtain ⟨U,hU,ux,uy,hux,huy,_,_,heQ⟩ := hQ
  obtain ⟨s,e,he⟩ := tree.2 ⟨Q.1,U⟩ hU
  let t : Tree Flags := ⟨s,fun v => (ux (e v),uy (e v),
    decide (P.2.y.rel ((Fintype.equivFin {b : Fin P.1 // b≠a}).symm (e v)).val a))⟩
  have hbx : Initial (treeOrders s).x (bx t) :=
    fun v w hv hw => hux _ _ ((he.2.1 ..).mp hv) hw
  have hby : Initial (treeOrders s).y (byy t) :=
    fun v w hv hw => huy _ _ ((he.2.2 ..).mp hv) hw
  have her : Emb (rotated t) Q.2 e := by
    rw [heQ]
    exact cut_emb he (fun _ => rfl) (fun _ => rfl)
  let f : s.V ≃ {b : Fin P.1 // b≠a} := e.trans (Fintype.equivFin {b : Fin P.1 // b≠a}).symm
  have hdelEmb : Emb (rotated t) (delete P.2 a) f :=
    her.comp (canon_emb (delete P.2 a))
  have hl (v : s.V) : below t v=true ↔ P.2.y.rel (f v).val a := by
    change decide (P.2.y.rel (f v).val a)=true ↔ _
    exact decide_eq_true_iff
  have hbelow : Initial (rotated t).y (below t) := by
    intro v w hv hw
    exact (hl v).2 (P.2.y.trans ((hdelEmb.2.2 ..).mp hv) ((hl w).1 hw))
  have hvalid : Valid t := ⟨hbx,hby,hbelow⟩
  let g : Option s.V → Fin P.1 := fun v => match v with
    | none => a
    | some v => (f v).val
  have hgi : Function.Injective g := by
    intro v w h
    cases v <;> cases w
    · rfl
    · rename_i w
      exact ((f w).property h.symm).elim
    · rename_i v
      exact ((f v).property h).elim
    · rename_i v w
      exact congrArg some (f.injective (Subtype.ext h))
  have hgs : Function.Surjective g := by
    intro b
    by_cases hh : b=a
    · exact ⟨none,hh.symm⟩
    · exact ⟨some (f.symm ⟨b,hh⟩),by simp [g]⟩
  let eg := Equiv.ofBijective g ⟨hgi,hgs⟩
  have hx : ∀ v w : Option s.V, (decoded t hvalid).x.rel v w ↔ P.2.x.rel (g v) (g w) := by
    intro v w
    cases v <;> cases w
    · simp [decoded,SO.insert,InsertRel,g,P.2.x.irrefl]
    · rename_i w
      simp [decoded,SO.insert,InsertRel,g,(P.2.x.asymm (ha _ (f w).property))]
    · rename_i v
      simpa [decoded,SO.insert,InsertRel,g] using (ha _ (f v).property)
    · exact hdelEmb.2.1 _ _
  have hy : ∀ v w : Option s.V, (decoded t hvalid).y.rel v w ↔ P.2.y.rel (g v) (g w) := by
    intro v w
    cases v <;> cases w
    · simp [decoded,SO.insert,InsertRel,g,P.2.y.irrefl]
    · rename_i w
      change below t w=false ↔ P.2.y.rel a (f w).val
      have hh : below t w=false ↔ ¬P.2.y.rel (f w).val a := by
        rw [← hl w]
        cases below t w <;> simp
      rw [hh]
      exact ⟨fun hn => (P.2.y.total (f w).property).resolve_left hn, P.2.y.asymm⟩
    · rename_i v
      exact hl v
    · exact hdelEmb.2.2 _ _
  have hg : Emb (decoded t hvalid) P.2 eg := ⟨hgi,hx,hy⟩
  have hg' : Emb P.2 (decoded t hvalid) eg.symm := by
    refine ⟨eg.symm.injective,?_,?_⟩
    · intro v w; have hh := (hg.2.1 (eg.symm v) (eg.symm w)).symm
      simpa only [eg.apply_symm_apply] using hh
    · intro v w; have hh := (hg.2.2 (eg.symm v) (eg.symm w)).symm
      simpa only [eg.apply_symm_apply] using hh
  have hc1 : Contains (canon (decoded t hvalid)) P := ⟨_,(canon_emb _).comp hg⟩
  have hc2 : Contains P (canon (decoded t hvalid)) := ⟨_,hg'.comp (canon_emb_rev _)⟩
  have hmin := (minimal_transfer hC hc2 hc1).mp hP
  exact ⟨t,hvalid,⟨hvalid,hmin⟩,hc1,hc2⟩

theorem encoding_bounded (prior : TwoLabelBasisInput) (sep : SeparableInput) :
    ∃ k : ℕ, ∀ t : Tree Flags, BasisCode t → t.size≤k := by
  obtain ⟨k,hk⟩ := finite_basis_bound (av231_torus_basis prior sep)
  refine ⟨k,?_⟩
  rintro t ⟨hv,hm⟩
  have h := hk _ hm
  rw [decoded_size] at h
  omega

end
end Toric
