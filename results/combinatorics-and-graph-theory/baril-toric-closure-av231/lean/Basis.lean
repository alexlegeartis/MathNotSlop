import Closure
open Set
namespace Toric
universe u v
noncomputable section

def FiniteBasis (C : Set Perm) : Prop :=
  ∃ B : Set Perm, B.Finite ∧ ∀ P, P∈C ↔ ∀ Q∈B, ¬Contains Q P

/-- Brignall--Vatter, arXiv:2103.08243v3, Proposition 2.3, p.16.
    The two-order presentation is equivalent to ordinary permutations. -/
def TwoLabelBasisInput : Prop :=
  ∀ C : Set Perm, Hereditary C → EqWQO C 2 → FiniteBasis C

def Minimal (C : Set Perm) (P : Perm) : Prop :=
  P∉C ∧ ∀ Q : Perm, Q.1<P.1 → Contains Q P → Q∈C

theorem finite_basis_bound {C : Set Perm} (h : FiniteBasis C) :
    ∃ k : ℕ, ∀ P : Perm, Minimal C P → P.1≤k := by
  classical
  obtain ⟨B,hB,h⟩ := h
  refine ⟨hB.toFinset.sup (fun P => P.1),?_⟩
  intro P hP
  have hn := hP.1
  rw [h] at hn
  push Not at hn
  obtain ⟨Q,hQ,hQP⟩ := hn
  have hQn : Q∉C := by
    intro he
    exact (h Q).1 he Q hQ (contains_refl Q)
  have he : Q.1=P.1 := by
    have hh := contains_size hQP
    by_contra hn
    exact hQn (hP.2 Q (lt_of_le_of_ne hh hn) hQP)
  rw [← he]
  exact Finset.le_sup (f:=fun P : Perm => P.1) (hB.mem_toFinset.mpr hQ)

theorem lwqo_finite_basis (prior : TwoLabelBasisInput) {C : Set Perm}
    (hC : Hereditary C) (h : LWQO.{0} C) : FiniteBasis C :=
  prior C hC (h (Fin 2) Eq { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans } (Finite.wellQuasiOrdered _))

/-- The order on any finite vertex set can be transported to a Fin-indexed permutation. -/
def canon {α : Type u} [Fintype α] (P : Two α) : Perm :=
  ⟨Fintype.card α,P.pull (Fintype.equivFin α).symm (Fintype.equivFin α).symm.injective⟩

theorem canon_emb {α : Type u} [Fintype α] (P : Two α) :
    Emb (canon P).2 P (Fintype.equivFin α).symm := pull_emb _ _ _

theorem canon_emb_rev {α : Type u} [Fintype α] (P : Two α) :
    Emb P (canon P).2 (Fintype.equivFin α) := by
  refine ⟨(Fintype.equivFin α).injective,?_,?_⟩
  · intro a b
    change P.x.rel a b ↔ P.x.rel ((Fintype.equivFin α).symm ((Fintype.equivFin α) a))
      ((Fintype.equivFin α).symm ((Fintype.equivFin α) b))
    simp
  · intro a b
    change P.y.rel a b ↔ P.y.rel ((Fintype.equivFin α).symm ((Fintype.equivFin α) a))
      ((Fintype.equivFin α).symm ((Fintype.equivFin α) b))
    simp

theorem canon_contains {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {P : Two α} {Q : Two β} {f : α → β} (hf : Emb P Q f) :
    Contains (canon P) (canon Q) :=
  ⟨_, ((canon_emb P).comp hf).comp (canon_emb_rev Q)⟩

theorem canon_size {α : Type u} [Fintype α] (P : Two α) : (canon P).1=Fintype.card α := rfl

theorem canon_original_contains (P : Perm) : Contains (canon P.2) P :=
  ⟨_,canon_emb P.2⟩
theorem original_canon_contains (P : Perm) : Contains P (canon P.2) :=
  ⟨_,canon_emb_rev P.2⟩

theorem canon_original_mem {C : Set Perm} (hC : Hereditary C) (P : Perm) :
    canon P.2∈C ↔ P∈C :=
  ⟨fun h => hC h (original_canon_contains P),fun h => hC h (canon_original_contains P)⟩

theorem canon_equiv_mem {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {C : Set Perm} (hC : Hereditary C) {P : Two α} {Q : Two β} (e : α ≃ β)
    (h : Emb P Q e) : canon P∈C ↔ canon Q∈C := by
  have h' : Emb Q P e.symm := by
    refine ⟨e.symm.injective,?_,?_⟩
    · intro a b; simpa using (h.2.1 (e.symm a) (e.symm b)).symm
    · intro a b; simpa using (h.2.2 (e.symm a) (e.symm b)).symm
  exact ⟨fun hh => hC hh (canon_contains h'),fun hh => hC hh (canon_contains h)⟩

def Restrict {α : Type u} (P : Two α) (s : Set α) : Two s :=
  P.pull Subtype.val Subtype.val_injective

theorem restriction_mem {α : Type u} [Fintype α] {C : Set Perm} (hC : Hereditary C)
    (P : Two α) (s : Set α) [Fintype s] (hP : canon P∈C) :
    canon (Restrict P s) ∈ C := hC hP (canon_contains (pull_emb P _ Subtype.val_injective))

def delete {α : Type u} (P : Two α) (a : α) : Two {b : α // b≠a} :=
  P.pull Subtype.val Subtype.val_injective

theorem deleting_membership_iff_minimal {α : Type u} [Fintype α] [DecidableEq α] {C : Set Perm}
    (hC : Hereditary C) (P : Two α) :
    Minimal C (canon P) ↔ canon P∉C ∧
      ∀ a : α, canon (delete P a)∈C := by
  classical
  constructor
  · rintro ⟨hn,hmin⟩
    refine ⟨hn,?_⟩
    intro a
    apply hmin
    · simp [canon_size,Fintype.card_subtype_compl]
      have h : 0<Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    · exact canon_contains (pull_emb P _ Subtype.val_injective)
  · rintro ⟨hn,hd⟩
    refine ⟨hn,?_⟩
    intro Q hQ hcont
    obtain ⟨f,hf⟩ := hcont
    let g : Fin Q.1 → α := (Fintype.equivFin α).symm∘f
    have hg : Emb Q.2 P g := hf.comp (canon_emb P)
    have hns : ¬Function.Surjective g := by
      intro hs
      have hh := Fintype.card_le_of_surjective g hs
      simp only [Fintype.card_fin] at hh
      exact (not_le_of_gt (show Q.1<Fintype.card α from hQ)) hh
    unfold Function.Surjective at hns
    push Not at hns
    obtain ⟨a,ha⟩ := hns
    let k : Fin Q.1 → {b : α // b≠a} := fun i => ⟨g i,ha i⟩
    have hk : Emb Q.2 (delete P a) k := ⟨fun i j he => hg.1 (congrArg Subtype.val he),hg.2⟩
    exact hC (hd a) ⟨_,hk.comp (canon_emb_rev _)⟩

/-- Pattern 231 in the two-order model. -/
def Avoid231 {α : Type u} (P : Two α) : Prop :=
  ∀ a b c, P.x.rel a b → P.x.rel b c → P.y.rel c a → ¬P.y.rel a b

def Avoid2413 {α : Type u} (P : Two α) : Prop :=
  ∀ a b c d, P.x.rel a b → P.x.rel b c → P.x.rel c d →
    P.y.rel c a → P.y.rel a d → ¬P.y.rel d b
def Avoid3142 {α : Type u} (P : Two α) : Prop :=
  ∀ a b c d, P.x.rel a b → P.x.rel b c → P.x.rel c d →
    P.y.rel b d → P.y.rel d a → ¬P.y.rel a c

def Av231 : Set Perm := {P | Avoid231 P.2}
def Separable : Set Perm := {P | Avoid2413 P.2 ∧ Avoid3142 P.2}

/-- Brignall--Vatter Corollary 7.6 and the paragraph after Corollary 7.7:
    the separable permutation class is labelled WQO, using Av(2413,3142). -/
def SeparableInput : Prop := LWQO.{0} Separable

theorem av231_hereditary : Hereditary Av231 := by
  intro P Q hQ h
  obtain ⟨f,hf⟩ := h
  intro a b c hab hbc hca hval
  exact hQ (f a) (f b) (f c) ((hf.2.1 ..).mp hab) ((hf.2.1 ..).mp hbc)
    ((hf.2.2 ..).mp hca) ((hf.2.2 ..).mp hval)

theorem av231_separable : Av231 ⊆ Separable := by
  intro P hP
  refine ⟨?_,?_⟩
  · intro a b c d hab hbc hcd hca had hdb
    exact hP a b c hab hbc hca (P.2.y.trans had hdb)
  · intro a b c d hab hbc hcd hbd hda hac
    exact hP a c d (P.2.x.trans hab hbc) hcd hda hac

theorem av231_lwqo (h : SeparableInput) : LWQO.{0} Av231 :=
  h.subset av231_separable

theorem av231_torus_basis (prior : TwoLabelBasisInput) (sep : SeparableInput) :
    FiniteBasis (Torus Av231) :=
  lwqo_finite_basis prior (close_hereditary av231_hereditary true true)
    (torus_lwqo (av231_lwqo sep))

end
end Toric
