import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
open Set
namespace Toric
universe u v
noncomputable section

/-- A strict total order, with no arbitrary choice of a canonical ranking. -/
structure SO (α : Type u) where
  rel : α → α → Prop
  irrefl : ∀ a, ¬rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  total : ∀ {a b}, a≠b → rel a b ∨ rel b a

theorem SO.asymm {α : Type u} (o : SO α) {a b} (h : o.rel a b) : ¬o.rel b a :=
  fun hr => o.irrefl a (o.trans h hr)

theorem SO.ne {α : Type u} (o : SO α) {a b} (h : o.rel a b) : a≠b := by
  rintro rfl
  exact o.irrefl _ h

@[ext] theorem SO.ext_rel {α : Type u} {a b : SO α}
    (h : ∀ x y, a.rel x y ↔ b.rel x y) : a=b := by
  cases a
  cases b
  congr
  funext x y
  exact propext (h x y)

def SO.pull {α : Type u} {β : Type v} (o : SO α) (f : β → α) (hf : Function.Injective f) : SO β where
  rel a b := o.rel (f a) (f b)
  irrefl a := o.irrefl _
  trans := o.trans
  total h := o.total (fun he => h (hf he))

def SO.nat {n : ℕ} : SO (Fin n) where
  rel := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := fun h => lt_or_gt_of_ne h

structure Two (α : Type u) where
  x : SO α
  y : SO α

@[ext] theorem Two.ext_rel {α : Type u} {P Q : Two α}
    (hx : ∀ i j, P.x.rel i j ↔ Q.x.rel i j)
    (hy : ∀ i j, P.y.rel i j ↔ Q.y.rel i j) : P=Q := by
  cases P
  cases Q
  congr
  · exact SO.ext_rel hx
  · exact SO.ext_rel hy

def Perm := Σ n : ℕ, Two (Fin n)

def Emb {α : Type u} {β : Type v} (P : Two α) (Q : Two β) (f : α → β) : Prop :=
  Function.Injective f ∧ (∀ a b, P.x.rel a b ↔ Q.x.rel (f a) (f b)) ∧
                        (∀ a b, P.y.rel a b ↔ Q.y.rel (f a) (f b))

theorem Emb.id {α : Type u} (P : Two α) : Emb P P id := ⟨fun _ _ h => h,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem Emb.comp {α : Type u} {β : Type v} {γ : Type*}
    {P : Two α} {Q : Two β} {R : Two γ} {f : α → β} {g : β → γ}
    (hf : Emb P Q f) (hg : Emb Q R g) : Emb P R (g∘f) :=
  ⟨hg.1.comp hf.1,fun a b => (hf.2.1 a b).trans (hg.2.1 _ _),fun a b => (hf.2.2 a b).trans (hg.2.2 _ _)⟩

def Two.pull {α : Type u} {β : Type v} (P : Two α) (f : β → α)
    (hf : Function.Injective f) : Two β :=
  ⟨P.x.pull f hf,P.y.pull f hf⟩
theorem pull_emb {α : Type u} {β : Type v} (P : Two α) (f : β → α)
    (hf : Function.Injective f) : Emb (P.pull f hf) P f := ⟨hf,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem emb_pull_eq {α : Type u} {β : Type v} {P : Two α} {Q : Two β} {f : α → β}
    (h : Emb P Q f) : P=Q.pull f h.1 := Two.ext_rel h.2.1 h.2.2

def Contains (P Q : Perm) : Prop := ∃ f : Fin P.1 → Fin Q.1, Emb P.2 Q.2 f
def Hereditary (C : Set Perm) : Prop := ∀ {P Q : Perm}, Q∈C → Contains P Q → P∈C

theorem contains_refl (P : Perm) : Contains P P := ⟨id,Emb.id _⟩
theorem contains_trans {P Q R : Perm} (h1 : Contains P Q) (h2 : Contains Q R) : Contains P R := by
  obtain ⟨f,hf⟩ := h1
  obtain ⟨g,hg⟩ := h2
  exact ⟨g∘f,hf.comp hg⟩
theorem contains_size {P Q : Perm} (h : Contains P Q) : P.1≤Q.1 := by
  obtain ⟨f,hf⟩ := h
  simpa using Fintype.card_le_of_injective f hf.1
theorem contains_same_size {P Q : Perm} (h : Contains P Q) (hn : P.1=Q.1) : Contains Q P := by
  obtain ⟨f,hf⟩ := h
  have hs : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf.1,by simpa using hn⟩ |>.2
  let e := Equiv.ofBijective f ⟨hf.1,hs⟩
  refine ⟨e.symm,e.symm.injective,?_,?_⟩
  · intro a b
    have hh := (hf.2.1 (e.symm a) (e.symm b)).symm
    change Q.2.x.rel (e (e.symm a)) (e (e.symm b)) ↔ _ at hh
    simpa only [e.apply_symm_apply] using hh
  · intro a b
    have hh := (hf.2.2 (e.symm a) (e.symm b)).symm
    change Q.2.y.rel (e (e.symm a)) (e (e.symm b)) ↔ _ at hh
    simpa only [e.apply_symm_apply] using hh

/-- Initial segment bits; true means moved from the beginning to the end. -/
def Initial {α : Type u} (o : SO α) (b : α → Bool) : Prop :=
  ∀ a c, o.rel a c → b c=true → b a=true
def CutRel {α : Type u} (o : SO α) (b : α → Bool) (a c : α) : Prop :=
  (b a=false ∧ b c=true) ∨ (b a=b c ∧ o.rel a c)
def SO.cut {α : Type u} (o : SO α) (b : α → Bool) : SO α where
  rel := CutRel o b
  irrefl a := by
    unfold CutRel
    simp [o.irrefl]
  trans := by
    intro a c d h1 h2
    unfold CutRel at *
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · simp_all
    · exact Or.inl ⟨h1.1,h2.1 ▸ h1.2⟩
    · exact Or.inl ⟨h1.1.trans h2.1,h2.2⟩
    · exact Or.inr ⟨h1.1.trans h2.1,o.trans h1.2 h2.2⟩
  total := by
    intro a c h
    unfold CutRel
    cases ha : b a <;> cases hc : b c
    · simpa [ha,hc] using o.total h
    · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · simpa [ha,hc] using o.total h

theorem initial_false {α : Type u} (o : SO α) : Initial o (fun _ => false) := by
  simp [Initial]

theorem cut_false {α : Type u} (o : SO α) : o.cut (fun _ => false)=o := by
  apply SO.ext_rel
  intro a c
  simp [SO.cut,CutRel]

theorem cut_inverse_initial {α : Type u} (o : SO α) (b : α → Bool) :
    Initial (o.cut b) (fun a => !b a) := by
  intro a c hac hc
  change CutRel o b a c at hac
  rcases hac with hc'|hc'
  · simp [hc'.2] at hc
  · simpa [hc'.1] using hc

theorem cut_inverse {α : Type u} (o : SO α) (b : α → Bool) (hb : Initial o b) :
    (o.cut b).cut (fun a => !b a)=o := by
  apply SO.ext_rel
  intro a c
  change CutRel (o.cut b) (fun a => !b a) a c ↔ o.rel a c
  unfold CutRel
  change _ ∨ (_ ∧ CutRel o b a c) ↔ _
  unfold CutRel
  cases ha : b a <;> cases hc : b c
  · simp [ha,hc]
  · have hn : ¬o.rel a c := fun h => by have h' := hb a c h hc; simp [ha] at h'
    simp [ha,hc,hn]
  · have hne : a≠c := fun h => by subst c; simp_all
    have hn : ¬o.rel c a := fun h => by have h' := hb c a h ha; simp [hc] at h'
    have hh := (o.total hne).resolve_right hn
    simp [ha,hc,hh]
  · simp [ha,hc]

def Two.cut {α : Type u} (P : Two α) (bx byy : α → Bool) : Two α :=
  ⟨P.x.cut bx,P.y.cut byy⟩

theorem cut_emb {α : Type u} {β : Type v}
    {P : Two α} {Q : Two β} {f : α → β}
    (h : Emb P Q f) {bx byy : α → Bool} {cx cy : β → Bool}
    (hx : ∀ a, bx a=cx (f a)) (hy : ∀ a, byy a=cy (f a)) :
    Emb (P.cut bx byy) (Q.cut cx cy) f := by
  refine ⟨h.1,?_,?_⟩
  · intro a c; simp [Two.cut,SO.cut,CutRel,hx,h.2.1]
  · intro a c; simp [Two.cut,SO.cut,CutRel,hy,h.2.2]

end
end Toric
