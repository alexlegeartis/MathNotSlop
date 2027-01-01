import Pattern
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
namespace FA
open Letter

abbrev Rep (r : ℕ) (t : Word) := Fibre (out (r:=r)) t
abbrev Branch {r : ℕ} (t : Word) (p : Pair) := {z : Rep r t // z.val.1=p}

theorem rep_ext {r : ℕ} {t : Word} {p q : Rep r t}
    (hsel : p.val.1=q.val.1) (hleaf : ∀ i,p.val.2 i=q.val.2 i) : p=q :=
  Subtype.ext (Prod.ext hsel (funext hleaf))

theorem alpha_eq_of_rep {r : ℕ} {t : Word} (p q : Rep r t) :
    alpha p.val.1=alpha q.val.1 :=
  (out_components (p.property.trans q.property.symm)).1

theorem leaf_eq_of_rep {r : ℕ} {t : Word} (p q : Rep r t) (i : Fin r) :
    x p.val.1++beta (p.val.2 i)=x q.val.1++beta (q.val.2 i) :=
  congrFun (out_components (p.property.trans q.property.symm)).2 i

theorem leaf_beta_eq {r : ℕ} {t : Word} {p q : Rep r t} (hp : p.val.1=q.val.1) (i : Fin r) :
    beta (p.val.2 i)=beta (q.val.2 i) := by
  have H := leaf_eq_of_rep p q i
  rw [hp] at H
  exact List.append_cancel_left H

theorem bool_cases (p q z : Bool) (hne : p≠q) : z=p ∨ z=q := by
  cases p <;> cases q <;> cases z <;> simp_all

theorem embed_bool_cases {A : Type*} (e : A↪Bool) {p q : A} (hn : p≠q) (z : A) :
    z=p ∨ z=q := by
  rcases bool_cases (e p) (e q) (e z) (fun h=>hn (e.injective h)) with h|h
  · exact Or.inl (e.injective h)
  · exact Or.inr (e.injective h)

theorem selector_choices (B : MSBound) {r : ℕ} {t : Word} {p q : Rep r t}
    (hn : p.val.1≠q.val.1) (z : Rep r t) : z.val.1=p.val.1 ∨ z.val.1=q.val.1 := by
  obtain ⟨e⟩ := B u0 v0 w0 alpha_hyp (alpha p.val.1)
  let pp : Fibre alpha (alpha p.val.1) := ⟨p.val.1,rfl⟩
  let qq : Fibre alpha (alpha p.val.1) := ⟨q.val.1,alpha_eq_of_rep q p⟩
  let zz : Fibre alpha (alpha p.val.1) := ⟨z.val.1,alpha_eq_of_rep z p⟩
  rcases embed_bool_cases e (p:=pp) (q:=qq) (fun h=>hn (congrArg Subtype.val h)) zz with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

/-- For one fixed feasible selector, each leaf has at most two possibilities;
code each independent leaf by its published two-element fibre bound. -/
noncomputable def branchCode (B : MSBound) {r : ℕ} {t : Word} (p : Rep r t) :
    Branch (r:=r) t p.val.1 ↪ (Fin r→Bool) := by
  classical
  let e (i : Fin r) : Fibre beta (beta (p.val.2 i)) ↪ Bool :=
    Classical.choice (B [a] [b] [c] beta_hyp (beta (p.val.2 i)))
  let f (z : Branch (r:=r) t p.val.1) (i : Fin r) : Bool :=
    e i ⟨z.val.val.2 i,leaf_beta_eq z.property i⟩
  refine ⟨f,?_⟩
  intro z z' h
  apply Subtype.ext
  apply rep_ext (z.property.trans z'.property.symm)
  intro i
  have H := e i |>.injective (congrFun h i)
  exact congrArg Subtype.val H

/-- If both ordered selectors are feasible, the longer prefix forces the short
selector's beta target to start with a. Hence every short leaf is unique. -/
theorem shorter_unique (S : MSShape) {r : ℕ} {t : Word} {p q : Rep r t}
    (hl : (x p.val.1).length<(x q.val.1).length) {z z' : Rep r t}
    (hz : z.val.1=p.val.1) (hz' : z'.val.1=p.val.1) : z=z' := by
  obtain ⟨t',ht⟩ := alpha_advance S (alpha_eq_of_rep p q) hl
  apply rep_ext (hz.trans hz'.symm)
  intro i
  have H := leaf_eq_of_rep z q i
  rw [hz,ht] at H
  simp only [List.append_assoc] at H
  have hb : beta (z.val.2 i)=D0++t'++beta (q.val.2 i) := by
    exact (List.append_cancel_left H).trans (by simp only [List.append_assoc])
  obtain ⟨w,hw⟩ : ∃ w, D0++t'++beta (q.val.2 i)=a::w := by exact ⟨_,rfl⟩
  have e := leaf_beta_eq (hz.trans hz'.symm) i
  exact beta_unique_a S (hb.trans hw) (e.symm.trans (hb.trans hw))

/-- The extra single short branch uses none, and the long branch uses the Boolean word. -/
noncomputable def twoBranchCode (B : MSBound) (S : MSShape) {r : ℕ} {t : Word}
    (p q : Rep r t) (hl : (x p.val.1).length<(x q.val.1).length) :
    Rep r t ↪ Option (Fin r→Bool) := by
  classical
  have hn : p.val.1≠q.val.1 := by intro h; rw [h] at hl; omega
  let E := branchCode B q
  let code (z : Rep r t) : Option (Fin r→Bool) :=
    if h : z.val.1=q.val.1 then some (E ⟨z,h⟩) else none
  refine ⟨code,?_⟩
  intro z z' he
  by_cases hz : z.val.1=q.val.1 <;> by_cases hz' : z'.val.1=q.val.1
  · have H : E ⟨z,hz⟩=E ⟨z',hz'⟩ := by simpa [code,hz,hz'] using he
    exact congrArg Subtype.val (E.injective H)
  · simp [code,hz,hz'] at he
  · simp [code,hz,hz'] at he
  · have hp := (selector_choices B hn z).resolve_right hz
    have hp' := (selector_choices B hn z').resolve_right hz'
    exact shorter_unique S hl hp hp'

/-- The whole fibre injects into a set of size 2^r+1, including empty fibres and
the single-selector case. -/
theorem out_code (B : MSBound) (S : MSShape) (r : ℕ) (t : Word) :
    Nonempty (Rep r t ↪ Option (Fin r→Bool)) := by
  classical
  by_cases hne : Nonempty (Rep r t)
  · obtain ⟨p⟩ := hne
    by_cases h : ∃ q : Rep r t,q.val.1≠p.val.1
    · obtain ⟨q,hn⟩ := h
      have hlen := first_lengths_ne (u:=u0) (v:=v0) (w:=w0) (alpha_eq_of_rep q p) hn
      rcases lt_or_gt_of_ne hlen with hl|hl
      · exact ⟨twoBranchCode B S q p hl⟩
      · exact ⟨twoBranchCode B S p q hl⟩
    · have hsel (q : Rep r t) : q.val.1=p.val.1 := by
        by_contra hn
        exact h ⟨q,hn⟩
      let e := branchCode B p
      refine ⟨⟨fun z=>some (e ⟨z,hsel z⟩),?_⟩⟩
      intro z z' he
      exact congrArg Subtype.val (e.injective (Option.some.inj he))
  · exact ⟨⟨fun _=>none,fun z _ _=>False.elim (hne ⟨z⟩)⟩⟩

noncomputable def codeEquiv (r : ℕ) : Option (Fin r→Bool) ≃ Fin (2^r+1) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_option,Fintype.card_pi_const])

theorem out_upper (B : MSBound) (S : MSShape) (r : ℕ) (t : Word) :
    AtMost (2^r+1) (Rep r t) := by
  obtain ⟨e⟩ := out_code B S r t
  exact ⟨e.trans (codeEquiv r).toEmbedding⟩
end FA
