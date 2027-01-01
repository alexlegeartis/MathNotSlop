import Base
open Set
namespace Toric
universe u v
noncomputable section

def Allowed {α : Type u} (active : Bool) (b : α → Bool) : Prop :=
  active=false → ∀ a, b a=false

/-- Two independent coordinate rotations, with inactive coordinates unchanged. -/
def Close (C : Set Perm) (cx cy : Bool) : Set Perm :=
  {Q | ∃ P : Two (Fin Q.1), (⟨Q.1,P⟩ : Perm)∈C ∧
    ∃ bx byy : Fin Q.1 → Bool, Initial P.x bx ∧ Initial P.y byy ∧
      Allowed cx bx ∧ Allowed cy byy ∧ Q.2=P.cut bx byy}

def Cyclic (C : Set Perm) := Close C true false
def Lift (C : Set Perm) := Close C false true
def Torus (C : Set Perm) := Close C true true

theorem close_hereditary {C : Set Perm} (hC : Hereditary C) (cx cy : Bool) :
    Hereditary (Close C cx cy) := by
  intro R Q hQ hRQ
  obtain ⟨f,hf⟩ := hRQ
  obtain ⟨P,hP,bx,byy,hx,hy,hcx,hcy,hQ⟩ := hQ
  let U := P.pull f hf.1
  let ux := bx∘f
  let uy := byy∘f
  have hU : (⟨R.1,U⟩ : Perm)∈C := hC hP ⟨f,pull_emb P f hf.1⟩
  have hux : Initial U.x ux := fun a b ha hb => hx (f a) (f b) ha hb
  have huy : Initial U.y uy := fun a b ha hb => hy (f a) (f b) ha hb
  have he : Emb (U.cut ux uy) Q.2 f := by
    rw [hQ]
    exact cut_emb (pull_emb P f hf.1) (fun _ => rfl) (fun _ => rfl)
  refine ⟨U,hU,ux,uy,hux,huy,fun h a => hcx h (f a),fun h a => hcy h (f a),?_⟩
  exact Two.ext_rel (fun a b => (hf.2.1 a b).trans (he.2.1 a b).symm)
    (fun a b => (hf.2.2 a b).trans (he.2.2 a b).symm)

theorem close_contains {C : Set Perm} (cx cy : Bool) : C ⊆ Close C cx cy := by
  intro P hP
  refine ⟨P.2,?_,fun _ => false,fun _ => false,initial_false _,initial_false _,?_,?_,?_⟩
  · cases P; exact hP
  · simp [Allowed]
  · simp [Allowed]
  · exact Two.ext_rel (by simp [Two.cut,cut_false]) (by simp [Two.cut,cut_false])

theorem torus_iff_inverted {C : Set Perm} {Q : Perm} :
    Q∈Torus C ↔ ∃ bx byy : Fin Q.1 → Bool, Initial Q.2.x bx ∧ Initial Q.2.y byy ∧
      (⟨Q.1,Q.2.cut bx byy⟩ : Perm)∈C := by
  constructor
  · rintro ⟨P,hP,bx,byy,hx,hy,_,_,hQ⟩
    refine ⟨fun a => !bx a,fun a => !byy a,?_,?_,?_⟩
    · rw [hQ]; exact cut_inverse_initial _ _
    · rw [hQ]; exact cut_inverse_initial _ _
    · have he : Q.2.cut (fun a => !bx a) (fun a => !byy a)=P := by
        rw [hQ]
        exact Two.ext_rel (by simp [Two.cut,cut_inverse _ _ hx]) (by simp [Two.cut,cut_inverse _ _ hy])
      simpa only [he] using hP
  · rintro ⟨bx,byy,hx,hy,hC⟩
    refine ⟨Q.2.cut bx byy,hC,fun a => !bx a,fun a => !byy a,cut_inverse_initial _ _,
      cut_inverse_initial _ _,by simp [Allowed],by simp [Allowed],?_⟩
    exact Two.ext_rel (by simp [Two.cut,cut_inverse _ _ hx]) (by simp [Two.cut,cut_inverse _ _ hy])

def LabWQO {α : Type u} (C : Set Perm) (r : α → α → Prop) : Prop :=
  ∀ (P : ℕ → Perm), (∀ n, P n ∈ C) →
    ∀ l : (n : ℕ) → Fin (P n).1 → α,
      ∃ i j : ℕ, i<j ∧ ∃ f : Fin (P i).1 → Fin (P j).1,
        Emb (P i).2 (P j).2 f ∧ ∀ a, r (l i a) (l j (f a))

def LWQO (C : Set Perm) : Prop := ∀ (α : Type u) (r : α → α → Prop),
  IsPreorder α r → WellQuasiOrdered r → LabWQO C r

def EqWQO (C : Set Perm) (p : ℕ) : Prop :=
  LabWQO C (fun a b : Fin p => a=b)

theorem LabWQO.subset {α : Type u} {r : α → α → Prop} {C D : Set Perm}
    (h : LabWQO C r) (hD : D ⊆ C) : LabWQO D r := by
  intro P hp l
  exact h P (fun n => hD (hp n)) l

theorem LWQO.subset {C D : Set Perm} (h : LWQO.{u} C) (hD : D ⊆ C) :
    LWQO.{u} D := fun α r hp hr => (h α r hp hr).subset hD

theorem LabWQO.transfer {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop}
    {C : Set Perm} (h : LabWQO C s) (f : α → β)
    (hf : ∀ a b, s (f a) (f b) → r a b) : LabWQO C r := by
  intro P hp l
  obtain ⟨i,j,hij,g,hg,hl⟩ := h P hp (fun n a => f (l n a))
  exact ⟨i,j,hij,g,hg,fun a => hf _ _ (hl a)⟩

/-- General cut-bit lemma: equality of marks is sufficient to preserve both rotated orders. -/
theorem close_wqo_aux {α : Type u} {B : Type v} {r : α → α → Prop}
    {C : Set Perm} (cx cy : Bool)
    (mark : Bool → Bool → B)
    (hmark : ∀ a b c d,
      (cx=false → a=false) → (cy=false → b=false) →
      (cx=false → c=false) → (cy=false → d=false) →
      mark a b=mark c d → a=c ∧ b=d)
    (h : LabWQO C (fun a b : B × α => a.1=b.1 ∧ r a.2 b.2)) :
    LabWQO (Close C cx cy) r := by
  classical
  intro Q hQ l
  choose P hP bx byy hx hy hcx hcy he using hQ
  let U : ℕ → Perm := fun n => ⟨(Q n).1,P n⟩
  have hU : ∀ n, U n∈C := hP
  let l' : (n : ℕ) → Fin (U n).1 → B × α := fun n a => (mark (bx n a) (byy n a), l n a)
  obtain ⟨i,j,hij,f,hf,hl⟩ := h U hU l'
  have hb (a : Fin (Q i).1) : bx i a=bx j (f a) ∧ byy i a=byy j (f a) :=
    hmark _ _ _ _ (fun h => hcx i h a) (fun h => hcy i h a)
      (fun h => hcx j h (f a)) (fun h => hcy j h (f a)) (hl a).1
  refine ⟨i,j,hij,f,?_,fun a => (hl a).2⟩
  rw [he i,he j]
  exact cut_emb hf (fun a => (hb a).1) (fun a => (hb a).2)

theorem bits_product_wqo {α : Type u} {B : Type v} [Finite B] {r : α → α → Prop}
    (h : WellQuasiOrdered r) : WellQuasiOrdered (fun a b : B × α => a.1=b.1 ∧ r a.2 b.2) := by
  letI : IsPreorder B Eq := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans }
  exact (Finite.wellQuasiOrdered (fun a b : B => a=b)).prod h

theorem bits_product_preorder {α : Type u} {B : Type v} {r : α → α → Prop}
    (h : IsPreorder α r) : IsPreorder (B × α) (fun a b => a.1=b.1 ∧ r a.2 b.2) := by
  letI : IsPreorder α r := h
  refine { refl := ?_, trans := ?_ }
  · intro a; exact ⟨rfl,refl_of r _⟩
  · intro a b c hab hbc; exact ⟨hab.1.trans hbc.1,_root_.trans hab.2 hbc.2⟩

theorem torus_lwqo {C : Set Perm} (h : LWQO.{u} C) : LWQO.{u} (Torus C) := by
  intro α r hp hr
  apply close_wqo_aux true true (fun a b => (a,b))
  · simp
  · exact h _ _ (bits_product_preorder hp) (bits_product_wqo hr)

theorem cyclic_lwqo {C : Set Perm} (h : LWQO.{u} C) : LWQO.{u} (Cyclic C) := by
  intro α r hp hr
  apply close_wqo_aux true false (fun a _ => a)
  · intro a b c d _ hb _ hd he
    exact ⟨he,(hb rfl).trans (hd rfl).symm⟩
  · exact h _ _ (bits_product_preorder hp) (bits_product_wqo hr)

theorem lift_lwqo {C : Set Perm} (h : LWQO.{u} C) : LWQO.{u} (Lift C) := by
  intro α r hp hr
  apply close_wqo_aux false true (fun _ b => b)
  · intro a b c d ha _ hc _ he
    exact ⟨(ha rfl).trans (hc rfl).symm,he⟩
  · exact h _ _ (bits_product_preorder hp) (bits_product_wqo hr)

theorem fin_product_label {B : Type} [Fintype B] {C : Set Perm} (p : ℕ)
    (h : EqWQO C (Fintype.card B*p)) :
    LabWQO C (fun a b : B × Fin p => a.1=b.1 ∧ a.2=b.2) := by
  let e : B × Fin p ≃ Fin (Fintype.card B*p) :=
    Fintype.equivOfCardEq (by simp)
  apply LabWQO.transfer h e
  intro a b he
  exact ⟨congrArg Prod.fst (e.injective he),congrArg Prod.snd (e.injective he)⟩

theorem torus_finite_labels {C : Set Perm} (p : ℕ) (h : EqWQO C (4*p)) : EqWQO (Torus C) p := by
  apply close_wqo_aux true true (fun a b => (a,b))
  · simp
  · exact fin_product_label (B:=Bool×Bool) p (by simpa using h)

theorem cyclic_finite_labels {C : Set Perm} (p : ℕ) (h : EqWQO C (2*p)) : EqWQO (Cyclic C) p := by
  apply close_wqo_aux true false (fun a _ => a)
  · intro a b c d _ hb _ hd he
    exact ⟨he,(hb rfl).trans (hd rfl).symm⟩
  · exact fin_product_label (B:=Bool) p (by simpa using h)

theorem lift_finite_labels {C : Set Perm} (p : ℕ) (h : EqWQO C (2*p)) : EqWQO (Lift C) p := by
  apply close_wqo_aux false true (fun _ b => b)
  · intro a b c d ha _ hc _ he
    exact ⟨(ha rfl).trans (hc rfl).symm,he⟩
  · exact fin_product_label (B:=Bool) p (by simpa using h)

end
end Toric
