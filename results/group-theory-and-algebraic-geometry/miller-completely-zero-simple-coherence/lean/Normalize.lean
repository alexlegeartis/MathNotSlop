import Model
import Mathlib.Tactic.Push

namespace Miller
universe u v
variable {M : Type u} [Monoid M] {B : Type v} [RAct M B]
variable {n : ℕ} {F : Comp M n}

noncomputable def redirect (a b : F) (x : F) : F :=
  if idx x=idx a then b⋆value x else x

theorem redirect_hom (a b : F) : Hom (M:=M) (redirect a b) := by
  intro x t
  by_cases h : idx x=idx a
  · simp [redirect,h,act_mul]
  · simp [redirect,h]

theorem redirect_idem (a b : F)
    (h : idx b≠idx a ∨ value b*value b=value b) :
    ∀ x,redirect a b (redirect a b x)=redirect a b x := by
  intro x
  by_cases hx : idx x=idx a
  · rcases h with hn|he
    · simp [redirect,hx,hn]
    · by_cases hi : idx b=idx a
      · simp only [redirect,hx,if_pos,idx_act,hi,value_act]
        rw [← act_mul]
        have H : b⋆value b=b := comp_ext (by simp) (by simpa using he)
        rw [H]
      · simp [redirect,hx,hi]
  · simp [redirect,hx]

theorem redirect_same_image {π : F→B} (hπ : Hom (M:=M) π) (a b : F)
    (ha : value a=1) (hab : π a=π b) :
    ∀ x,π (redirect a b x)=π x := by
  intro x
  by_cases hx : idx x=idx a
  · have H : a⋆value x=x := comp_ext (by simpa using hx.symm) (by simp [ha])
    rw [redirect,if_pos hx,hπ,← hab,← hπ,H]
  · simp [redirect,hx]

theorem redirect_missing_top (S : Shape M) (hnew : S.newTop)
    (a b : F) (hb : idx b≠idx a ∨ value b≠1) :
    ∀ x,(redirect a b x).val≠(idx a,1) := by
  intro x hx
  by_cases hi : idx x=idx a
  · rcases hb with hn|hv
    · have H : idx (redirect a b x)=idx a := by
        change (redirect a b x).val.1 = (idx a,(1:M)).1
        exact congrArg (fun z : Fin n×M => z.1) hx
      rw [redirect,if_pos hi,idx_act] at H
      exact hn H
    · have H : value (redirect a b x)=1 := congrArg Prod.snd hx
      rw [redirect,if_pos hi,value_act] at H
      exact S.no_top hnew (value b) (value x) hv H
  · have H : idx (redirect a b x)=idx a := by
      change (redirect a b x).val.1 = (idx a,(1:M)).1
      exact congrArg (fun z : Fin n×M => z.1) hx
    rw [redirect,if_neg hi] at H
    exact hi H

def Normalized (S : Shape M) (R : Set (F×F)) : Prop :=
  ∀ a b, (a,b)∈R → a≠b → ¬top S a ∧ ¬top S b

theorem one_step (S : Shape M) {R : Set (F×F)} {π : F→B}
    (h : PresentedBy (M:=M) R π) (hn : ¬ Normalized S R) :
    ∃ (F' : Comp M n) (R' : Set (F'×F')) (π' : F'→B),
      PresentedBy (M:=M) R' π' ∧ (topIndices F').card<(topIndices F).card := by
  classical
  have H : ∃ a b : F, a≠b ∧ top S a ∧ π a=π b := by
    unfold Normalized at hn
    push Not at hn
    obtain ⟨a,b,hr,hab,hh⟩ := hn
    have H := (h.2.2.2 a b).mpr (gen_rel hr)
    by_cases ha : top S a
    · exact ⟨a,b,hab,ha,H⟩
    · exact ⟨b,a,hab.symm,hh ha,H.symm⟩
  obtain ⟨a,b,hab,⟨hs,ha⟩,hp⟩ := H
  have Bchoice : ∃ c : F, π a=π c ∧
      (idx c≠idx a ∨ value c*value c=value c) ∧
      (idx c≠idx a ∨ value c≠1) := by
    by_cases hi : idx b=idx a
    · have hv : value b≠1 := by
        intro he
        exact hab (comp_ext hi.symm (ha.trans he.symm))
      obtain ⟨e,he,hid,hse⟩ := S.local_idemp hs (value b) hv
      let c := a⋆e
      have hb : b⋆e=b := comp_ext (by simp) hse
      have hp' : π a=π c := by
        change π a=π (a⋆e)
        rw [h.2.1,hp,← h.2.1,hb]
      refine ⟨c,hp',Or.inr ?_,Or.inr ?_⟩
      · simpa [c,ha] using hid
      · simpa [c,ha] using he
    · exact ⟨b,hp,Or.inl hi,Or.inl hi⟩
  obtain ⟨c,hc,hid,hmiss⟩ := Bchoice
  let q := redirect a c
  have hq : Hom (M:=M) q := redirect_hom a c
  have hq_id : ∀ x,q (q x)=q x := redirect_idem a c hid
  let F' := imageComp F q hq
  let r := rangeQ q hq
  let j := rangeJ q hq
  have hjq : ∀ x,π (j (r x))=π x := by
    intro x
    change π (rangeJ q hq (rangeQ q hq x))=π x
    rw [rangeJQ]
    exact redirect_same_image h.2.1 a c ha hc x
  have hrj : ∀ x,r (j x)=x := rangeQJ q hq hq_id
  have htransfer := transfer h r j (rangeQ_hom q hq) (rangeJ_hom q hq) hjq hrj
  have ht : (idx a,(1:M))∈F.carrier := by
    have H : (idx a,(1:M))=a.val := Prod.ext rfl ha.symm
    rw [H]
    exact a.property
  exact ⟨F',_,_,htransfer,top_count_less F q hq (idx a) ht
    (redirect_missing_top S hs a c hmiss)⟩

theorem normalizeBound (S : Shape M) (k : ℕ) :
    ∀ (F : Comp M n) (R : Set (F×F)) (π : F→B),
      (topIndices F).card≤k → PresentedBy (M:=M) R π →
      ∃ (F' : Comp M n) (R' : Set (F'×F')) (π' : F'→B),
        PresentedBy (M:=M) R' π' ∧ Normalized S R' := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro F R π hk hπ
      classical
      by_cases hn : Normalized S R
      · exact ⟨F,R,π,hπ,hn⟩
      · obtain ⟨F',R',π',hP,hlt⟩ := one_step S hπ hn
        exact ih (topIndices F').card (lt_of_lt_of_le hlt hk) F' R' π' le_rfl hP

theorem normalize (S : Shape M) (hB : FP M B) :
    ∃ (n : ℕ) (F : Comp M n) (R : Set (F×F)) (π : F→B),
      PresentedBy (M:=M) R π ∧ Normalized S R := by
  obtain ⟨n,R,π,h⟩ := hB
  let F := whole M n
  let q : Fin n×M→F := fun x => ⟨x,Set.mem_univ _⟩
  let j : F→Fin n×M := fun x => x.val
  have hq : Hom (M:=M) q := by intro x m; rfl
  have hj : Hom (M:=M) j := by intro x m; rfl
  have hh := transfer h q j hq hj (fun _=>rfl) (fun _=>rfl)
  obtain ⟨F',R',π',hP,hn⟩ := normalizeBound S (topIndices F).card F _ _ le_rfl hh
  exact ⟨n,F',R',π',hP,hn⟩

end Miller
