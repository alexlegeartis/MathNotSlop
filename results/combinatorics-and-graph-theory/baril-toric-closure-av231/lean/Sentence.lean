import Logic
open Set
namespace Toric
noncomputable section

def keepF (skip : Bool) (i : ℕ) : FO := if skip then .neg (.eq i 0) else .truth

def domain (t : Tree Flags) (skip : Bool) (env : ℕ → Option t.shape.V) :
    Set (Option t.shape.V) := {v | skip=false ∨ v≠env 0}

instance domainFintype (t : Tree Flags) (skip : Bool) (env : ℕ → Option t.shape.V) :
    Fintype (domain t skip env) := Fintype.ofFinite _

theorem eval_keepF (t : Tree Flags) (skip : Bool) (env : ℕ → Option t.shape.V) (i : ℕ) :
    (keepF skip i).eval t env ↔ env i∈domain t skip env := by
  cases skip <;> simp [keepF,FO.eval,domain]

def shiftF (rel : ℕ → ℕ → FO) (active : Bool) (orig i j : ℕ) : FO :=
  if active then cutF rel (fun k => rel k orig) i j else rel i j

def optOrig (active : Bool) {α : Type*} (a : α) : Option α := if active then some a else none

theorem eval_shiftF (t : Tree Flags) (env : ℕ → Option t.shape.V)
    (r : ℕ → ℕ → FO) (o : SO (Option t.shape.V))
    (hr : ∀ i j, (r i j).eval t env ↔ o.rel (env i) (env j))
    (active : Bool) (orig i j : ℕ) :
    (shiftF r active orig i j).eval t env ↔
      (o.cut (originBits o (optOrig active (env orig)))).rel (env i) (env j) := by
  classical
  cases active
  · simpa [shiftF,optOrig,originBits,cut_false] using hr i j
  · rw [show shiftF r true orig i j=cutF r (fun k => r k orig) i j by rfl]
    rw [eval_cutF t env _ _ o.rel (fun v => o.rel v (env orig)) hr (fun k => hr k orig)]
    simpa [optOrig,originBits,cutAtom,SO.cut] using
      (cutAtom_bool o (originBits o (some (env orig))) (env i) (env j))

/-- All variables other than 0 (the excluded point if any) and the two
    possible origin variables (1,2) are bound locally. -/
def no231F (skip ax ay : Bool) : FO :=
  FO.all 3 (FO.all 4 (FO.all 5
    ((FO.conj (keepF skip 3) (.conj (keepF skip 4) (keepF skip 5))).impl
      (.neg (.conj (shiftF xF ax 1 3 4) (.conj (shiftF xF ax 1 4 5)
          (.conj (shiftF yF ay 2 5 3) (shiftF yF ay 2 3 4))))))))

def OnAvoid {α : Type*} (P : Two α) (S : Set α) (ox oy : Option α) : Prop :=
  ∀ a b c : α, a∈S → b∈S → c∈S →
    ¬((P.x.cut (originBits P.x ox)).rel a b ∧
      (P.x.cut (originBits P.x ox)).rel b c ∧
      (P.y.cut (originBits P.y oy)).rel c a ∧
      (P.y.cut (originBits P.y oy)).rel a b)

theorem eval_no231F (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V)
    (skip ax ay : Bool) :
    (no231F skip ax ay).eval t env ↔
      OnAvoid (decoded t hv) (domain t skip env) (optOrig ax (env 1)) (optOrig ay (env 2)) := by
  simp only [no231F,eval_all,eval_impl,FO.eval,eval_keepF,
    eval_shiftF t _ xF (decoded t hv).x (fun _ _ => eval_xF ..),
    eval_shiftF t _ yF (decoded t hv).y (fun _ _ => eval_yF ..)]
  unfold OnAvoid
  simp [domain,Function.update, and_imp]

/-- Pick either no origin (identity rotation) or a genuine retained point. -/
def memberCaseF (skip ax ay : Bool) : FO :=
  let φ := no231F skip ax ay
  let ψ := if ay then FO.ex 2 (.conj (keepF skip 2) φ) else φ
  if ax then FO.ex 1 (.conj (keepF skip 1) ψ) else ψ

def memberF (skip : Bool) : FO :=
  .disj (memberCaseF skip false false) (.disj (memberCaseF skip true false)
    (.disj (memberCaseF skip false true) (memberCaseF skip true true)))

def GoodOrigin {α : Type*} (S : Set α) (o : Option α) : Prop :=
  ∀ a, o=some a → a∈S

theorem eval_memberF_raw (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V)
    (skip : Bool) :
    (memberF skip).eval t env ↔ ∃ ox oy : Option (Option t.shape.V),
      GoodOrigin (domain t skip env) ox ∧ GoodOrigin (domain t skip env) oy ∧
        OnAvoid (decoded t hv) (domain t skip env) ox oy := by
  conv_lhs => simp [memberF,memberCaseF,FO.eval,eval_keepF,eval_no231F t hv,optOrig,domain,Function.update]
  change _ ↔ ∃ ox oy : Option (Option t.shape.V), GoodOrigin (domain t skip env) ox ∧ GoodOrigin (domain t skip env) oy ∧ OnAvoid (decoded t hv) (domain t skip env) ox oy
  constructor
  · rintro (h|⟨a,ha,h⟩|⟨b,hb,h⟩|⟨a,ha,b,hb,h⟩)
    · exact ⟨none,none,by simp [GoodOrigin],by simp [GoodOrigin],h⟩
    · exact ⟨some a,none,by simpa [GoodOrigin,domain] using ha,by simp [GoodOrigin],h⟩
    · exact ⟨none,some b,by simp [GoodOrigin],by simpa [GoodOrigin,domain] using hb,h⟩
    · exact ⟨some a,some b,by simpa [GoodOrigin,domain] using ha,by simpa [GoodOrigin,domain] using hb,h⟩
  · rintro ⟨ox,oy,hx,hy,h⟩
    cases ox <;> cases oy
    · exact Or.inl h
    · rename_i b
      exact Or.inr (Or.inr (Or.inl ⟨b,hy b rfl,h⟩))
    · rename_i a
      exact Or.inr (Or.inl ⟨a,hx a rfl,h⟩)
    · rename_i a b
      exact Or.inr (Or.inr (Or.inr ⟨a,hx a rfl,b,hy b rfl,h⟩))

theorem lift_origin {α : Type*} (S : Set α) (o : Option α) (h : GoodOrigin S o) :
    ∃ o' : Option S, o'.map Subtype.val=o := by
  cases o with
  | none => exact ⟨none,rfl⟩
  | some a => exact ⟨some ⟨a,h a rfl⟩,rfl⟩

theorem orig_map {α : Type*} (P : Two α) (S : Set α) (ox oy : Option S) :
    OnAvoid P S (ox.map Subtype.val) (oy.map Subtype.val) ↔
    Avoid231 ((Restrict P S).cut (originBits (Restrict P S).x ox) (originBits (Restrict P S).y oy)) := by
  classical
  have hh {o : SO α} (z : Option S) (a b : S) :
      (o.cut (originBits o (z.map Subtype.val))).rel a.val b.val ↔
        ((o.pull Subtype.val Subtype.val_injective).cut
          (originBits (o.pull Subtype.val Subtype.val_injective) z)).rel a b := by
    cases z <;> rfl
  constructor
  · intro h a b c hab hbc hca hval
    exact h a b c a.2 b.2 c.2 ⟨(hh ox ..).mpr hab,(hh ox ..).mpr hbc,
      (hh oy ..).mpr hca,(hh oy ..).mpr hval⟩
  · intro h a b c ha hb hc hpattern
    exact h ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ((hh ox ..).mp hpattern.1) ((hh ox ..).mp hpattern.2.1)
      ((hh oy ..).mp hpattern.2.2.1) ((hh oy ..).mp hpattern.2.2.2)

theorem mem_domain_equiv {α : Type*} [Fintype α] (P : Two α) (S : Set α) [Fintype S] :
    canon (Restrict P S)∈Torus Av231 ↔
      ∃ ox oy : Option α, GoodOrigin S ox ∧ GoodOrigin S oy ∧ OnAvoid P S ox oy := by
  rw [torus_origins]
  constructor
  · rintro ⟨ox,oy,h⟩
    refine ⟨ox.map Subtype.val,oy.map Subtype.val,?_,?_,(orig_map P S ox oy).2 h⟩
    · intro a ha; cases ox <;> simp_all
      subst a; exact ‹S›.2
    · intro a ha; cases oy <;> simp_all
      subst a; exact ‹S›.2
  · rintro ⟨ox,oy,hx,hy,h⟩
    obtain ⟨ox',hx'⟩ := lift_origin S ox hx
    obtain ⟨oy',hy'⟩ := lift_origin S oy hy
    refine ⟨ox',oy',?_⟩
    apply (orig_map P S ox' oy').1
    rwa [hx',hy']

theorem eval_memberF (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V)
    (skip : Bool) :
    (memberF skip).eval t env ↔ canon (Restrict (decoded t hv) (domain t skip env))∈Torus Av231 := by
  exact (eval_memberF_raw t hv env skip).trans (mem_domain_equiv _ _).symm

theorem full_domain_mem (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V) :
    canon (Restrict (decoded t hv) (domain t false env))∈Torus Av231 ↔
    canon (decoded t hv)∈Torus Av231 := by
  let e : (domain t false env) ≃ Option t.shape.V :=
    ⟨Subtype.val,fun a => ⟨a,by simp [domain]⟩,fun _ => rfl,fun _ => rfl⟩
  exact canon_equiv_mem (close_hereditary av231_hereditary true true) e
    (pull_emb _ _ Subtype.val_injective)

theorem deleted_domain_mem (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V) :
    canon (Restrict (decoded t hv) (domain t true env))∈Torus Av231 ↔
    canon (delete (decoded t hv) (env 0))∈Torus Av231 := by
  let e : (domain t true env) ≃ {a : Option t.shape.V // a≠env 0} :=
    ⟨fun a => ⟨a.val,by simpa [domain] using a.2⟩,fun a => ⟨a.val,by simpa [domain] using a.2⟩,
       fun _ => rfl,fun _ => rfl⟩
  exact canon_equiv_mem (close_hereditary av231_hereditary true true) e
    ⟨e.injective,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem delete_congr_mem {α : Type*} [Fintype α] [DecidableEq α] (P : Two α)
    (a b : α) (h : a=b) :
    canon (delete P a)∈Torus Av231 ↔ canon (delete P b)∈Torus Av231 := by
  subst b
  rfl

def basisF : FO := .conj validF (.conj (.neg (memberF false)) (FO.all 0 (memberF true)))

theorem eval_basisF (t : Tree Flags) (env : ℕ → Option t.shape.V) :
    basisF.eval t env ↔ BasisCode t := by
  simp only [basisF,FO.eval,eval_all,eval_validF]
  constructor
  · rintro ⟨hv,hn,hd⟩
    refine ⟨hv,(deleting_membership_iff_minimal (close_hereditary av231_hereditary true true) _).2 ⟨?_,?_⟩⟩
    · intro hm
      exact hn ((eval_memberF t hv env false).2 ((full_domain_mem t hv env).2 hm))
    · intro a
      have hh := (deleted_domain_mem t hv (Function.update env 0 a)).1
          ((eval_memberF t hv (Function.update env 0 a) true).1 (hd a))
      exact (delete_congr_mem (decoded t hv) (Function.update env 0 a 0) a (by simp [Function.update])).1 hh
  · rintro ⟨hv,hm⟩
    obtain ⟨hn,hd⟩ :=
      (deleting_membership_iff_minimal (close_hereditary av231_hereditary true true) _).1 hm
    refine ⟨hv,?_,?_⟩
    · intro h; exact hn ((full_domain_mem t hv env).1 ((eval_memberF t hv env false).1 h))
    · intro a
      apply (eval_memberF t hv (Function.update env 0 a) true).2
      apply (deleted_domain_mem t hv (Function.update env 0 a)).2
      exact (delete_congr_mem (decoded t hv) (Function.update env 0 a 0) a (by simp [Function.update])).2 (hd a)

end
end Toric
