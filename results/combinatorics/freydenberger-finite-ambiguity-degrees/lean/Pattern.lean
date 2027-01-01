import Words
namespace FA
open Letter
abbrev Pattern (V : Type*) := List (Sum Letter V)
abbrev Var (r : ℕ) := Option (Fin r) × Bool
abbrev Sub (r : ℕ) := Pair × (Fin r → Pair)

def terminal {V : Type*} (w : Word) : Pattern V := w.map Sum.inl
def token {V : Type*} (v : V) : Pattern V := [Sum.inr v]
def eval {V : Type*} (s : V→NonemptyWord) (p : Pattern V) : Word :=
  p.flatMap (fun t=> t.elim (fun a=>[a]) (fun v=>(s v).val))

@[simp] theorem eval_append {V : Type*} (s : V→NonemptyWord) (p q : Pattern V) :
    eval s (p++q)=eval s p++eval s q := by simp [eval]
@[simp] theorem eval_terminal {V : Type*} (s : V→NonemptyWord) (w : Word) :
    eval s (terminal w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [terminal,eval] at ih ⊢; exact ih
@[simp] theorem eval_token {V : Type*} (s : V→NonemptyWord) (v : V) :
    eval s (token v)=(s v).val := by simp [eval,token]
@[simp] theorem eval_letterToken {V : Type*} (s : V→NonemptyWord) (a : Letter) :
    eval s ([Sum.inl a] : Pattern V)=[a] := rfl

def alphaPat (r : ℕ) : Pattern (Var r) :=
  componentWord (terminal u0) (terminal v0) (terminal w0)
    (token (none,false)) (token (none,true))

def leafPat {r : ℕ} (i : Fin r) : Pattern (Var r) :=
  token (none,false)++
    componentWord (terminal [a]) (terminal [b]) (terminal [c])
      (token (some i,false)) (token (some i,true))

/-- Actual literal pattern, with the original common variable X in every leaf. -/
def pattern (r : ℕ) : Pattern (Var r) :=
  pack (Sum.inl a) (Sum.inl b) r (alphaPat r) leafPat

def fromSub {r : ℕ} (z : Sub r) : Var r→NonemptyWord
  | (none,false) => z.1.1
  | (none,true) => z.1.2
  | (some i,false) => (z.2 i).1
  | (some i,true) => (z.2 i).2

def toSub {r : ℕ} (s : Var r→NonemptyWord) : Sub r :=
  ((s (none,false),s (none,true)),fun i=>(s (some i,false),s (some i,true)))

def subEquiv (r : ℕ) : (Var r→NonemptyWord) ≃ Sub r where
  toFun := toSub
  invFun := fromSub
  left_inv s := by
    funext p
    rcases p with ⟨o,b⟩
    cases o <;> cases b <;> rfl
  right_inv z := by
    apply Prod.ext
    · exact Prod.ext rfl rfl
    · funext i; exact Prod.ext rfl rfl

/-- Component outputs before the injective pack. -/
def leafOut {r : ℕ} (z : Sub r) (i : Fin r) : Word := x z.1++beta (z.2 i)
def out {r : ℕ} (z : Sub r) : Word :=
  pack a b r (alpha z.1) (leafOut z)
def litEval {r : ℕ} (s : Var r→NonemptyWord) : Word := eval s (pattern r)

theorem eval_pack {V : Type*} (s : V→NonemptyWord) (r : ℕ)
    (u : Pattern V) (v : Fin r→Pattern V) :
    eval s (pack (Sum.inl a) (Sum.inl b) r u v)=
    pack a b r (eval s u) (fun i=>eval s (v i)) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [pack,joinWord,eval_append,eval_letterToken,ih]

theorem eval_alphaPat (r : ℕ) (z : Sub r) :
    eval (fromSub z) (alphaPat r)=alpha z.1 := by
  simp [alphaPat,componentWord,alpha,component,x,y,fromSub]

theorem eval_leafPat {r : ℕ} (z : Sub r) (i : Fin r) :
    eval (fromSub z) (leafPat i)=leafOut z i := by
  simp [leafPat,componentWord,leafOut,beta,component,x,y,fromSub]

theorem eval_pattern (r : ℕ) (z : Sub r) : litEval (fromSub z)=out z := by
  simp only [litEval,pattern,eval_pack,eval_alphaPat,eval_leafPat,out]

theorem literal_eval (r : ℕ) (s : Var r→NonemptyWord) :
    litEval s=out (subEquiv r s) := by
  have H := eval_pattern r (subEquiv r s)
  change litEval ((subEquiv r).symm (subEquiv r s))=out (subEquiv r s) at H
  simpa only [Equiv.symm_apply_apply] using H

def fibreEquiv (r : ℕ) (t : Word) :
    Fibre (litEval (r:=r)) t ≃ Fibre (out (r:=r)) t where
  toFun z := ⟨subEquiv r z.val,(literal_eval r z.val).symm.trans z.property⟩
  invFun z := ⟨fromSub z.val,(eval_pattern r z.val).trans z.property⟩
  left_inv z := Subtype.ext ((subEquiv r).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((subEquiv r).apply_symm_apply z.val)

theorem out_components {r : ℕ} {p q : Sub r} (h : out p=out q) :
    alpha p.1=alpha q.1 ∧ leafOut p=leafOut q :=
  pack_injective (by decide : a≠b) r h

theorem mem_pack_head {A : Type*} (a b : A) (r : ℕ) {u : List A} {v : Fin r→List A}
    {z : A} (hz : z∈u) : z∈pack a b r u v := by
  cases r <;> simp [pack,joinWord,hz]

theorem mem_pack_tail {A : Type*} (a b : A) (r : ℕ) {u : List A} {v : Fin r→List A}
    (i : Fin r) {z : A} (hz : z∈v i) : z∈pack a b r u v := by
  induction r generalizing u with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    apply Fin.cases (motive:=fun j=>z∈v j → z∈pack a b (r+1) u v) ?_ ?_ i hz
    · intro h
      have h' := mem_pack_head a b r (v:=fun j=>v j.succ) h
      simp [pack,joinWord,h']
    · intro j h
      have h' := ih j (u:=v 0) (v:=fun k=>v k.succ) h
      simp [pack,joinWord,h']

/-- Every variable we count really occurs in the literal pattern. -/
theorem all_variables (r : ℕ) (v : Var r) : Sum.inr v∈pattern r := by
  rcases v with ⟨o,b⟩
  cases o with
  | none =>
    apply mem_pack_head
    cases b <;> simp [alphaPat,componentWord,token]
  | some i =>
    apply mem_pack_tail (i:=i)
    cases b <;> simp [leafPat,componentWord,token]

theorem pattern_nonempty (r : ℕ) : pattern r ≠ [] :=
  List.ne_nil_of_mem (all_variables r (none,false))

end FA
