import Origin
open Set
namespace Toric
noncomputable section

/-- First-order formulas in a fixed generic tree vocabulary. Inorder and
    postorder are MSO-definable on ordinary ordered binary trees; the domain
    here is the non-null vertices plus one distinguished extra root. -/
inductive FO where
  | truth
  | eq (i j : ℕ)
  | root (i : ℕ)
  | rank (post : Bool) (i j : ℕ)
  | flag (k : Fin 3) (i : ℕ)
  | neg (φ : FO)
  | conj (φ ψ : FO)
  | disj (φ ψ : FO)
  | ex (i : ℕ) (φ : FO)
  deriving DecidableEq

def rankAtom (t : Tree Flags) (post : Bool) : Option t.shape.V → Option t.shape.V → Prop
  | some a,some b => t.shape.rank post a<t.shape.rank post b
  | _,_ => False

def flagAtom (t : Tree Flags) (k : Fin 3) : Option t.shape.V → Prop
  | none => False
  | some a => if k.val=0 then bx t a=true else if k.val=1 then byy t a=true else below t a=true

def FO.eval (t : Tree Flags) (env : ℕ → Option t.shape.V) : FO → Prop
  | .truth => True
  | .eq i j => env i=env j
  | .root i => env i=none
  | .rank post i j => rankAtom t post (env i) (env j)
  | .flag k i => flagAtom t k (env i)
  | .neg φ => ¬φ.eval t env
  | .conj φ ψ => φ.eval t env ∧ ψ.eval t env
  | .disj φ ψ => φ.eval t env ∨ ψ.eval t env
  | .ex i φ => ∃ a : Option t.shape.V, φ.eval t (Function.update env i a)

def FO.impl (φ ψ : FO) : FO := .disj (.neg φ) ψ
def FO.iffF (φ ψ : FO) : FO := .conj (φ.impl ψ) (ψ.impl φ)
def FO.all (i : ℕ) (φ : FO) : FO := .neg (.ex i (.neg φ))

@[simp] theorem eval_impl (t : Tree Flags) (env : ℕ → Option t.shape.V) (a b : FO) :
    (a.impl b).eval t env ↔ a.eval t env → b.eval t env := by
  classical
  change (¬a.eval t env ∨ b.eval t env) ↔ (a.eval t env → b.eval t env)
  tauto

@[simp] theorem eval_iffF (t : Tree Flags) (env : ℕ → Option t.shape.V) (a b : FO) :
    (a.iffF b).eval t env ↔ (a.eval t env ↔ b.eval t env) := by
  simp [FO.iffF,FO.eval,iff_def]

@[simp] theorem eval_all (t : Tree Flags) (env : ℕ → Option t.shape.V) (i : ℕ) (a : FO) :
    (FO.all i a).eval t env ↔ ∀ v : Option t.shape.V, a.eval t (Function.update env i v) := by
  classical
  simp [FO.all,FO.eval]

def normalF (i : ℕ) : FO := .neg (.root i)

def cutF (r : ℕ → ℕ → FO) (b : ℕ → FO) (i j : ℕ) : FO :=
  .disj (.conj (.neg (b i)) (b j)) (.conj ((b i).iffF (b j)) (r i j))

def cutAtom {α : Type*} (r : α → α → Prop) (b : α → Prop) (v w : α) : Prop :=
  (¬b v ∧ b w) ∨ ((b v ↔ b w) ∧ r v w)

theorem eval_cutF (t : Tree Flags) (env : ℕ → Option t.shape.V)
    (r : ℕ → ℕ → FO) (b : ℕ → FO)
    (R : Option t.shape.V → Option t.shape.V → Prop) (B : Option t.shape.V → Prop)
    (hr : ∀ i j, (r i j).eval t env ↔ R (env i) (env j))
    (hb : ∀ i, (b i).eval t env ↔ B (env i)) (i j : ℕ) :
    (cutF r b i j).eval t env ↔ cutAtom R B (env i) (env j) := by
  simp only [cutF,FO.eval,eval_iffF,hr,hb,cutAtom]

theorem cutAtom_bool {α : Type*} (o : SO α) (b : α → Bool) (a c : α) :
    cutAtom o.rel (fun v => b v=true) a c ↔ CutRel o b a c := by
  unfold cutAtom CutRel
  cases ba : b a <;> cases bc : b c <;> simp [ba,bc]

def rotF (post : Bool) (i j : ℕ) : FO :=
  cutF (FO.rank post) (FO.flag (if post then 1 else 0)) i j

theorem eval_rotF (t : Tree Flags) (env : ℕ → Option t.shape.V) (post : Bool) (i j : ℕ) :
    (rotF post i j).eval t env ↔
      cutAtom (rankAtom t post) (flagAtom t (if post then 1 else 0)) (env i) (env j) :=
  eval_cutF t env _ _ _ _ (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) _ _

theorem rotF_some (t : Tree Flags) (env : ℕ → Option t.shape.V) (i j : ℕ)
    (a b : t.shape.V) (hi : env i=some a) (hj : env j=some b) (post : Bool) :
    (rotF post i j).eval t env ↔
      if post then (rotated t).y.rel a b else (rotated t).x.rel a b := by
  rw [eval_rotF,hi,hj]
  cases post
  · exact cutAtom_bool (treeOrders t.shape).x (bx t) a b
  · exact cutAtom_bool (treeOrders t.shape).y (byy t) a b

def initialF (r : ℕ → ℕ → FO) (b : ℕ → FO) : FO :=
  FO.all 1 (FO.all 2 ((FO.conj (normalF 1) (.conj (normalF 2) (.conj (r 1 2) (b 2)))).impl (b 1)))

theorem eval_initialF (t : Tree Flags) (env : ℕ → Option t.shape.V)
    (r : ℕ → ℕ → FO) (b : ℕ → FO)
    (R : Option t.shape.V → Option t.shape.V → Prop) (B : Option t.shape.V → Prop)
    (hr : ∀ env i j, (r i j).eval t env ↔ R (env i) (env j))
    (hb : ∀ env i, (b i).eval t env ↔ B (env i)) :
    (initialF r b).eval t env ↔
       ∀ v w : Option t.shape.V, v≠none → w≠none → R v w → B w → B v := by
  simp [initialF,eval_all,eval_impl,normalF,FO.eval,hr,hb,and_imp]

def validF : FO :=
  .conj (initialF (FO.rank false) (FO.flag 0))
    (.conj (initialF (FO.rank true) (FO.flag 1))
      (initialF (rotF true) (FO.flag 2)))

theorem initial_option_iff {α : Type*} {R : Option α → Option α → Prop}
    {B : Option α → Prop} :
    (∀ v w : Option α, v≠none → w≠none → R v w → B w → B v) ↔
      (∀ a b : α, R (some a) (some b) → B (some b) → B (some a)) := by
  constructor
  · intro h a b
    exact h _ _ (by simp) (by simp)
  · intro h v w hv hw
    cases v <;> cases w <;> simp_all <;> exact h _ _

theorem eval_validF (t : Tree Flags) (env : ℕ → Option t.shape.V) :
    validF.eval t env ↔ Valid t := by
  unfold validF
  simp only [FO.eval]
  rw [eval_initialF t env _ _ _ _ (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl),
      eval_initialF t env _ _ _ _ (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl),
      eval_initialF t env _ _ _ _ (fun _ _ _ => eval_rotF ..) (fun _ _ => Iff.rfl)]
  simp only [initial_option_iff]
  change (_ ∧ _ ∧ ∀ a b, cutAtom (rankAtom t true) (flagAtom t 1) (some a) (some b) →
      below t b=true → below t a=true) ↔ _
  have he (a b : t.shape.V) :
      cutAtom (rankAtom t true) (flagAtom t 1) (some a) (some b) ↔ (rotated t).y.rel a b :=
    cutAtom_bool (treeOrders t.shape).y (byy t) a b
  simp only [he]
  rfl

/-- The extra root is the rightmost restored point. The marked initial segment
    of the rotated value order lies below that root. -/
def xF (i j : ℕ) : FO :=
  .disj (.conj (normalF i) (.root j))
    (.conj (normalF i) (.conj (normalF j) (rotF false i j)))
def yF (i j : ℕ) : FO :=
  .disj (.conj (.root i) (.conj (normalF j) (.neg (.flag 2 j))))
    (.disj (.conj (normalF i) (.conj (.root j) (.flag 2 i)))
      (.conj (normalF i) (.conj (normalF j) (rotF true i j))))

theorem eval_xF (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V) (i j : ℕ) :
    (xF i j).eval t env ↔ (decoded t hv).x.rel (env i) (env j) := by
  simp only [xF,normalF,FO.eval,eval_rotF]
  generalize ha : env i=a
  generalize hb : env j=b
  cases a <;> cases b <;> simp [decoded,SO.insert,InsertRel]
  exact cutAtom_bool (treeOrders t.shape).x (bx t) _ _

theorem eval_yF (t : Tree Flags) (hv : Valid t) (env : ℕ → Option t.shape.V) (i j : ℕ) :
    (yF i j).eval t env ↔ (decoded t hv).y.rel (env i) (env j) := by
  simp only [yF,normalF,FO.eval,eval_rotF]
  generalize ha : env i=a
  generalize hb : env j=b
  cases a <;> cases b <;> simp [decoded,SO.insert,InsertRel,flagAtom]
  all_goals first | exact cutAtom_bool (treeOrders t.shape).y (byy t) _ _ | (rename_i b; cases below t b <;> rfl)

end
end Toric
