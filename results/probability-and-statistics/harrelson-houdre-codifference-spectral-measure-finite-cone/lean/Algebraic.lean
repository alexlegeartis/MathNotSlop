import Feasible
open scoped BigOperators
namespace Codiff
noncomputable section

/-- Finite polynomial expressions with rational coefficients and
separate input parameters and existential unknowns. -/
inductive PExpr (V P : Type)
  | var : V → PExpr V P
  | param : P → PExpr V P
  | const : ℚ → PExpr V P
  | add : PExpr V P → PExpr V P → PExpr V P
  | sub : PExpr V P → PExpr V P → PExpr V P
  | mul : PExpr V P → PExpr V P → PExpr V P
deriving Inhabited

def PExpr.eval {V P : Type} (x : V→ℝ) (c : P→ℝ) : PExpr V P → ℝ
  | .var v => x v
  | .param k => c k
  | .const q => q
  | .add a b => a.eval x c+b.eval x c
  | .sub a b => a.eval x c-b.eval x c
  | .mul a b => a.eval x c*b.eval x c

def pSum {V P J : Type} (l : List J) (f : J→PExpr V P) : PExpr V P :=
  l.foldr (fun j e => .add (f j) e) (.const 0)

theorem pSum_eval {V P J : Type} [DecidableEq J] (x : V→ℝ) (c : P→ℝ)
    (s : Finset J) (f : J→PExpr V P) :
    (pSum s.toList f).eval x c=∑ j ∈ s,(f j).eval x c := by
  have E (l : List J) : (pSum l f).eval x c=(l.map fun j => (f j).eval x c).sum := by
    induction l with
    | nil => simp [pSum,PExpr.eval]
    | cons j l ih =>
      change (f j).eval x c+(pSum l f).eval x c=_
      rw [ih,List.map_cons,List.sum_cons]
  rw [E,Finset.sum_map_toList]

inductive PForm (V P : Type)
  | tru : PForm V P
  | eqZero : PExpr V P → PForm V P
  | geZero : PExpr V P → PForm V P
  | and : PForm V P → PForm V P → PForm V P
  | or : PForm V P → PForm V P → PForm V P
deriving Inhabited

def PForm.sat {V P : Type} (x : V→ℝ) (c : P→ℝ) : PForm V P → Prop
  | .tru => True
  | .eqZero a => a.eval x c=0
  | .geZero a => 0≤a.eval x c
  | .and f g => f.sat x c ∧ g.sat x c
  | .or f g => f.sat x c ∨ g.sat x c

def pAll {V P J : Type} (l : List J) (f : J→PForm V P) : PForm V P :=
  l.foldr (fun j g => .and (f j) g) .tru

theorem pAll_sat {V P J : Type} (x : V→ℝ) (c : P→ℝ)
    (l : List J) (f : J→PForm V P) :
    (pAll l f).sat x c ↔ ∀ j ∈ l,(f j).sat x c := by
  induction l with
  | nil => simp [pAll,PForm.sat]
  | cons j l ih =>
    change ((f j).sat x c ∧ (pAll l f).sat x c) ↔ _
    rw [ih]
    simp

abbrev Slots (m : ℕ) := Fin (2*m+1)
abbrev Coords (m : ℕ) := Fin (m+1)
abbrev Unknown (m : ℕ) := Slots m ⊕ ((Slots m × Coords m) ⊕ (Slots m × Coords m))
abbrev Param (m : ℕ) := Coords m × Bool
abbrev E (m : ℕ) := PExpr (Unknown m) (Param m)
abbrev F (m : ℕ) := PForm (Unknown m) (Param m)

def et {m} (l : Slots m) : E m := .var (.inl l)
def ea {m} (l : Slots m) (k : Coords m) : E m := .var (.inr (.inl (l,k)))
def eb {m} (l : Slots m) (k : Coords m) : E m := .var (.inr (.inr (l,k)))
def ep {m} (h : Coords m) (imag : Bool) : E m := .param (h,imag)

def ej {m} (l : Slots m) (k : Coords m) : E m :=
  .add (.mul (.const 2) (ea l k))
    (.add (.mul (ea l k) (ea l k)) (.mul (eb l k) (eb l k)))

def eLag {m} (l : Slots m) (k j : Coords m) (imag : Bool) : E m :=
  if imag then .sub (.mul (eb l k) (ea l j)) (.mul (ea l k) (eb l j))
  else .add (.mul (ea l k) (ea l j)) (.mul (eb l k) (eb l j))

def eMoment {m} (h : Coords m) (imag : Bool) : E m :=
  pSum (Finset.univ.toList) fun l : Slots m =>
    .mul (et l) (pSum (Finset.univ.toList) fun k : Coords m =>
      if hk : k.val+h.val<m+1 then eLag l k ⟨k.val+h.val,hk⟩ imag else .const 0)

def fSlot {m} (l : Slots m) : F m :=
  .and (.geZero (et l))
    (.or (pAll Finset.univ.toList fun k : Coords m => .eqZero (eb l k))
      (pAll Finset.univ.toList fun k : Coords m => .eqZero (ej l k)))

def fMoment {m} (h : Coords m) : F m :=
  .and (.eqZero (.sub (ep h false) (eMoment h false)))
    (.eqZero (.sub (ep h true) (eMoment h true)))

def feasibilityForm (m : ℕ) : F m :=
  .and (pAll Finset.univ.toList fSlot) (pAll Finset.univ.toList fMoment)

def paramValue {m} (c : Coords m→ℂ) (i : Param m) : ℝ :=
  if i.2 then (c i.1).im else (c i.1).re

def witnessValue {m} (t : Slots m→ℝ) (a b : Slots m→Coords m→ℝ) : Unknown m→ℝ
  | .inl l => t l
  | .inr (.inl (l,k)) => a l k
  | .inr (.inr (l,k)) => b l k

theorem eMoment_eval {m} (t : Slots m→ℝ) (a b : Slots m→Coords m→ℝ)
    (c : Coords m→ℂ) (h : Coords m) (imag : Bool) :
    (eMoment h imag).eval (witnessValue t a b) (paramValue c) =
      ∑ l,t l*(∑ k : Coords m,
        if hk : k.val+h.val<m+1 then
          if imag then b l k*a l ⟨k.val+h.val,hk⟩-a l k*b l ⟨k.val+h.val,hk⟩
          else a l k*a l ⟨k.val+h.val,hk⟩+b l k*b l ⟨k.val+h.val,hk⟩ else 0) := by
  unfold eMoment
  rw [pSum_eval]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [PExpr.eval,et,witnessValue]
  congr 1
  rw [pSum_eval]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases H : k.val+h.val<m+1
  · rw [dif_pos H,dif_pos H]
    cases imag <;> simp [eLag,ea,eb,PExpr.eval,witnessValue]
  · rw [dif_neg H,dif_neg H]
    simp [PExpr.eval]

theorem form_iff_witness {m} (c : Coords m→ℂ) (t : Slots m→ℝ)
    (a b : Slots m→Coords m→ℝ) :
    (feasibilityForm m).sat (witnessValue t a b) (paramValue c) ↔
      (∀ l,0≤t l) ∧
      (∀ l,(∀ k,b l k=0) ∨ (∀ k,2*a l k+a l k^2+b l k^2=0)) ∧
      ∀ h : Coords m,
      (c h).re = ∑ l,t l*(∑ k : Coords m,
        if hk : k.val+h.val<m+1 then
          a l k*a l ⟨k.val+h.val,hk⟩+b l k*b l ⟨k.val+h.val,hk⟩ else 0) ∧
      (c h).im = ∑ l,t l*(∑ k : Coords m,
        if hk : k.val+h.val<m+1 then
          b l k*a l ⟨k.val+h.val,hk⟩-a l k*b l ⟨k.val+h.val,hk⟩ else 0) := by
  unfold feasibilityForm
  simp only [PForm.sat,pAll_sat,Finset.mem_toList,Finset.mem_univ,true_implies,fSlot,fMoment,
    PExpr.eval,et,ea,eb,ep,ej,witnessValue,paramValue,Bool.false_eq_true,if_false,if_true,
    Rat.cast_ofNat,eMoment_eval,sub_eq_zero,pow_two]
  constructor
  · rintro ⟨h,j⟩
    refine ⟨fun l => (h l).1,?_,j⟩
    intro l
    rcases (h l).2 with H|H
    · exact Or.inl H
    · exact Or.inr fun k => by simpa [add_assoc] using H k
  · rintro ⟨h,j,k⟩
    refine ⟨fun l => ⟨h l,?_⟩,k⟩
    rcases j l with H|H
    · exact Or.inl H
    · exact Or.inr fun i => by simpa [add_assoc] using H i

theorem form_iff_feasible (m : ℕ) (c : Coords m→ℂ) :
    (∃ x : Unknown m→ℝ,(feasibilityForm m).sat x (paramValue c)) ↔ Feasible m c := by
  constructor
  · rintro ⟨x,hx⟩
    let t : Slots m→ℝ := fun l => x (.inl l)
    let a : Slots m→Coords m→ℝ := fun l k => x (.inr (.inl (l,k)))
    let b : Slots m→Coords m→ℝ := fun l k => x (.inr (.inr (l,k)))
    have he : witnessValue t a b=x := by
      funext i
      rcases i with l|⟨⟨l,k⟩|⟨l,k⟩⟩ <;> rfl
    rw [←he,form_iff_witness] at hx
    exact ⟨t,a,b,hx⟩
  · rintro ⟨t,a,b,h⟩
    exact ⟨witnessValue t a b,(form_iff_witness c t a b).mpr h⟩

end
end Codiff
