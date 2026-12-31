import Majority

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
namespace Czedli

/-- A majority term on a set, retaining the three identities separately.
No assumption of symmetry on three distinct arguments. -/
structure MajorityTerm (X : Type*) where
  m : X → X → X → X
  id12 : ∀ a b : X, m a a b = a
  id13 : ∀ a b : X, m a b a = a
  id23 : ∀ a b : X, m b a a = a

variable {X A B : Type*}

def sum_m (MA : MajorityTerm A) (MB : MajorityTerm B) :
    Sum A B → Sum A B → Sum A B → Sum A B
  | Sum.inl a,Sum.inl b,Sum.inl d => Sum.inl (MA.m a b d)
  | Sum.inr a,Sum.inr b,Sum.inr d => Sum.inr (MB.m a b d)
  | a,_,_ => a

/-- Coordinatewise operation on the two sorts. The two single-sort
operations are majority terms and preserve the binary relation. -/
def ofRelation_majority (R : A → B → Prop) (MA : MajorityTerm A) (MB : MajorityTerm B)
    (h : ∀ a b d x y z, R a x → R b y → R d z → R (MA.m a b d) (MB.m x y z)) :
    (ofRelation R).Majority where
  m := sum_m MA MB
  same := by
    intro c a b d ha hb hd
    cases a <;> cases b <;> cases d <;> cases c <;> simp_all [sum_m]
  id12 := by
    intro a b he
    cases a <;> cases b <;> simp_all [sum_m,MA.id12,MB.id12]
  id13 := by
    intro a b he
    cases a <;> cases b <;> simp_all [sum_m,MA.id13,MB.id13]
  id23 := by
    intro a b he
    cases a <;> cases b <;> simp_all [sum_m,MA.id23,MB.id23]
  preserves := by
    intro c a b d x y z ha hb hd hax hby hdz
    cases a <;> cases b <;> cases d <;> cases x <;> cases y <;> cases z <;>
      simp_all [sum_m] <;> apply h <;> assumption

/-- Equivalence relation compatible with the majority term. Every
congruence of any algebra carrying that term has this property. -/
def Compatible (M : MajorityTerm X) (s : Setoid X) : Prop :=
  ∀ a b d a' b' d' : X, s.r a a' → s.r b b' → s.r d d' →
    s.r (M.m a b d) (M.m a' b' d')

def qmap (s : Setoid X) (x : X) : Quotient s := Quotient.mk s x

lemma qmap_surj (s : Setoid X) : Function.Surjective (qmap s) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

lemma qmap_eq_iff (s : Setoid X) {x y : X} : qmap s x = qmap s y ↔ s.r x y :=
  ⟨Quotient.exact,Quotient.sound⟩

def repr (s : Setoid X) (q : Quotient s) : X :=
  Classical.choose (qmap_surj s q)

lemma qmap_repr (s : Setoid X) (q : Quotient s) : qmap s (repr s q) = q :=
  Classical.choose_spec (qmap_surj s q)

def classM (M : MajorityTerm X) (s : Setoid X) (a b d : Quotient s) : Quotient s :=
  qmap s (M.m (repr s a) (repr s b) (repr s d))

/-- The explicit representative implementation is independent of
representatives precisely by compatibility of the equivalence. -/
theorem classM_hom (M : MajorityTerm X) (s : Setoid X) (h : Compatible M s)
    (a b d : X) :
    classM M s (qmap s a) (qmap s b) (qmap s d) = qmap s (M.m a b d) := by
  apply (qmap_eq_iff s).mpr
  apply h
  · exact (qmap_eq_iff s).mp (qmap_repr s (qmap s a))
  · exact (qmap_eq_iff s).mp (qmap_repr s (qmap s b))
  · exact (qmap_eq_iff s).mp (qmap_repr s (qmap s d))

def quotientMajority (M : MajorityTerm X) (s : Setoid X) (h : Compatible M s) :
    MajorityTerm (Quotient s) where
  m := classM M s
  id12 := by
    intro a b
    obtain ⟨x,rfl⟩ := qmap_surj s a
    obtain ⟨y,rfl⟩ := qmap_surj s b
    rw [classM_hom M s h,M.id12]
  id13 := by
    intro a b
    obtain ⟨x,rfl⟩ := qmap_surj s a
    obtain ⟨y,rfl⟩ := qmap_surj s b
    rw [classM_hom M s h,M.id13]
  id23 := by
    intro a b
    obtain ⟨x,rfl⟩ := qmap_surj s a
    obtain ⟨y,rfl⟩ := qmap_surj s b
    rw [classM_hom M s h,M.id23]

end Czedli
