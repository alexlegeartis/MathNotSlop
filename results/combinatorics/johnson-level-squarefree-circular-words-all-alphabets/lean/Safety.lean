import Base

open List
namespace Johnson
variable {α β : Type*}

-- Erase all newly introduced letters, retaining precisely the original alphabet.
def oldLetter : α ⊕ β → Option α
  | Sum.inl a => some a
  | Sum.inr _ => none

def project (w : List (α ⊕ β)) : List α := w.filterMap oldLetter

@[simp] theorem project_nil : project ([] : List (α ⊕ β))=[] := rfl
@[simp] theorem project_old (a : α) (w : List (α ⊕ β)) :
    project (Sum.inl a::w)=a::project w := rfl
@[simp] theorem project_new (a : β) (w : List (α ⊕ β)) :
    project (Sum.inr a::w)=project w := rfl

@[simp] theorem project_append (u v : List (α ⊕ β)) :
    project (u++v)=project u++project v := List.filterMap_append

@[simp] theorem project_map_new (g : List β) :
    project (g.map Sum.inr : List (α ⊕ β))=[] := by
  induction g with
  | nil => rfl
  | cons a g ih => simpa using ih

def SafeRuns (w : List (α ⊕ β)) : Prop :=
  ∀ u : List (α ⊕ β), u <:+: w → project u=[] → u.Nodup

def StartsOld (w : List (α ⊕ β)) : Prop :=
  w=[] ∨ ∃ a : α,∃ t : List (α ⊕ β), w=Sum.inl a::t

theorem safe_nil : SafeRuns ([] : List (α ⊕ β)) := by
  intro u h _
  have hu : u=[] := by simpa using h.sublist
  rw [hu]
  exact List.nodup_nil

-- A new-only prefix cannot pass an original letter.
theorem new_prefix (g t u : List (α ⊕ β)) (a : α)
    (h : u <+: g++Sum.inl a::t) (hu : project u=[]) : u <+: g := by
  by_cases hlen : u.length ≤ g.length
  · exact (List.isPrefix_append_of_length hlen).mp h
  have hp : (g++[Sum.inl a]) <+: (g++Sum.inl a::t) := by
    exact ⟨t,by simp [List.append_assoc]⟩
  have hpre : g++[Sum.inl a] <+: u :=
    List.prefix_of_prefix_length_le hp h (by simp; omega)
  have hproj := hpre.filterMap (oldLetter : α⊕β→Option α)
  change project (g++[Sum.inl a]) <+: project u at hproj
  rw [hu,project_append] at hproj
  have he := List.prefix_nil.mp hproj
  simp at he

theorem safe_old_cons (a : α) (w : List (α ⊕ β)) (hw : SafeRuns w) :
    SafeRuns (Sum.inl a::w) := by
  intro u hu hp
  rcases List.infix_cons_iff.mp hu with H|H
  · have hh : u <+: ([] : List (α ⊕ β)) :=
      new_prefix [] w u a (by simpa using H) hp
    rw [List.prefix_nil.mp hh]
    exact List.nodup_nil
  · exact hw u H hp

-- A block of distinct gap letters can be followed by an old-headed safe list.
theorem safe_gap_append (g t : List (α ⊕ β)) (hg : g.Nodup)
    (ht : StartsOld t) (hS : SafeRuns t) : SafeRuns (g++t) := by
  induction g with
  | nil => simpa using hS
  | cons a g ih =>
    intro u hu hp
    rcases List.infix_cons_iff.mp hu with H|H
    · rcases ht with ht|⟨b,t',ht⟩
      · have hh : u <+: a::g := by simpa [ht] using H
        exact hh.nodup hg
      · have hh : u <+: (a::g)++Sum.inl b::t' := by simpa [ht] using H
        exact (new_prefix (a::g) t' u b hh hp).nodup hg
    · exact ih (List.nodup_cons.mp hg).2 u H hp

-- Gap j follows the j-th old letter (including the closing gap).
def weave (gap : ℕ→List β) : List α → ℕ → List (α⊕β)
  | [],_ => []
  | a::v,i => Sum.inl a :: ((gap i).map Sum.inr ++ weave gap v (i+1))

theorem weave_project (gap : ℕ→List β) (v : List α) (i : ℕ) :
    project (weave gap v i)=v := by
  induction v generalizing i with
  | nil => rfl
  | cons a v ih => simp [weave,ih]

theorem weave_start (gap : ℕ→List β) (v : List α) (i : ℕ)
    (t : List (α⊕β)) (ht : StartsOld t) : StartsOld (weave gap v i++t) := by
  cases v with
  | nil => simpa [weave] using ht
  | cons a v => exact Or.inr ⟨a,_,rfl⟩

theorem weave_safe_tail (gap : ℕ→List β) (hg : ∀ j,(gap j).Nodup)
    (v : List α) (i : ℕ) (t : List (α⊕β))
    (ht : StartsOld t) (hs : SafeRuns t) : SafeRuns (weave gap v i++t) := by
  induction v generalizing i with
  | nil => simpa [weave] using hs
  | cons a v ih =>
    rw [weave,List.cons_append,List.append_assoc]
    apply safe_old_cons
    apply safe_gap_append
    · exact (hg i).map (fun _ _ h=>Sum.inr.inj h)
    · exact weave_start gap v (i+1) t ht
    · exact ih (i+1)

theorem weave_safe_double (gap : ℕ→List β) (hg : ∀ j,(gap j).Nodup)
    (v : List α) (i : ℕ) :
    SafeRuns (weave gap v i++weave gap v i) := by
  have ht : StartsOld (weave gap v i) := by
    simpa using weave_start gap v i [] (Or.inl rfl)
  have hs : SafeRuns (weave gap v i) := by
    simpa using weave_safe_tail gap hg v i [] (Or.inl rfl) safe_nil
  exact weave_safe_tail gap hg v i _ ht hs

theorem weave_csf (gap : ℕ→List β) (hg : ∀ j,(gap j).Nodup)
    (v : List α) (i : ℕ) (hv : CSF v) : CSF (weave gap v i) := by
  intro a b u hab hu hf
  by_cases hp : project u=[]
  · have H : (b++a) <:+: (weave gap v i++weave gap v i) := by
      refine ⟨a,b,?_⟩
      rw [hab]
      simp only [List.append_assoc]
    have hn := weave_safe_double gap hg v i (u++u) (hf.trans H) (by simp [hp])
    obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil hu
    have hm : x∈u := by rw [hx]; simp
    exact (List.nodup_append.mp hn).2.2 x hm x hm rfl
  · have hs : v=project a++project b := by
      rw [←project_append,←hab,weave_project]
    have hf' := hf.filterMap (oldLetter : α⊕β→Option α)
    change project (u++u) <:+: project (b++a) at hf'
    rw [project_append,project_append] at hf'
    exact hv _ _ _ hs hp hf'

end Johnson
