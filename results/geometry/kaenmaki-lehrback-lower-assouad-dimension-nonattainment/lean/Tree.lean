import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

namespace LowerAssouad

abbrev Digit := Fin 3
abbrev Word := List Digit

/-- A low state with period n+1, countdown r+1, flag recording an all-zero block prefix.
    Digit 0,1,2 correspond to source digits 1,2,3. -/
inductive State where
  | spine (h : ℕ)
  | low (n r : ℕ) (clean : Bool)
  | full
  deriving DecidableEq

def root := State.spine 0

def children : State → Finset Digit
  | .spine _ => {0,1}
  | .low _ 0 _ => {0,1}
  | .low _ (_+1) _ => Finset.univ
  | .full => Finset.univ

def step : State → Digit → State
  | .spine h, a => if a=0 then .spine (h+1) else .low h h true
  | .low n 0 c, a => if c=true ∧ a=0 then .full else .low n n true
  | .low n (r+1) c, a => .low n r (c && decide (a=0))
  | .full,_ => .full

def valid : State → Word → Prop
  | _,[] => True
  | s,a::w => a∈children s ∧ valid (step s a) w

def walk : State → Word → State
  | s,[] => s
  | s,a::w => walk (step s a) w

theorem walk_append (s : State) (v w : Word) :
    walk s (v++w) = walk (walk s v) w := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => simp [walk,ih]

theorem valid_append (s : State) (v w : Word) :
    valid s (v++w) ↔ valid s v ∧ valid (walk s v) w := by
  induction v generalizing s with
  | nil => simp [valid,walk]
  | cons a v ih => simp [valid,walk,ih,and_assoc]

theorem zero_mem (s : State) : (0 : Digit)∈children s := by
  cases s with
  | spine => simp [children]
  | full => simp [children]
  | low n r c => cases r <;> simp [children]

theorem one_mem (s : State) : (1 : Digit)∈children s := by
  cases s with
  | spine => simp [children]
  | full => simp [children]
  | low n r c => cases r <;> simp [children]

theorem child_card (s : State) : 2≤(children s).card ∧ (children s).card≤3 := by
  cases s with
  | spine => simpa [children] using (by decide : 2≤({0,1} : Finset Digit).card ∧ ({0,1} : Finset Digit).card≤3)
  | full => decide
  | low n r c => cases r <;> simp [children] <;> decide

theorem zeros_valid (s : State) (k : ℕ) : valid s (List.replicate k 0) := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih => exact ⟨zero_mem s,ih (step s 0)⟩

def prepend (a : Digit) : Word ↪ Word := ⟨fun w => a::w,by intro x y h; exact List.cons.inj h |>.2⟩
def appendPrefix (v : Word) : Word ↪ Word := ⟨fun w => v++w,by intro x y h; simpa using h⟩

def desc : State → ℕ → Finset Word
  | _,0 => {[]}
  | s,L+1 => (children s).biUnion (fun a => (desc (step s a) L).map (prepend a))

theorem mem_desc {s : State} {L : ℕ} {w : Word} :
    w ∈ desc s L ↔ w.length=L ∧ valid s w := by
  induction L generalizing s w with
  | zero => cases w <;> simp [desc,valid]
  | succ L ih =>
    cases w with
    | nil => simp [desc,prepend]
    | cons a w =>
      simp only [desc,Finset.mem_biUnion,Finset.mem_map]
      constructor
      · rintro ⟨b,hb,v,hv,he⟩
        change b::v=a::w at he
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        obtain ⟨hlen,hvalid⟩ := ih.mp hv
        exact ⟨by simp [hlen], hb,hvalid⟩
      · rintro ⟨hlen,hvalid⟩
        exact ⟨a,hvalid.1,w,ih.mpr ⟨by simpa using hlen,hvalid.2⟩,rfl⟩

def N (s : State) (L : ℕ) : ℕ := (desc s L).card

@[simp] theorem N_zero (s : State) : N s 0=1 := by simp [N,desc]

theorem N_succ (s : State) (L : ℕ) : N s (L+1)=∑ a∈children s,N (step s a) L := by
  unfold N
  rw [desc,Finset.card_biUnion]
  · simp
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,hx⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,hy⟩ := Finset.mem_map.mp hy
    exact hab (List.cons.inj (hx.trans hy.symm)).1

theorem N_pos (s : State) (L : ℕ) : 0<N s L := by
  apply Finset.card_pos.mpr
  exact ⟨List.replicate L 0,mem_desc.mpr ⟨by simp,zeros_valid s L⟩⟩

theorem N_upper (s : State) (L : ℕ) : N s L≤3^L := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [N_succ,pow_succ,← Nat.mul_comm]
    calc
      _ ≤ ∑ _∈children s,3^L := Finset.sum_le_sum fun a _ => ih (step s a)
      _ = (children s).card*3^L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (child_card s).2

theorem N_full (L : ℕ) : N .full L=3^L := by
  induction L with
  | zero => simp
  | succ L ih => rw [N_succ]; simp [children,step,ih,pow_succ,Nat.mul_comm]

theorem N_extension {s : State} {v : Word} (hv : valid s v) (L : ℕ) :
    N (walk s v) L ≤ N s (v.length+L) := by
  unfold N
  have H : (desc (walk s v) L).map (appendPrefix v) ⊆ desc s (v.length+L) := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hlen,hvalid⟩ := mem_desc.mp hu
    change v++u ∈ desc s (v.length+L)
    exact mem_desc.mpr ⟨by simp [hlen],(valid_append s v u).mpr ⟨hv,hvalid⟩⟩
  have h := Finset.card_le_card H
  simpa using h

theorem walk_full (v : Word) : walk .full v=.full := by
  induction v with
  | nil => rfl
  | cons a v ih => simpa [walk,step] using ih

theorem walk_low_zeros (n r : ℕ) (c : Bool) :
    walk (.low n r c) (List.replicate (r+1) 0) =
      if c then .full else .low n n true := by
  induction r generalizing c with
  | zero => cases c <;> simp [walk,step,List.replicate_succ]
  | succ r ih =>
    rw [List.replicate_succ,walk]
    simpa [step] using ih c

theorem escape_exists (n r : ℕ) (c : Bool) (hr : r≤n) :
    ∃ v : Word, valid (.low n r c) v ∧ v.length≤2*(n+1) ∧ walk (.low n r c) v=.full := by
  cases c
  · refine ⟨List.replicate (r+1) 0 ++ List.replicate (n+1) 0,?_⟩
    rw [valid_append,walk_append,walk_low_zeros]
    simp only [Bool.false_eq_true,if_false]
    exact ⟨⟨zeros_valid _ _,zeros_valid _ _⟩,by simp; omega,by simp [walk_low_zeros]⟩
  · exact ⟨List.replicate (r+1) 0,zeros_valid _ _,by simp; omega,by simp [walk_low_zeros]⟩

theorem walk_spine_zeros (h k : ℕ) : walk (.spine h) (List.replicate k 0)=.spine (h+k) := by
  induction k generalizing h with
  | zero => simp [walk]
  | succ k ih =>
    rw [List.replicate_succ,walk]
    simp [step,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem enter_spine (h k : ℕ) :
    valid (.spine h) (List.replicate k 0 ++ [1]) ∧
    walk (.spine h) (List.replicate k 0 ++ [1])=.low (h+k) (h+k) true := by
  rw [valid_append,walk_append,walk_spine_zeros]
  exact ⟨⟨zeros_valid _ _,by simp [valid,children,step]⟩,by simp [walk,step]⟩

def legal : State → Prop
  | .low n r _ => r≤n
  | _ => True

theorem legal_step (s : State) (hs : legal s) (a : Digit) : legal (step s a) := by
  cases s with
  | full => trivial
  | spine h => simp [step]; split <;> simp [legal]
  | low n r c =>
    cases r with
    | zero => simp [step]; split <;> simp [legal]
    | succ r => simp [legal,step] at *; omega

theorem legal_walk (s : State) (hs : legal s) (v : Word) : legal (walk s v) := by
  induction v generalizing s with
  | nil => exact hs
  | cons a v ih => exact ih _ (legal_step s hs a)

#print axioms mem_desc
#print axioms N_extension
#print axioms escape_exists
end LowerAssouad
