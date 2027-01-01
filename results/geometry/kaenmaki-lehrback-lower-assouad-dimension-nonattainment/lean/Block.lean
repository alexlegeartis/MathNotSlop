import Tree
namespace LowerAssouad
open scoped BigOperators

def blockCount (n : ℕ) : ℕ := 2*3^n
def blockStart (n : ℕ) := State.low n n true
def escapeWord (n : ℕ) : Word := List.replicate (n+1) 0
def blockWords (n : ℕ) : Finset Word := desc (blockStart n) (n+1)
def survivors (n : ℕ) : Finset Word := (blockWords n).erase (escapeWord n)

theorem N_low_block (n r : ℕ) (c : Bool) :
    N (.low n r c) (r+1)=2*3^r := by
  induction r generalizing c with
  | zero => rw [N_succ]; simp [children]
  | succ r ih =>
    rw [N_succ]
    simp [children,step,ih,pow_succ]
    ring

theorem blockWords_card (n : ℕ) : (blockWords n).card=blockCount n :=
  N_low_block n n true

theorem escape_mem (n : ℕ) : escapeWord n ∈ blockWords n :=
  mem_desc.mpr ⟨by simp [escapeWord],zeros_valid _ _⟩

theorem escape_walk (n : ℕ) : walk (blockStart n) (escapeWord n)=.full := by
  simp [blockStart,escapeWord,walk_low_zeros]

theorem low_walk_block (n r : ℕ) (c : Bool) (w : Word)
    (hw : w.length=r+1) :
    walk (.low n r c) w =
      if c=true ∧ w=List.replicate (r+1) 0 then .full else .low n n true := by
  induction r generalizing c w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons a w =>
      have hnil : w=[] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst w
      simp [walk,step,List.replicate_succ]
  | succ r ih =>
    cases w with
    | nil => simp at hw
    | cons a w =>
      have hw' : w.length=r+1 := by simpa using hw
      rw [walk,step,ih _ w hw']
      simp [List.replicate_succ,and_assoc,and_left_comm,and_comm]

theorem survivor_walk {n : ℕ} {w : Word} (hw : w∈survivors n) :
    walk (blockStart n) w=blockStart n := by
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hw
  have hlen := (mem_desc.mp hm).1
  unfold blockStart
  rw [low_walk_block n n true w hlen,if_neg]
  simpa [escapeWord] using hne

theorem survivor_card (n : ℕ) : (survivors n).card=blockCount n-1 := by
  unfold survivors
  rw [Finset.card_erase_of_mem (escape_mem n),blockWords_card]

theorem blockCount_ge (n : ℕ) : 2≤blockCount n := by
  unfold blockCount
  have h : 0<3^n := by positivity
  omega

theorem survivors_nonempty (n : ℕ) : (survivors n).Nonempty := by
  apply Finset.card_pos.mp
  rw [survivor_card]
  have := blockCount_ge n
  omega

def rootWord (n : ℕ) : Word := List.replicate n 0 ++ [1]

theorem rootWord_valid (n : ℕ) : valid root (rootWord n) := (enter_spine 0 n).1
theorem rootWord_walk (n : ℕ) : walk root (rootWord n)=blockStart n := by
  simpa [root,rootWord,blockStart] using (enter_spine 0 n).2
theorem rootWord_length (n : ℕ) : (rootWord n).length=n+1 := by simp [rootWord]

#print axioms survivor_walk
#print axioms survivor_card
end LowerAssouad
