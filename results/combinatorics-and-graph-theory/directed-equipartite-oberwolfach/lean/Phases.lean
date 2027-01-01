import Core
namespace Oberwolfach

def run {L I:Type*} (p:ℕ→I→L→L) (i:I) (x:L) : ℕ→L
  | 0 => x
  | n+1 => p n i (run p i x n)

structure Phases (L I:Type*) (b:ℕ) (E:L→L→Prop) (S:I→L→Prop) where
  p : ℕ→I→L→L
  q : I→L→L -- inverse of phase zero on each support
  closed : ∀ j<b, ∀ i x, S i x → S i (p j i x)
  inj : ∀ j<b, ∀ i x y, S i x → S i y → p j i x=p j i y → x=y
  valid : ∀ j<b, ∀ i x, S i x → E x (p j i x)
  cover : ∀ j<b, ∀ x y, E x y → ∃! i, S i x ∧ p j i x=y
  ret : ∀ i x, S i x → run p i x b=x
  qclosed : ∀ i x, S i x → S i (q i x)
  qleft : ∀ i x, S i x → q i (p 0 i x)=x
  qright : ∀ i x, S i x → p 0 i (q i x)=x

def extendP {L I:Type*} {b:ℕ} {E S} (D:Phases L I b E S) (j:ℕ) : I→L→L :=
  if j<b then D.p j else if (j-b)%2=0 then D.p 0 else D.q

theorem extend_run_prefix {L I b E S} (D:Phases L I b E S) (i:I) (x:L) (n:ℕ) (hn:n≤b) :
    run (extendP D) i x n=run D.p i x n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [run,run,ih (by omega),extendP,if_pos (by omega)]

theorem extend_run_pair {L I b E S} (D:Phases L I b E S) (i:I) (x:L) (hx:S i x) (k:ℕ) :
    run (extendP D) i x (b+2*k)=x := by
  induction k with
  | zero=>simpa using (extend_run_prefix D i x b le_rfl).trans (D.ret i x hx)
  | succ k ih=>
    have H1 : extendP D (b+2*k)=D.p 0 := by unfold extendP; rw [if_neg (by omega),if_pos (by omega)]
    have H2 : extendP D (b+2*k+1)=D.q := by unfold extendP; rw [if_neg (by omega),if_neg (by omega)]
    rw [show b+2*(k+1)=b+2*k+1+1 by omega,run,run,ih,H1,H2]
    exact D.qleft i x hx

def extendWord {L I b E S} (D:Phases L I b E S) (hb:0<b) (symm:∀ x y,E x y→E y x) (k:ℕ) :
    Phases L I (b+2*k) E S where
  p := extendP D
  q := D.q
  closed := by
    intro j hj i x hx; unfold extendP; split
    · exact D.closed j ‹_› i x hx
    · split
      · exact D.closed 0 hb i x hx
      · exact D.qclosed i x hx
  inj := by
    intro j hj i x y hx hy he
    unfold extendP at he
    split at he
    · exact D.inj j ‹_› i x y hx hy he
    · split at he
      · exact D.inj 0 hb i x y hx hy he
      · have H := congrArg (D.p 0 i) he
        rw [D.qright i x hx,D.qright i y hy] at H
        exact H
  valid := by
    intro j hj i x hx; unfold extendP; split
    · exact D.valid j ‹_› i x hx
    · split
      · exact D.valid 0 hb i x hx
      · apply symm
        have H := D.valid 0 hb i (D.q i x) (D.qclosed i x hx); rw [D.qright i x hx] at H; exact H
  cover := by
    intro j hj x y he; unfold extendP; split
    · exact D.cover j ‹_› x y he
    · split
      · exact D.cover 0 hb x y he
      · obtain ⟨i,hi,hu⟩:=D.cover 0 hb y x (symm _ _ he)
        have hix : S i x := hi.2 ▸ D.closed 0 hb i y hi.1
        refine ⟨i,⟨hix,?_⟩,?_⟩
        · rw [←hi.2,D.qleft i y hi.1]
        · intro l hl
          apply hu l
          refine ⟨hl.2 ▸ D.qclosed l x hl.1,?_⟩
          rw [←hl.2,D.qright l x hl.1]
  ret := fun i x hx=>extend_run_pair D i x hx k
  qclosed := D.qclosed
  qleft := by intro i x hx; simp only [extendP,if_pos hb]; exact D.qleft i x hx
  qright := by intro i x hx; simp only [extendP,if_pos hb]; exact D.qright i x hx

-- A triangular design gives a three-phase identity-return word by using
-- the same orientation three times; the inverse is its second iterate.
def triangleWord {L I E S} (D:Design L I 3 E S) : Phases L I 3 E S where
  p := fun _=>D.next
  q := fun i=> (D.next i)^[2]
  closed := fun _ _=>D.closed
  inj := by
    intro j hj i x y hx hy h
    have H := congrArg ((D.next i)^[2]) h
    rw [←Function.iterate_succ_apply,←Function.iterate_succ_apply,D.period _ _ hx,D.period _ _ hy] at H
    exact H
  valid := fun _ _=>D.valid
  cover := fun _ _=>D.cover
  ret := by intro i x hx; simpa [run,Function.iterate_succ_apply'] using D.period i x hx
  qclosed := fun i x hx=>iterate_mem D i hx 2
  qleft := by intro i x hx; simpa [Function.iterate_succ_apply] using D.period i x hx
  qright := by intro i x hx; simpa [Function.iterate_succ_apply'] using D.period i x hx

end Oberwolfach
