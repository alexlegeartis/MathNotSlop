import Wythoff.Golden

namespace Wythoff

/- Store digits least significant first. The table is evaluated on the tail
before processing the head, hence in most-significant-first order. -/
abbrev Word := List Bool

def valid : Word → Prop
  | [] => True
  | b :: w => valid w ∧ (b = true → w.head? ≠ some true)

def weigh (u v : Nat) : Word → Nat
  | [] => 0
  | b :: w => weigh v (u+v) w + u*b.toNat

def value := weigh 1 2
def shifted := weigh 2 3

def run : Word → Nat
  | [] => 164
  | b :: w => go (run w) b.toNat

private theorem additive (w : Word) (u v a b : Nat) :
    weigh (u+a) (v+b) w = weigh u v w + weigh a b w := by
  induction w generalizing u v a b with
  | nil => rfl
  | cons d w ih =>
    simp only [weigh, show u+a+(v+b)=u+v+(a+b) by omega, ih v _ b, Nat.add_mul]
    omega

theorem read_path {w : Word} (h : valid w) :
    Path (value w) (shifted w) (run w) ∧ (w.head? = some true ↔ width (run w) = 1) := by
  induction w with
  | nil => exact ⟨.root,by decide⟩
  | cons b w ih =>
    rw [valid] at h
    obtain ⟨p,e⟩ := ih h.1
    have hw := row_ok p.bound
    have hb : b.toNat < width (run w) := by
      cases b
      · exact hw.1
      · have he : width (run w) ≠ 1 := fun hc => h.2 rfl (e.mpr hc)
        exact show 1 < width (run w) by have := hw.1; omega
    constructor
    · have had : weigh 3 5 w = shifted w + value w := additive w 2 3 1 2
      unfold value shifted
      rw [weigh, weigh, run, Nat.one_mul, show 1+2=3 by rfl, show 2+3=5 by rfl, had]
      exact p.step hb
    · have := (step_ok p.bound hb).2.2
      cases b
      · change (some false = some true ↔ width (go (run w) 0) = 1)
        change width (go (run w) 0) + 0 = 2 at this
        simp [show width (go (run w) 0) = 2 by omega]
      · change (some true = some true ↔ width (go (run w) 1) = 1)
        change width (go (run w) 1) + 1 = 2 at this
        simp [show width (go (run w) 1) = 1 by omega]

private def takeDigit (u : Nat) (z : Nat × Word) : Nat × Word :=
  if u ≤ z.1 then (z.1-u, true::z.2) else (z.1,false::z.2)

/-- Recurse up the Fibonacci weights, then subtract greedily on descent.
The first component is the remainder below u. -/
def greedy (n u v : Nat) : Nat × Word :=
  if _h : u ≤ n ∧ u < v then
    takeDigit u (greedy n v (u+v))
  else (n,[])
termination_by n+1-u
decreasing_by omega

theorem greedy_spec (n u v : Nat) (h1 : 0 < u) (h2 : u < v) (h3 : v ≤ 2*u) :
    let z := greedy n u v
    valid z.2 ∧ z.1 < u ∧ (z.2.head? = some true → z.1 < v-u) ∧ z.1 + weigh u v z.2 = n := by
  induction u,v using greedy.induct n with
  | case1 u v h ih =>
    have ht := ih (by omega) (by omega) (by omega)
    rw [greedy, dif_pos h]
    dsimp only at ht ⊢
    unfold takeDigit
    split
    · simp only [valid, List.head?_cons, weigh, Bool.toNat_true, Nat.mul_one]
      refine ⟨⟨ht.1,fun _ h => ?_⟩,by omega,fun _ => by omega,by omega⟩
      have := ht.2.2.1 h
      omega
    · simp only [valid, List.head?_cons, weigh, Bool.toNat_false, Nat.mul_zero,
        Option.some.injEq, Bool.false_eq_true]
      exact ⟨⟨ht.1,by simp⟩,by omega,by simp,by omega⟩
  | case2 u v h =>
    rw [greedy, dif_neg h]
    simp [valid, weigh]
    omega

def digits (n : Nat) := (greedy n 1 2).2

theorem digits_spec (n : Nat) : valid (digits n) ∧ value (digits n) = n := by
  obtain ⟨hv,hr,_,he⟩ := greedy_spec n 1 2 (by decide) (by decide) (by decide)
  exact ⟨hv,show weigh 1 2 (greedy n 1 2).2 = n by omega⟩

private theorem length_step {u v n : Nat} (hv : u < v)
    (h : 0 < (greedy n u v).2.length) :
    u ≤ n ∧ (greedy n u v).2.length = (greedy n v (u+v)).2.length + 1 := by
  by_cases hu : u ≤ n
  · refine ⟨hu,?_⟩
    rw [greedy, dif_pos ⟨hu,hv⟩]
    unfold takeDigit
    split <;> rfl
  · rw [greedy, dif_neg (by omega)] at h
    contradiction

private theorem exponential (k n u v : Nat) (hu : 0 < u) (hv : u < v)
    (hk : 2*k < (greedy n u v).2.length) : 2^k * u ≤ n := by
  induction k generalizing u v with
  | zero => simpa using (length_step hv (by omega : 0 < (greedy n u v).2.length)).1
  | succ k ih =>
    obtain ⟨_,e⟩ := length_step hv (by omega : 0 < (greedy n u v).2.length)
    obtain ⟨_,f⟩ := length_step (by omega : v < u+v)
      (by omega : 0 < (greedy n v (u+v)).2.length)
    have hl := ih (u+v) (v+(u+v)) (by omega) (by omega) (by omega)
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 2*u ≤ u+v)) hl

/-- Inputs below 2^k use at most 2k Fibonacci digits. -/
theorem digit_bound {n k : Nat} (h : n < 2^k) : (digits n).length ≤ 2*k := by
  by_cases he : 2*k < (digits n).length
  · have := exponential k n 1 2 (by decide) (by decide) he
    omega
  · omega

/-- Output on a valid word, including the empty word for index zero. -/
def output (w : Word) : Nat × Nat :=
  let q := run w
  let x := shifted w + oa true q - 2
  (x, x + (value w + od true q - 4))

def pairAt (n : Nat) := output (digits n)

theorem read_correct {w : Word} (h : valid w) :
    shifted w = S (value w) ∧ run w = Q (value w) :=
  (read_path h).1.unique (path _)

theorem output_eq {w : Word} (h : valid w) :
    output w = (a true (value w), b true (value w)) := by
  obtain ⟨hs,hq⟩ := read_correct h
  unfold output
  rw [hs,hq]
  rfl

theorem pairAt_eq (n : Nat) : pairAt n = (a true n, b true n) := by
  rw [pairAt, output_eq (digits_spec n).1, (digits_spec n).2]

/-- Direct membership check. No calls to the game recurrence. -/
def test (x y : Nat) : Bool :=
  let base := max x y - min x y - 2
  (List.range 7).any fun k =>
    let p := pairAt (base + k)
    (x,y) == p || (y,x) == p

end Wythoff
