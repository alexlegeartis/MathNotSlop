import Mathlib.Data.Nat.Prime.Factorial

/-! Integer certificate. The closed equalities at the end use kernel reduction.
The reason these computations imply the required inequalities is in Bounds. -/
namespace Jordan

def wheel : ℕ :=
  3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97*
  101*103*107*109*113*127*131*137*139*149*151*157*163*167*173*179*181*191*193*197*199

def trial (p : ℕ) := Nat.gcd p (Nat.factorial (p-1)) == 1

/-- Capacity at norm 4n+1. A composite with no small prime divisor may be
overcounted. Below 36961 the sieve actually suffices for exact classification. -/
def slots (n : ℕ) : ℕ :=
  let q := 4*n+1
  let g := Nat.gcd q wheel
  if g == 1 || (q ≤ 200 && trial q) then 2
  else if g*g == q && g%4 == 3 && trial g then 1 else 0

def rough (n : ℕ) : ℕ := if Nat.gcd (4*n+1) 1155 == 1 then 2 else 0

def C : ℕ := 100000000000
def up (a b : ℕ) := (a+b-1)/b

/-- Sum over positive indices through m. -/
def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => sm f m + f (m+1)

def trans (n : ℕ) (d : ℕ → ℕ) (w : ℕ) : ℕ :=
  let q := 4*n+1
  up (d w*(3*q-4)) (3*q) +
    sm (fun a => if w % (a+1) == 0 then up (16*n*d (w/(a+1))) (3*q^(a+1))
      else 0) (w-1)

structure State where
  m : ℕ
  p : ℕ
  s : ℕ
  d : ℕ → ℕ

def early (n : ℕ) (x : State) : State :=
  ⟨x.m + up x.m (3*n), x.p + up (x.p*(6*n+1)) (6*n*n),
    x.s + up (x.m + sm (fun w => (n-w)*x.d w) (n-1) - n*C) (3*n), trans n x.d⟩

def rounds {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k+1, x => f (rounds f k x)

def start : ℕ → State
  | 0 => ⟨C,C,0,fun w => if w == 1 then C else 0⟩
  | n+1 => rounds (early (n+1)) (slots (n+1)) (start n)

def late (n : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 + up (x.1*(6*n+1)) (6*n*n), x.2 + up x.1 (12*n*n))

def stage : ℕ → ℕ × ℕ
  | 0 => (13127481578617,55807713556)
  | k+1 => rounds (late (k+46)) (slots (k+46)) (stage k)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem first_certificate : ((start 45).p,(start 45).s) = stage 0 := by decide +kernel

theorem second_certificate : stage 9195 = (203195951958855,85774731114) := by decide +kernel

theorem period_certificate : sm rough 1155 = 960 := by decide +kernel

theorem wheel_dvd : wheel ∣ Nat.factorial 200 := by decide +kernel

theorem wheel_sq (p : ℕ) (hp : 2 ≤ p) (hu : p ≤ 200) : ¬ p^2 ∣ wheel := by
  have h : ∀ a : Fin 201, 2 ≤ a.val → ¬ a.val^2 ∣ wheel := by decide +kernel
  exact h ⟨p, Nat.lt_succ_of_le hu⟩ hp
end

end Jordan
