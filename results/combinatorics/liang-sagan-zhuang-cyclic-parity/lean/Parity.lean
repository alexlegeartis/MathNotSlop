import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace CyclicParity

def below (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => (if b < a then 1 else 0) + below a l

def above (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => (if a < b then 1 else 0) + above a l

def inv : List ℕ → ℕ
  | [] => 0
  | a :: l => below a l + inv l

def cycSign (l : List ℕ) : ℤ :=
  if l.length % 2 = 0 then 0 else if inv l % 2 = 0 then 1 else -1

@[simp] theorem below_nil (a : ℕ) : below a [] = 0 := rfl
@[simp] theorem below_cons (a b : ℕ) (l : List ℕ) :
    below a (b::l) = (if b < a then 1 else 0) + below a l := rfl
@[simp] theorem above_nil (a : ℕ) : above a [] = 0 := rfl
@[simp] theorem above_cons (a b : ℕ) (l : List ℕ) :
    above a (b::l) = (if a < b then 1 else 0) + above a l := rfl
@[simp] theorem inv_nil : inv [] = 0 := rfl
@[simp] theorem inv_cons (a : ℕ) (l : List ℕ) : inv (a::l) = below a l + inv l := rfl

theorem below_append (a : ℕ) (u v : List ℕ) :
    below a (u ++ v) = below a u + below a v := by
  induction u with
  | nil => simp
  | cons b u ih => simp [ih, Nat.add_assoc]

theorem inv_snoc (l : List ℕ) (a : ℕ) :
    inv (l ++ [a]) = inv l + above a l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp [below_append, ih]
    omega

theorem complementary_counts {a : ℕ} {l : List ℕ} (h : a ∉ l) :
    below a l + above a l = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at h
    have H := ih h.2
    rcases lt_or_gt_of_ne h.1 with h₁ | h₁
    · simp [h₁, Nat.not_lt_of_ge (Nat.le_of_lt h₁)]
      omega
    · simp [h₁, Nat.not_lt_of_ge (Nat.le_of_lt h₁)]
      omega

theorem inv_rotate_mod {a : ℕ} {l : List ℕ} (h : a ∉ l)
    (hlen : l.length % 2 = 0) :
    inv (a::l) % 2 = inv (l++[a]) % 2 := by
  rw [inv_cons, inv_snoc]
  have H := complementary_counts h
  omega

theorem cycSign_rotate {a : ℕ} {l : List ℕ} (h : a ∉ l) :
    cycSign (a::l) = cycSign (l++[a]) := by
  unfold cycSign
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
  split
  · rfl
  · have hlen : l.length % 2 = 0 := by omega
    rw [inv_rotate_mod h hlen]

def IsRotation (u v : List ℕ) : Prop :=
  ∃ a b : List ℕ, u = a ++ b ∧ v = b ++ a

theorem cycSign_split_rotation (a b : List ℕ) (h : (a++b).Nodup) :
    cycSign (a++b) = cycSign (b++a) := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    have h1 : x ∉ a++b := (List.nodup_cons.mp h).1
    have hp : ((a++b)++[x]).Perm (x::(a++b)) := by
      simpa using (List.perm_append_comm : ((a++b)++[x]).Perm ([x]++(a++b)))
    have hn : (a++(b++[x])).Nodup := by
      rw [← List.append_assoc]
      exact hp.nodup_iff.mpr h
    calc
      cycSign ((x::a)++b) = cycSign ((a++b)++[x]) := cycSign_rotate h1
      _ = cycSign (a++(b++[x])) := by rw [List.append_assoc]
      _ = cycSign ((b++[x])++a) := ih _ hn
      _ = cycSign (b++(x::a)) := by simp [List.append_assoc]

theorem cycSign_rotation {u v : List ℕ} (h : u.Nodup) (r : IsRotation u v) :
    cycSign u = cycSign v := by
  rcases r with ⟨a,b,rfl,rfl⟩
  exact cycSign_split_rotation a b h

theorem below_map_local (f : ℕ → ℕ) (a : ℕ) (l : List ℕ)
    (h : ∀ b ∈ l, f b < f a ↔ b < a) :
    below (f a) (l.map f) = below a l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, below_cons]
    rw [ih (fun c hc => h c (by simp [hc]))]
    have H := h b (by simp)
    by_cases hb : b < a
    · simp [hb, H.mpr hb]
    · have hb' : ¬ f b < f a := fun hh => hb (H.mp hh)
      simp [hb, hb']

theorem inv_map_local (f : ℕ → ℕ) (l : List ℕ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a < f b ↔ a < b) :
    inv (l.map f) = inv l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, inv_cons]
    rw [below_map_local f a l (fun b hb => h b (by simp [hb]) a (by simp))]
    rw [ih (fun b hb c hc => h b (by simp [hb]) c (by simp [hc]))]

theorem cycSign_order_invariant (f : ℕ → ℕ) (l : List ℕ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a < f b ↔ a < b) :
    cycSign (l.map f) = cycSign l := by
  simp [cycSign, inv_map_local f l h]

theorem below_perm {l r : List ℕ} (a : ℕ) (p : l.Perm r) :
    below a l = below a r := by
  induction p with
  | nil => rfl
  | cons b _ ih => simp [ih]
  | swap b c l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem inv_swap_head {x y : ℕ} {l : List ℕ} (hne : x ≠ y) :
    inv (x::y::l) % 2 ≠ inv (y::x::l) % 2 := by
  simp only [inv_cons, below_cons]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h)]; omega
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h)]; omega

theorem parity_prefix {u l r : List ℕ} (p : l.Perm r)
    (h : inv l % 2 ≠ inv r % 2) :
    inv (u++l) % 2 ≠ inv (u++r) % 2 := by
  induction u with
  | nil => simpa
  | cons a u ih =>
    simp only [List.cons_append, inv_cons]
    rw [below_perm a (p.append_left u)]
    omega

theorem inv_swap_adjacent (u l : List ℕ) {x y : ℕ} (h : x ≠ y) :
    inv (u++(x::y::l)) % 2 ≠ inv (u++(y::x::l)) % 2 :=
  parity_prefix (List.Perm.swap _ _ _) (inv_swap_head h)

end CyclicParity
