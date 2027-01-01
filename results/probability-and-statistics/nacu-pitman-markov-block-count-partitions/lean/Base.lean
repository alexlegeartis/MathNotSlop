import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace EPPF

def total (l : List ℕ) : ℕ := l.sum + l.length

def ext : List ℕ → List (List ℕ)
  | [] => []
  | a :: l => ((a+1) :: l) :: (ext l).map (a :: ·)

def joins (p : List ℕ → ℝ) (l : List ℕ) : ℝ := ((ext l).map p).sum

structure Law where
  p : List ℕ → ℝ
  nonneg : ∀ l, 0 ≤ p l
  init : p [] = 1
  symm : ∀ {l m}, l.Perm m → p l = p m
  cons : ∀ l, p l = joins p l + p (l ++ [0])

def Single (P : Law) : Prop :=
  ∃ q : ℕ → ℕ → ℝ, ∀ l, P.p (l ++ [0]) = q (total l) l.length * P.p l

def Gibbs (P : Law) : Prop :=
  ∃ W : ℕ → ℝ, ∃ V : ℕ → ℕ → ℝ, W 0 = 1 ∧ (∀ a, 0 < W a) ∧
    (∀ n k, 0 ≤ V n k) ∧ ∀ l, P.p l = V (total l) l.length * (l.map W).prod

theorem total_append (l m : List ℕ) : total (l++m) = total l + total m := by
  simp [total, List.sum_append]; omega

@[simp] theorem total_single (a : ℕ) : total [a] = a+1 := by simp [total]

theorem ext_spec {l m : List ℕ} (hm : m ∈ ext l) :
    total m = total l + 1 ∧ m.length = l.length := by
  induction l generalizing m with
  | nil => simp [ext] at hm
  | cons a l ih =>
    simp only [ext, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨m, hm, rfl⟩
    · simp [total]; omega
    · obtain ⟨h₁,h₂⟩ := ih hm
      simp only [total,List.sum_cons,List.length_cons] at *
      omega

theorem ext_append (l : List ℕ) (a : ℕ) :
    ext (l++[a]) = (ext l).map (· ++ [a]) ++ [l++[a+1]] := by
  induction l with
  | nil => simp [ext]
  | cons b l ih =>
    simp [ext, ih, List.map_append, List.map_map, Function.comp_def]

theorem joins_append (p : List ℕ → ℝ) (l : List ℕ) (a : ℕ) :
    joins p (l++[a]) = joins (fun m => p (m++[a])) l + p (l++[a+1]) := by
  simp [joins, ext_append, List.map_append, List.map_map, Function.comp_def, List.sum_append]

theorem joins_scale (p r : List ℕ → ℝ) (l : List ℕ) (c : ℝ)
    (h : ∀ m ∈ ext l, r m = c * p m) :
    joins r l = c * joins p l := by
  unfold joins
  generalize ext l = s at *
  induction s with
  | nil => simp
  | cons m s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h m (by simp), ih (fun x hx=>h x (by simp [hx]))]
    ring

theorem single_gibbs {P : Law} (h : Gibbs P) : Single P := by
  obtain ⟨W,V,hw,hpos,hn,hp⟩ := h
  refine ⟨fun n k => if V n k = 0 then 0 else V (n+1) (k+1)/V n k, ?_⟩
  intro l
  have H := P.cons l
  have hjoin : 0 ≤ joins P.p l := by
    unfold joins
    exact List.sum_nonneg (fun a ha => by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact P.nonneg b)
  rw [hp l, hp (l++[0]),total_append,total_single,List.length_append,
    List.map_append,List.prod_append] at *
  simp only [List.length_singleton,List.map_singleton,List.prod_singleton,hw,
    mul_one] at *
  have hprod : 0 < (l.map W).prod := List.prod_pos (fun x hx => by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact hpos b)
  split_ifs with hv
  · rw [hv, zero_mul] at H ⊢
    have := hn (total l+1) (l.length+1)
    nlinarith
  · field_simp
