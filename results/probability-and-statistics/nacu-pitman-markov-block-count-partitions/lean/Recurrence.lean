import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Affine
open Finset
namespace EPPF

def prodWeight (W : ℕ→ℝ) (l : List ℕ) := (l.map W).prod

theorem prodWeight_pos {W : ℕ→ℝ} (hW : ∀ a, 0<W a) (l : List ℕ) :
    0<prodWeight W l := by
  induction l with
  | nil => simp [prodWeight]
  | cons a xs ih => exact mul_pos (hW a) ih

theorem weighted_joins (W r : ℕ→ℝ) (hr : ∀ a, W (a+1)=r a*W a) (l : List ℕ) :
    joins (prodWeight W) l = (l.map r).sum * prodWeight W l := by
  induction l with
  | nil => simp [joins,ext,prodWeight]
  | cons a xs ih =>
    unfold joins at ih ⊢
    simp only [ext,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,prodWeight,List.prod_cons]
    have H (s : List (List ℕ)) :
        (s.map (fun x => W a * (List.map W x).prod)).sum =
         W a*(s.map (fun x=>(List.map W x).prod)).sum := by
      induction s with
      | nil => simp
      | cons x s ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        ring
    rw [H]
    unfold prodWeight at ih
    rw [ih,hr]
    ring

theorem general_recurrence (P : Law) (W r : ℕ→ℝ) (V : ℕ→ℕ→ℝ)
    (hW : ∀ a, 0<W a) (hw : W 0=1) (hr : ∀ a, W (a+1)=r a*W a)
    (hp : ∀ l, P.p l=V (total l) l.length*prodWeight W l) (l : List ℕ) :
    V (total l) l.length = V (total l+1) l.length*(l.map r).sum +
      V (total l+1) (l.length+1) := by
  have H := P.cons l
  have J := joins_scale (prodWeight W) P.p l (V (total l+1) l.length)
      (fun m hm=>by
        obtain ⟨h₁,h₂⟩:=ext_spec hm
        rw [hp m,h₁,h₂])
  rw [hp l,J,weighted_joins W r hr l,hp (l++[0]),total_append,total_single,List.length_append,
    List.length_singleton] at H
  have E : prodWeight W (l++[0]) = prodWeight W l := by simp [prodWeight,hw,List.prod_append]
  rw [E] at H
  apply mul_right_cancel₀ (prodWeight_pos hW l).ne'
  linear_combination H

theorem normalized_shape_total {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    total ((n-k)::List.replicate (k-1) 0)=n ∧
    ((n-k)::List.replicate (k-1) 0).length=k := by
  simp [total,List.sum_replicate]
  omega

theorem rising_succ (α : ℝ) (a : ℕ) :
    rising α (a+1) = (1-α+(a:ℝ))*rising α a := by
  unfold rising
  rw [prod_range_succ,mul_comm]

theorem geom_sum (α : ℝ) (l : List ℕ) :
    (l.map (fun a : ℕ => 1-α+(a:ℝ))).sum = (total l:ℝ)-α*l.length := by
  induction l with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,total,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem rising_recurrence (P : Law) (α : ℝ) (hα : α<1) (V : ℕ→ℕ→ℝ)
    (hp : ∀ l, P.p l=V (total l) l.length*prodWeight (rising α) l)
    (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    V n k = ((n:ℝ)-α*k)*V (n+1) k + V (n+1) (k+1) := by
  let l := (n-k)::List.replicate (k-1) 0
  obtain ⟨h₁,h₂⟩ := normalized_shape_total hk hkn
  have pos (a : ℕ) : 0<rising α a := by
    unfold rising
    apply Finset.prod_pos
    intro i hi
    have H : 0≤(i:ℝ):=by positivity
    linarith
  have H := general_recurrence P (rising α) (fun a=>1-α+(a:ℝ)) V pos
    (by simp [rising]) (rising_succ α) hp l
  rw [geom_sum,show total l=n from h₁,show l.length=k from h₂] at H
  simpa [mul_comm] using H

theorem flat_recurrence (P : Law) (V : ℕ→ℕ→ℝ)
    (hp : ∀ l, P.p l=V (total l) l.length)
    (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    V n k = (k:ℝ)*V (n+1) k + V (n+1) (k+1) := by
  let l := (n-k)::List.replicate (k-1) 0
  obtain ⟨h₁,h₂⟩ := normalized_shape_total hk hkn
  have H := general_recurrence P (fun _=>1) (fun _=>1) V (fun _=>zero_lt_one)
    rfl (fun _=>by norm_num) (fun m=>by rw [hp m]; simp [prodWeight]) l
  have E (m : List ℕ) : (m.map (fun _ : ℕ=> (1:ℝ))).sum = (m.length:ℝ) := by
    induction m with
    | nil => simp
    | cons a xs ih => simp [ih,add_comm]
  rw [E l,show total l=n from h₁,show l.length=k from h₂] at H
  simpa [mul_comm] using H
end EPPF
