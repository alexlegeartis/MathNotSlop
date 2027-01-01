import Base
import Mathlib.Data.List.Induction
namespace EPPF

def coeff (q : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,n,k => q n k
  | m+1,n,k =>
    (1-q (n+(m+1)) (k+1))*coeff q m n k -
    (1-q n k)*coeff q m (n+1) k

theorem append_all (P : Law) (q : ℕ → ℕ → ℝ)
    (hq : ∀ l, P.p (l++[0]) = q (total l) l.length * P.p l) :
    ∀ a l, P.p (l++[a]) = coeff q a (total l) l.length * P.p l := by
  intro a
  induction a with
  | zero => intro l; exact hq l
  | succ a ih =>
    intro l
    have H := P.cons (l++[a])
    rw [joins_append, hq (l++[a]), ih l, total_append, total_single,
      List.length_append, List.length_singleton] at H
    have Hjoin := joins_scale P.p (fun m => P.p (m++[a])) l
      (coeff q a (total l+1) l.length) (fun m hm => by
        obtain ⟨h₁,h₂⟩ := ext_spec hm
        rw [ih m,h₁,h₂])
    rw [Hjoin] at H
    have J := P.cons l
    rw [hq l] at J
    have K : joins P.p l = (1-q (total l) l.length)*P.p l := by linarith
    rw [K] at H
    simp only [coeff]
    linarith

theorem app_cross (P : Law) (hs : Single P) {l m : List ℕ}
    (ht : total l = total m) (hk : l.length = m.length) (a : ℕ) :
    P.p (l++[a])*P.p m = P.p (m++[a])*P.p l := by
  obtain ⟨q,hq⟩ := hs
  rw [append_all P q hq a l, append_all P q hq a m, ht,hk]
  ring

theorem append_ratio (P : Law) (hs : Single P) {l m : List ℕ}
    (ht : total l = total m) (hk : l.length = m.length) (r : ℝ)
    (hr : P.p l = r*P.p m) (xs : List ℕ) :
    P.p (l++xs) = r*P.p (m++xs) := by
  obtain ⟨q,hq⟩ := hs
  induction xs using List.reverseRecOn with
  | nil => simpa
  | append_singleton ys a ih =>
    rw [← List.append_assoc, ← List.append_assoc, append_all P q hq a (l++ys),
      append_all P q hq a (m++ys), total_append,total_append,ht,
      List.length_append,List.length_append,hk,ih]
    ring

end EPPF
