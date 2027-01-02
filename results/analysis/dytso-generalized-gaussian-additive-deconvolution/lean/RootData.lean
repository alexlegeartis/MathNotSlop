import Finish
import Mathlib.Analysis.Complex.Basic
open Filter Topology Spacing
namespace DG
structure RootData (f : ℂ → ℂ) (r : ℝ) where
  t : ℕ → ℝ
  mono : StrictMono t
  root : ∀ n, 0<t n ∧ f (t n) = 0
  growT : Tendsto t atTop atTop
  all : ∀ x : ℝ, 0<x → f x=0 → ∃ n, t n=x
  L : ℝ
  c : ℝ
  D : ℝ
  hL : 0<L
  hD : 0<D
  phase : Phase (fun n => (t n)^r) id L c D
variable {f g : ℂ → ℂ} {r s β : ℝ}
lemma reindex_roots (P : RootData f r) (Q : RootData g s) (hβ : 0<β)
    (inc : ∀ z, f z=0 → g ((β:ℂ)*z)=0) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Phase (fun n => (β*P.t n)^s) m Q.L Q.c Q.D := by
  choose m he using fun n => Q.all (β*P.t n) (mul_pos hβ (P.root n).1)
    (by rw [Complex.ofReal_mul]; exact inc _ (P.root n).2)
  have hm : StrictMono m := by
    intro i j hij
    apply Q.mono.lt_iff_lt.mp
    rw [he,he]
    exact mul_lt_mul_of_pos_left (P.mono hij) hβ
  refine ⟨m,hm.tendsto_atTop,?_⟩
  have h := Q.phase
  unfold Phase at h ⊢
  refine (h.comp hm.tendsto_atTop).congr' (Eventually.of_forall ?_)
  intro n
  change ((Q.t (m n))^s-Q.L*((m n:ℝ)+Q.c))*((m n:ℝ)+Q.c) =
    ((β*P.t n)^s-Q.L*((m n:ℝ)+Q.c))*((m n:ℝ)+Q.c)
  rw [he n]
theorem exclude_unequal (P : RootData f r) (Q : RootData g s)
    (hr : 0<r) (hβ : 0<β) (hb : 1<s/r) (hb' : s/r<2)
    (inc : ∀ z, f z=0 → g ((β:ℂ)*z)=0) : False := by
  obtain ⟨m,hm,h⟩ := reindex_roots P Q hβ inc
  have e : (fun n => (β*P.t n)^s) =
      (fun n => β^s*((P.t n)^r)^(s/r)) := by
    funext n
    rw [Real.mul_rpow hβ.le (P.root n).1.le,← Real.rpow_mul (P.root n).1.le,
        mul_div_cancel₀ _ hr.ne']
  rw [e] at h
  exact Spacing.unequal P.hL (Real.rpow_pos_of_pos hβ s) Q.hL hb hb' hm P.phase h
theorem exclude_equal (P : RootData f r) (hr : 0<r) (hβ : 1<β)
    (inc : ∀ z, f z=0 → f ((β:ℂ)*z)=0) : False := by
  have hp := lt_trans zero_lt_one hβ
  obtain ⟨m,hm,h⟩ := reindex_roots P P hp inc
  have e : (fun n => (β*P.t n)^r) = (fun n => β^r*(P.t n)^r) :=
    funext fun n => Real.mul_rpow hp.le (P.root n).1.le
  rw [e] at h
  exact Spacing.equal P.hL P.hD (Real.one_lt_rpow hβ hr) hm P.phase h
end DG
