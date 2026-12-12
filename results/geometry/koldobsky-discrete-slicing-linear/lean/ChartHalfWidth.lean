import PublishedSplice
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.Order.Round

open Set
open scoped Pointwise
namespace KoldobskySplit

theorem section_extension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (ℝ × V)) (hc : Convex ℝ S) (ha : Absorbent ℝ S)
    (f : V →ₗ[ℝ] ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ y, (0,y) ∈ S → f y ≤ b) :
    ∃ t : ℝ, ∀ x ∈ S, t*x.1 + f x.2 ≤ b := by
  let L : Submodule ℝ (ℝ × V) := LinearMap.ker (LinearMap.fst ℝ ℝ V)
  let F : (ℝ × V) →ₗ.[ℝ] ℝ :=
    ⟨L, (f.comp (LinearMap.snd ℝ ℝ V)).comp L.subtype⟩
  let N (x : ℝ × V) : ℝ := b*gauge S x
  have hscale (x : L) (r : ℝ) (hr : 0 < r) (hx : (x.val : ℝ × V) ∈ r • S) :
      F x ≤ b*r := by
    obtain ⟨y,hy,hxy⟩ := hx
    have hxzero : x.val.1 = 0 := x.property
    have hfy := congrArg Prod.fst hxy
    change r*y.1 = x.val.1 at hfy
    rw [hxzero] at hfy
    have hyzero : y.1 = 0 := (mul_eq_zero.mp hfy).resolve_left hr.ne'
    have hym : (0,y.2) ∈ S := by simpa [← hyzero] using hy
    change f x.val.2 ≤ b*r
    have hsy := congrArg Prod.snd hxy
    change r • y.2 = x.val.2 at hsy
    rw [← hsy, map_smul]
    exact (mul_le_mul_of_nonneg_left (hf y.2 hym) hr.le).trans_eq (mul_comm _ _)
  have hdom (x : F.domain) : F x ≤ N x := by
    change F x ≤ b*gauge S x.val
    rcases hb.eq_or_lt with he|hpos
    · obtain ⟨r, hr, hR⟩ := ha.gauge_set_nonempty (x := x.val)
      simpa [← he] using hscale x r hr hR
    · by_contra! h
      have hh : gauge S x.val < F x / b := (lt_div_iff₀ hpos).mpr (by linarith)
      obtain ⟨r,hr,hlt,hm⟩ := exists_lt_of_gauge_lt ha hh
      have hab := hscale x r hr hm
      have hbad := (lt_div_iff₀ hpos).mp hlt
      linarith [mul_comm b r]
  obtain ⟨g,hg,hN⟩ := exists_extension_of_le_sublinear F N
    (fun c hc x => by simp [N,gauge_smul_of_nonneg hc.le]; ring)
    (fun x y => by
      change b*gauge S (x+y) ≤ _
      dsimp [N]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (gauge_add_le hc ha _ _) hb)
    hdom
  refine ⟨g (1,0), ?_⟩
  rintro ⟨s,y⟩ hy
  have hL : (0,y) ∈ L := rfl
  have hin : g (0,y) = f y := hg ⟨(0,y),hL⟩
  have hsplit : (s,y) = s • ((1,0) : ℝ × V) + (0,y) := by simp
  have h := (hN (s,y)).trans
    (show N (s,y) ≤ b from by
      change b*gauge S (s,y) ≤ _
      exact (mul_le_mul_of_nonneg_left (gauge_le_one_of_mem hy) hb).trans_eq (mul_one _))
  calc
    g (1,0)*s + f y = g (s,y) := by
      conv_rhs => rw [hsplit, map_add, map_smul, hin]
      simp [mul_comm]
    _ ≤ b := h

theorem half_width_product {n : ℕ} (S : Set (ℝ × (Fin n → ℝ)))
    (hc : Convex ℝ S) (ha : Absorbent ℝ S) (a : Fin n → ℤ) (s b : ℝ)
    (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hf : ∀ y, (0,y) ∈ S → dotLin (liftZ a) y ≤ b)
    (hslab : ∀ x ∈ S, |x.1| ≤ s)
    (hshortest : ∀ k : ℤ, ∀ c : ℝ,
      (∀ x ∈ S, (k : ℝ)*x.1 + dotLin (liftZ a) x.2 ≤ c) → s ≤ c) :
    s/2 ≤ b := by
  obtain ⟨t,ht⟩ := section_extension S hc ha (dotLin (liftZ a)) b hb hf
  let k := round t
  have hround : |(k : ℝ)-t| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round t
  have H := hshortest k (b+s/2) (fun x hx => by
    have hProd : ((k : ℝ) - t) * x.1 ≤ (1/2 : ℝ)*s := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hround (hslab x hx) (abs_nonneg _) (by norm_num)
    linarith [ht x hx])
  linarith

#print axioms half_width_product
end KoldobskySplit
