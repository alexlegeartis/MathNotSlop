import Crossing
namespace ExpStar
lemma two_reversals {ι : Type*} [Fintype ι] [Nonempty ι]
    {l t : ι → ℝ} (hl : PositiveRates l) (ht : PositiveRates t)
    {c x y z : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h1 : cdf t (c*x) < cdf l x) (h2 : cdf l y < cdf t (c*y))
    (h3 : cdf t (c*z) < cdf l z) : ¬ Star l t ∧ ¬ Star t l :=
  ⟨nonstar_cross hl ht hc hx hxy.le h1.le h2,
    nonstar_reverse_cross hl ht hc (hx.trans hxy) hyz.le h2.le h3⟩

theorem strict_integer_pairs {k : ℕ} (hk : 3 ≤ k) :
    ∃ (l t : Fin (k+1) → ℕ), (∀ i, 0 < l i ∧ 0 < t i) ∧
      StrictMajorized (fun i => (l i : ℝ)) (fun i => (t i : ℝ)) ∧
      ¬ Star (fun i => (l i : ℝ)) (fun i => (t i : ℝ)) ∧
      ¬ Star (fun i => (t i : ℝ)) (fun i => (l i : ℝ)) := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let m : Fin k := ⟨2, by omega⟩
  obtain ⟨l,t,s,hp,hm,ha,hs,h⟩ := crossing_grid (k := k) (by omega)
    (fun a => decide (a.val ≠ 1))
  refine ⟨l,t,hp,hm,two_reversals (c := 8) (x := s m) (y := s j) (z := s i)
    (fun a => by exact_mod_cast (hp a).1) (fun a => by exact_mod_cast (hp a).2)
    (by norm_num) (hs m) (ha (show j < m by exact Nat.lt_succ_self 1))
    (ha (show i < j by exact Nat.lt_succ_self 0)) ?_ ?_ ?_⟩
  · simpa [m] using h m
  · simpa [j] using h j
  · simpa [i] using h i
end ExpStar
