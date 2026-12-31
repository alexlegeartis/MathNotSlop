import Core

namespace SquareTwist

/-- Exact barycentric representation of a closed nondegenerate triangle. -/
lemma triangle_barycentric {a b c p : P} (h : 0<cross a b c)
    (h1 : 0≤cross a b p) (h2 : 0≤cross b c p) (h3 : 0≤cross c a p) :
    ∃ α β γ : ℝ, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
      p.1=α*a.1+β*b.1+γ*c.1 ∧ p.2=α*a.2+β*b.2+γ*c.2 := by
  refine ⟨cross b c p / cross a b c,cross c a p / cross a b c,cross a b p / cross a b c,
    div_nonneg h2 h.le,div_nonneg h3 h.le,div_nonneg h1 h.le,?_,?_,?_⟩
  all_goals field_simp [h.ne']; unfold cross; ring

lemma triangle_cross_nonpos {a b c p u v : P}
    (h : 0<cross a b c) (h1 : 0≤cross a b p) (h2 : 0≤cross b c p) (h3 : 0≤cross c a p)
    (ha : cross u v a≤0) (hb : cross u v b≤0) (hc : cross u v c≤0) : cross u v p≤0 := by
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,hx,hy⟩ := triangle_barycentric h h1 h2 h3
  have he : cross u v p = α*cross u v a+β*cross u v b+γ*cross u v c := by
    unfold cross; rw [hx,hy]
    calc
      _ = α*((v.1-u.1)*(a.2-u.2)-(v.2-u.2)*(a.1-u.1)) +
          β*((v.1-u.1)*(b.2-u.2)-(v.2-u.2)*(b.1-u.1)) +
          γ*((v.1-u.1)*(c.2-u.2)-(v.2-u.2)*(c.1-u.1)) +
          (α+β+γ-1)*((v.1-u.1)*u.2-(v.2-u.2)*u.1) := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα ha) (mul_nonpos_of_nonneg_of_nonpos hβ hb))
    (mul_nonpos_of_nonneg_of_nonpos hγ hc)

/-- Every closed quadrilateral point belongs to one of the two closed triangles along its diagonal. -/
lemma quad_two_triangles {q : Quad} (h : StrictQuad q) {p : P} (hp : closedQ q p) :
    let a := rp (q 0); let b := rp (q 1); let c := rp (q 2); let d := rp (q 3)
    (0<cross a b c ∧ 0≤cross a b p ∧ 0≤cross b c p ∧ 0≤cross c a p) ∨
    (0<cross a c d ∧ 0≤cross a c p ∧ 0≤cross c d p ∧ 0≤cross d a p) := by
  dsimp
  by_cases hsplit : 0≤cross (rp (q 0)) (rp (q 2)) p
  · right
    refine ⟨?_,hsplit,hp 2,hp 3⟩
    rw [cross_cycle]
    exact (strict_quad_real h 2).1
  · left
    refine ⟨(strict_quad_real h 0).1,hp 0,hp 1,?_⟩
    rw [cross_neg_swap (rp (q 2)) (rp (q 0)) p]
    linarith

lemma quad_cross_nonpos {q : Quad} (h : StrictQuad q) {p u v : P} (hp : closedQ q p)
    (hv : ∀ i : Fin 4,cross u v (rp (q i))≤0) : cross u v p≤0 := by
  rcases quad_two_triangles h hp with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · exact triangle_cross_nonpos ha hb hc hd (hv 0) (hv 1) (hv 2)
  · exact triangle_cross_nonpos ha hb hc hd (hv 0) (hv 2) (hv 3)

/-- Exact disjointness certificate: an edge of one polygon is a supporting separator for the other. -/
def Sep (q r : Quad) : Prop := ∃ i : Fin 4, ∀ j : Fin 4, cz (q i) (q (i+1)) (r j)≤0

lemma separated_disjoint {q r : Quad} (hr : StrictQuad r) (hs : Sep q r) {p : P}
    (hp : openQ q p) (hp' : closedQ r p) : False := by
  obtain ⟨i,hi⟩ := hs
  have hn := quad_cross_nonpos hr hp' (u:=rp (q i)) (v:=rp (q (i+1))) (fun j=>by
    rw [←cz_cast]; exact_mod_cast hi j)
  exact (not_lt_of_ge hn) (hp i)

/-- Every open face is a convex set in the actual real plane. -/
lemma openQ_convex (q : Quad) : Convex ℝ {p : P | openQ q p} := by
  intro x hx y hy a b ha hb hab
  change openQ q (a • x+b • y)
  have he : a=1-b := by linarith
  rw [he]
  have h_eq : (1-b) • x+b • y = mix x y b := by rfl
  rw [h_eq]
  exact open_mix hx hy hb (by linarith)

lemma closedQ_convex (q : Quad) : Convex ℝ {p : P | closedQ q p} := by
  intro x hx y hy a b ha hb hab
  change closedQ q (a • x+b • y)
  have he : a=1-b := by linarith
  rw [he]
  have h_eq : (1-b) • x+b • y = mix x y b := by rfl
  rw [h_eq]
  exact closed_mix hx hy hb (by linarith)

end SquareTwist
