import Projection
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

lemma inner_diff_le_dist {x y u : E} (hu : ‖u‖=1) :
    ⟪x,u⟫_ℝ-⟪y,u⟫_ℝ ≤ dist x y := by
  rw [←inner_sub_left,dist_eq_norm]
  simpa [hu] using real_inner_le_norm (x-y) u

/-- Uniform support-point modulus for width d, obtained using the exact
diameter gap, without taking subsequences. -/
noncomputable def modulus (d r : ℝ) : ℝ := min (r/2) (r^2/(32*d))

lemma modulus_pos {d r : ℝ} (hd : 0<d) (hr : 0<r) : 0<modulus d r := by
  unfold modulus
  exact lt_min (by positivity) (by positivity)

lemma modulus_half (d r : ℝ) : modulus d r ≤ r/2 := min_le_left _ _

lemma modulus_sq {d r : ℝ} (hd : 0<d) : 4*d*modulus d r ≤ r^2/8 := by
  have hh := min_le_right (r/2) (r^2/(32*d))
  change modulus d r ≤ r^2/(32*d) at hh
  have h := (le_div_iff₀ (show 0<32*d by positivity)).mp hh
  nlinarith

lemma close_from_gap {d r : ℝ} (hd : 0<d) (hr : 0<r) (A : WB E d)
    {u x p : E} (hu : ‖u‖=1) (hp : p∈A.K)
    (hx : dist x p < modulus d r)
    (hg : ⟪plus A u hu,u⟫_ℝ-⟪p,u⟫_ℝ ≤ 2*modulus d r) :
    dist x (plus A u hu)<r := by
  have hsq := plus_gap hd A u hu hp
  have h1 : ‖p-plus A u hu‖^2 ≤ 4*d*modulus d r := by
    calc
      _ ≤ 2*d*(⟪plus A u hu,u⟫_ℝ-⟪p,u⟫_ℝ) := hsq
      _ ≤ 2*d*(2*modulus d r) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have h2 := h1.trans (modulus_sq (r:=r) hd)
  have h3 : dist p (plus A u hu)<r/2 := by
    rw [dist_eq_norm]
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0≤r/2 by positivity) h 2
    nlinarith
  have ht := dist_triangle x p (plus A u hu)
  linarith [modulus_half d r]

theorem support_uniform {d r : ℝ} (hd : 0<d) (hr : 0<r) (A B : WB E d)
    (hAB : hausdorffDist B.K A.K < modulus d r) (u : E) (hu : ‖u‖=1) :
    dist (plus B u hu) (plus A u hu) < r := by
  obtain ⟨p,hp,hpdist⟩ := near_exists B A hAB (plus_max hd B u hu).1
  obtain ⟨q,hq,hqdist⟩ := near_exists A B (by rwa [hausdorffDist_comm]) (plus_max hd A u hu).1
  apply close_from_gap hd hr A hu hp hpdist
  have h1 := inner_diff_le_dist (x:=plus A u hu) (y:=q) hu
  have h2 := inner_diff_le_dist (x:=plus B u hu) (y:=p) hu
  have h3 := (plus_max hd B u hu).2 q hq
  linarith

/-- A lift in a nearby body, whose projection is near a given support
point, is near the unique lifted support point. -/
theorem lift_near_support {d r : ℝ} (hd : 0<d) (hr : 0<r)
    (A B : WB (Full E Z) d) (hAB : hausdorffDist B.K A.K < modulus d r)
    (u : E) (hu : ‖u‖=1) {x : Full E Z} (hx : x∈B.K)
    (hproj : dist (fst x) (plus (project A) u hu) < modulus d r) :
    dist x (plus A (embed u) (embed_unit hu))<r := by
  obtain ⟨p,hp,hpdist⟩ := near_exists B A hAB hx
  apply close_from_gap hd hr A (embed_unit hu) hp hpdist
  rw [embed_inner,embed_inner,project_plus hd A u hu]
  have h1 := inner_diff_le_dist (x:=plus (project A) u hu) (y:=fst x) hu
  rw [dist_comm] at h1
  have h2 := inner_diff_le_dist (x:=fst x) (y:=fst p) hu
  have h3 := fst_dist_le x p
  linarith

end Baz
