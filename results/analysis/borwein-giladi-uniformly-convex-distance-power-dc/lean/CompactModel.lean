import SetModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
open Set Metric Filter Topology
open scoped ENNReal
namespace BG
noncomputable section

abbrev E (p : ℝ≥0∞) := PiLp p (fun _ : Fin 3 => ℝ)
variable (p : ℝ≥0∞) [Fact (1≤p)]
def xyz (a b c : ℝ) : E p := WithLp.toLp p ![a,b,c]
@[simp] lemma xyz_zero (a b c : ℝ) : xyz p a b c 0=a := rfl
@[simp] lemma xyz_one (a b c : ℝ) : xyz p a b c 1=b := rfl
@[simp] lemma xyz_two (a b c : ℝ) : xyz p a b c 2=c := rfl
lemma xyz_eq (a b c d e f : ℝ) :
    xyz p a b c - xyz p d e f = xyz p (a-d) (b-e) (c-f) := by
  ext i
  fin_cases i <;> rfl
lemma xyz_smul (t a b c : ℝ) : t•xyz p a b c = xyz p (t*a) (t*b) (t*c) := by
  ext i; fin_cases i <;> rfl
def project : E p →ₗ[ℝ] E p where
  toFun x := xyz p 0 (x 1) (x 2)
  map_add' x y := by ext i; fin_cases i <;> simp [xyz]
  map_smul' t x := by ext i; fin_cases i <;> simp [xyz]
lemma norm_xyz (hp : 0<p.toReal) (a b c : ℝ) :
    ‖xyz p a b c‖ = (|a|^p.toReal+|b|^p.toReal+|c|^p.toReal) ^ (1/p.toReal) := by
  rw [PiLp.norm_eq_sum hp,Fin.sum_univ_three]
  simp [Real.norm_eq_abs]
lemma norm_xyz_pow (hp : 0<p.toReal) (a b c : ℝ) :
    ‖xyz p a b c‖ ^ p.toReal = |a|^p.toReal+|b|^p.toReal+|c|^p.toReal := by
  rw [norm_xyz p hp,←Real.rpow_mul (by positivity),div_mul_cancel₀ _ hp.ne',Real.rpow_one]

def point (s : ℝ) : E p := xyz p s ((1-s)^(1/p.toReal)) (s^(1/p.toReal))
def axis : E p := xyz p 1 0 0
lemma axis_norm (hp : 0<p.toReal) : ‖axis p‖=1 := by
  rw [axis,norm_xyz p hp]; simp [Real.zero_rpow hp.ne']
lemma axis_smul (t : ℝ) : t•axis p = xyz p t 0 0 := by
  rw [axis,xyz_smul]; simp
def parameters (g : Gaps p.toReal) : Set ℝ := insert 0 (range g.t)
lemma param_bounds (g : Gaps p.toReal) {s : ℝ} (hs : s∈parameters p g) :
    0≤s ∧ s<1:= by
  rcases hs with rfl|⟨n,rfl⟩
  · norm_num
  · exact ⟨(g.t_pos n).le,by linarith [g.t_small n]⟩
lemma param_compact (g : Gaps p.toReal) : IsCompact (parameters p g) :=
  g.lim.isCompact_insert_range
def compactC (g : Gaps p.toReal) : Set (E p) := point p '' parameters p g
lemma point_continuous (hp : 0<p.toReal) : Continuous (point p) := by
  unfold point xyz
  apply (PiLp.continuous_toLp p _).comp
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_id
  · exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by positivity))
  · exact continuous_id.rpow_const (fun _ => Or.inr (by positivity))
lemma example_compact (hp : 0<p.toReal) (g : Gaps p.toReal) : IsCompact (compactC p g) :=
  (param_compact p g).image (point_continuous p hp)
lemma example_nonempty (g : Gaps p.toReal) : (compactC p g).Nonempty := ⟨point p 0,⟨0,by simp [parameters],rfl⟩⟩
lemma example_projection (hp : 0<p.toReal) (g : Gaps p.toReal) :
    ∀ x∈compactC p g, ‖project p x‖=1 := by
  rintro x ⟨s,hs,rfl⟩
  obtain ⟨h0,h1⟩ := param_bounds p g hs
  change ‖xyz p 0 ((1-s)^(1/p.toReal)) (s^(1/p.toReal))‖=1
  rw [norm_xyz p hp]
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _),abs_of_nonneg (Real.rpow_nonneg h0 _)]
  rw [←Real.rpow_mul (by linarith : 0≤1-s),←Real.rpow_mul h0,div_mul_cancel₀ _ hp.ne',Real.rpow_one,Real.rpow_one]
  rw [abs_zero,Real.zero_rpow hp.ne']
  have he : 0+(1-s)+s=1 := by ring
  rw [he,Real.one_rpow]
lemma example_inj (hp : 0<p.toReal) (g : Gaps p.toReal) :
    Set.InjOn (project p) (compactC p g) := by
  intro x hx y hy he
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  have hh := congrArg (fun z : E p => z 2) he
  change s^(1/p.toReal)=t^(1/p.toReal) at hh
  have h0 := (param_bounds p g hs).1
  have h1 := (param_bounds p g ht).1
  have hp' : 0<1/p.toReal := by positivity
  have hst := le_antisymm ((Real.rpow_le_rpow_iff h0 h1 hp').1 hh.le)
    ((Real.rpow_le_rpow_iff h1 h0 hp').1 hh.ge)
  subst t; rfl
lemma example_not_zero (hp : 0<p.toReal) (g : Gaps p.toReal) :
    (0:E p)∉compactC p g := by
  intro hx
  have hh := example_projection p hp g 0 hx
  simp at hh
theorem example_dc_set [StrictConvexSpace ℝ (E p)] (hp : 0<p.toReal) (g : Gaps p.toReal) :
    DCSet (compactC p g) :=
  dc_of_sphere_projection (project p) _ (example_projection p hp g) (example_inj p hp g)

def euclidEquiv : E p ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin 3 => ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
theorem example_repr (hp : 0<p.toReal) (g : Gaps p.toReal) : DCRepresentable (compactC p g) := by
  let e := euclidEquiv p
  let C := e '' compactC p g
  have hs : IsClosed C := ((example_compact p hp g).image e.continuous).isClosed
  have hn : C.Nonempty := (example_nonempty p g).image _
  have h := dc_repr_preimage e.toContinuousLinearMap (hilbert_dc_repr C hs hn)
  have he : e ⁻¹' C=compactC p g := by
    ext x; constructor
    · rintro ⟨y,hy,hy'⟩
      exact e.injective hy' ▸ hy
    · intro hx; exact ⟨x,hx,rfl⟩
  change DCRepresentable (e ⁻¹' C) at h
  rwa [he] at h

lemma axis_dist (hp : 0<p.toReal) {s : ℝ} (hs0 : 0≤s) (hs1 : s≤1) (t : ℝ) :
    dist (t•axis p) (point p s)=(1+|t-s|^p.toReal)^(1/p.toReal) := by
  rw [dist_eq_norm,axis_smul,point,xyz_eq,norm_xyz p hp]
  rw [zero_sub,zero_sub,abs_neg,abs_neg,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤1-s) _),
    abs_of_nonneg (Real.rpow_nonneg hs0 _)]
  rw [←Real.rpow_mul (by linarith : 0≤1-s),←Real.rpow_mul hs0,
    div_mul_cancel₀ _ hp.ne',Real.rpow_one,Real.rpow_one]
  ring_nf
lemma axis_dist_at_knots (hp : 0<p.toReal) (g : Gaps p.toReal) (n : ℕ) :
    infDist (g.t n•axis p) (compactC p g)=1 := by
  have hs : g.t n∈parameters p g := Or.inr ⟨n,rfl⟩
  have hpt : point p (g.t n)∈compactC p g := ⟨g.t n,hs,rfl⟩
  refine le_antisymm ?_ ?_
  · have hh := infDist_le_dist_of_mem (x:=g.t n•axis p) hpt
    rw [axis_dist p hp (g.t_pos n).le (by linarith [g.t_small n]),sub_self,abs_zero,
      Real.zero_rpow hp.ne',add_zero,Real.one_rpow] at hh
    exact hh
  · apply (le_infDist (example_nonempty p g)).2
    rintro y ⟨s,hs,rfl⟩
    obtain ⟨h0,h1⟩ := param_bounds p g hs
    rw [axis_dist p hp h0 h1.le]
    have hh := Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ))
      (show 1≤1+|g.t n-s|^p.toReal by have hh := Real.rpow_nonneg (abs_nonneg (g.t n-s)) p.toReal; linarith) (show 0≤1/p.toReal by positivity)
    simpa using hh
lemma axis_dist_at_mid (hp : 0<p.toReal) (g : Gaps p.toReal) (n : ℕ) :
    (1+(g.ell n/2)^p.toReal)^(1/p.toReal) ≤ infDist (g.mid n•axis p) (compactC p g) := by
  apply (le_infDist (example_nonempty p g)).2
  rintro y ⟨s,hs,rfl⟩
  obtain ⟨h0,h1⟩ := param_bounds p g hs
  have hsep : g.ell n/2≤|g.mid n-s| := by
    rcases hs with rfl|⟨k,rfl⟩
    · simpa using g.mid_sep_zero n
    · exact g.mid_sep n k
  rw [axis_dist p hp h0 h1.le]
  exact Real.rpow_le_rpow (by positivity [g.ell_pos n])
    (by have hh:=Real.rpow_le_rpow (show 0≤g.ell n/2 by positivity [g.ell_pos n]) hsep hp.le; linarith) (by positivity)

theorem compact_no_dc (hp : 0<p.toReal) (g : Gaps p.toReal) {α : ℝ} (ha : 0<α) :
    ¬LocalDC (fun x : E p => (infDist x (compactC p g))^α) 0 := by
  intro hd
  have hd' := line_restrict (axis_norm p hp) hd
  let F : ℝ → ℝ := fun t => (infDist (t•axis p) (compactC p g))^α
  have hv n : F (g.t n)=1 := by simp [F,axis_dist_at_knots p hp g n]
  obtain ⟨c,hc,hc'⟩ := pow_linear_lower (show 0<α/p.toReal by positivity)
  have hmid n : 1+(c*(1/2:ℝ)^p.toReal)*(g.ell n)^p.toReal ≤ F (g.mid n) := by
    have hg : 0<g.ell n := g.ell_pos n
    have hl := g.step n
    have hsmall : g.ell n/2≤1 := by linarith [g.t_small n,g.t_pos (n+1)]
    have hx : (g.ell n/2)^p.toReal≤1 := by
      have hh := Real.rpow_le_rpow (by positivity) hsmall hp.le
      simpa using hh
    have he := hc' _ (by positivity) hx
    have hd := Real.rpow_le_rpow (by positivity : 0≤(1+(g.ell n/2)^p.toReal)^(1/p.toReal))
      (axis_dist_at_mid p hp g n) ha.le
    rw [←Real.rpow_mul (by positivity)] at hd
    have he' : (1/p.toReal)*α=α/p.toReal := by ring
    rw [he'] at hd
    have he'' : (g.ell n/2)^p.toReal=(1/2:ℝ)^p.toReal*(g.ell n)^p.toReal := by
      rw [show g.ell n/2=(1/2:ℝ)*g.ell n by ring,Real.mul_rpow (by norm_num) hg.le]
    rw [he'', ←mul_assoc] at he
    rw [he''] at hd
    exact he.trans hd
  exact gap_obstruction g F hv (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) hmid hd'

end
end BG
