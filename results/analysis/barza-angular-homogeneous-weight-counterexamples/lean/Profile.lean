import Criteria
open MeasureTheory Set
namespace Barza
noncomputable section
def ray (D : Set Point) (t : ℝ) : Set ℝ := {x | 0 < x ∧ (x,t*x) ∈ D}
def rho (D : Set Point) (t : ℝ) : ℝ := sSup (ray D t)
variable {D : Set Point} {t x : ℝ}
lemma ray_bdd (hd : BoundedDomain D) (t : ℝ) : BddAbove (ray D t) := by
  obtain ⟨R,_,h⟩ := hd.2.2.2.1
  exact ⟨R, fun _ hx => (h hx.2).1.2.le⟩
lemma ray_ne (hd : BoundedDomain D) (ht : 0 < t) : (ray D t).Nonempty := by
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr (show D ≠ ∅ from by
    intro e
    exact hd.2.2.2.2 (by rw [e,measure_empty]))
  have hq := hd.2.1 hz
  let a := min z.1 (z.2/t)
  have ha : 0 < a := lt_min hq.1 (div_pos hq.2 ht)
  refine ⟨a,ha,hd.2.2.1 z hz (a,t*a) ⟨ha,mul_pos ht ha⟩ (min_le_left _ _) ?_⟩
  change t*a ≤ z.2
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp (min_le_right _ _)
lemma rho_pos (hd : BoundedDomain D) (ht : 0 < t) : 0 < rho D t := by
  obtain ⟨x,hx⟩ := ray_ne hd ht
  exact lt_of_lt_of_le hx.1 (le_csSup (ray_bdd hd t) hx)
lemma ray_lower (hd : BoundedDomain D) (ht : 0 < t) : Ioo 0 (rho D t) ⊆ ray D t := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup (ray_ne hd ht) hx.2
  exact ⟨hx.1,hd.2.2.1 _ hy.2 (x,t*x) ⟨hx.1,mul_pos ht hx.1⟩ hxy.le
    (mul_le_mul_of_nonneg_left hxy.le ht.le)⟩
lemma ray_upper (hd : BoundedDomain D) (t : ℝ) : ray D t ⊆ Ioc 0 (rho D t) :=
  fun _ hx => ⟨hx.1, le_csSup (ray_bdd hd t) hx⟩
lemma rho_anti (hd : BoundedDomain D) : AntitoneOn (rho D) (Ioi 0) := by
  intro s hs t ht hst
  apply csSup_le (ray_ne hd ht)
  intro x hx
  apply le_csSup (ray_bdd hd s)
  exact ⟨hx.1,hd.2.2.1 _ hx.2 (x,s*x) ⟨hx.1,mul_pos hs hx.1⟩ le_rfl
    (mul_le_mul_of_nonneg_right hst hx.1.le)⟩
lemma rho_mul_mono (hd : BoundedDomain D) :
    MonotoneOn (fun t => t * rho D t) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  change s * rho D s ≤ t * rho D t
  rw [mul_comm s, ← le_div_iff₀ hs']
  apply csSup_le (ray_ne hd hs')
  intro x hx
  have ha : 0 < s*x/t := div_pos (mul_pos hs' hx.1) ht'
  have he : t*(s*x/t) = s*x := by field_simp
  have hle : s*x/t ≤ x := (div_le_iff₀ ht').mpr (by
    rw [mul_comm x]; exact mul_le_mul_of_nonneg_right hst hx.1.le)
  have hm : s*x/t ∈ ray D t :=
    ⟨ha,hd.2.2.1 _ hx.2 (s*x/t,t*(s*x/t)) ⟨ha,mul_pos ht' ha⟩ hle he.le⟩
  rw [le_div_iff₀ hs', mul_comm x, mul_comm t]
  exact (div_le_iff₀ ht').mp (le_csSup (ray_bdd hd t) hm)
lemma rho_rectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    rho (rectangle a b) t = min a (b/t) := by
  have e : ray (rectangle a b) t = Ioo 0 (min a (b/t)) := by
    ext x
    change (0 < x ∧ (0 < x ∧ x < a) ∧ (0 < t*x ∧ t*x < b)) ↔
      (0 < x ∧ x < min a (b/t))
    rw [lt_min_iff, lt_div_iff₀ ht, mul_comm x t]
    exact ⟨fun h => ⟨h.1,h.2.1.2,h.2.2.2⟩,fun h =>
      ⟨h.1,⟨h.1,h.2.1⟩,mul_pos ht h.1,h.2.2⟩⟩
  rw [rho,e,csSup_Ioo (lt_min ha (div_pos hb ht))]
end
end Barza
