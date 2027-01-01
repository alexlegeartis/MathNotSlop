import FiberScalar
open Set Metric MeasureTheory WithLp
open scoped ENNReal RealInnerProductSpace
namespace Steiner
noncomputable section

abbrev Cross (d : ℕ) := E (d-1)
abbrev XY (d : ℕ) := Cross d × ℝ
abbrev L2XY (d : ℕ) := WithLp 2 (XY d)
def pole (d : ℕ) : L2XY d := toLp 2 (0,1)

lemma pole_norm (d : ℕ) : ‖pole d‖=1 := by
  simp [pole]

theorem rank_eq {d : ℕ} (hd : 0<d) :
    Module.finrank ℝ (L2XY d) = Module.finrank ℝ (E d) := by
  rw [(WithLp.linearEquiv 2 ℝ (XY d)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin,Module.finrank_self,finrank_euclideanSpace_fin]
  omega

def iso0 {d : ℕ} (hd : 0<d) : L2XY d ≃ₗᵢ[ℝ] E d :=
  (stdOrthonormalBasis ℝ (L2XY d)).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (rank_eq hd))).trans
      (stdOrthonormalBasis ℝ (E d)).repr.symm)

def iso {d : ℕ} (hd : 0<d) (u : Sphere d) : L2XY d ≃ₗᵢ[ℝ] E d :=
  (iso0 hd).trans ((ℝ ∙ ((iso0 hd) (pole d)-(u:E d)))ᗮ.reflection)

lemma iso_pole {d : ℕ} (hd : 0<d) (u : Sphere d) : iso hd u (pole d) = u := by
  unfold iso
  apply Submodule.reflection_sub
  rw [(iso0 hd).norm_map,pole_norm,u.property]

def coord {d : ℕ} (hd : 0<d) (u : Sphere d) : XY d ≃ᵐ E d :=
  (MeasurableEquiv.toLp 2 (XY d)).trans (iso hd u).toMeasurableEquiv
lemma coord_apply {d : ℕ} (hd : 0<d) (u : Sphere d) (z : Cross d) (t : ℝ) :
    coord hd u (z,t) = iso hd u (toLp 2 (z,t)) := rfl
lemma coord_preserving {d : ℕ} (hd : 0<d) (u : Sphere d) :
    MeasurePreserving (coord hd u) ((volume : Measure (Cross d)).prod volume) volume := by
  change MeasurePreserving (fun x => iso hd u (toLp 2 x)) volume volume
  exact (iso hd u).measurePreserving.comp (WithLp.volume_preserving_toLp (Cross d) ℝ)

lemma coord_sq {d : ℕ} (hd : 0<d) (u : Sphere d) (z : Cross d) (t : ℝ) :
    weight (coord hd u (z,t)) = ‖z‖^2+t^2 := by
  rw [weight,coord_apply,(iso hd u).norm_map,WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs,sq_abs]

lemma coord_inner {d : ℕ} (hd : 0<d) (u : Sphere d) (z : Cross d) (t : ℝ) :
    ⟪(u:E d),coord hd u (z,t)⟫=t := by
  rw [← iso_pole hd u,coord_apply,(iso hd u).inner_map_map,WithLp.prod_inner_apply]
  simp [pole]

lemma coord_line {d : ℕ} (hd : 0<d) (u : Sphere d) (z : Cross d) (t : ℝ) :
    coord hd u (z,t) = coord hd u (z,0)+t•(u:E d) := by
  rw [← iso_pole hd u,coord_apply,coord_apply,← map_smul,← map_add]
  congr 1
  apply WithLp.ofLp_injective
  change (z,t)=(z,0)+t•(0,1)
  simp

lemma coord_reflect {d : ℕ} (hd : 0<d) (u : Sphere d) (z : Cross d) (t : ℝ) :
    reflect u (coord hd u (z,t)) = coord hd u (z,-t) := by
  rw [reflect_formula,coord_inner,coord_line,coord_line hd u z (-t)]
  module

end
end Steiner
