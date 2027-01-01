import Prob
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.FieldSimp
open Set
namespace AK
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
lemma route_map (f : X→Y) (k : ℝ) (hf : ∀ x y, dist (f x) (f y)=k*dist x y)
    (x : X) (w : List X) (y : X) : route (f x) (w.map f) (f y)=k*route x w y := by
  induction w generalizing x with
  | nil => exact hf x y
  | cons u v ih => simp only [List.map_cons,route,hf,ih,mul_add]
lemma cycle_map (f : X→Y) (k : ℝ) (hf : ∀ x y, dist (f x) (f y)=k*dist x y) (w : List X) :
    cycle (w.map f)=k*cycle w := by
  cases w with
  | nil => simp [cycle]
  | cons u v => exact route_map f k hf u v u
lemma cycle_image {f : X→Y} {k : ℝ} (hk : 0≤k) (hf : Function.Injective f)
    (hscale : ∀ x y, dist (f x) (f y)=k*dist x y) {S : Set X} {m : ℕ} {ell : ℝ}
    (h : CycleOK S m ell) : CycleOK (f '' S) m (k*ell) := by
  obtain ⟨w,hw,hl⟩ := h
  refine ⟨w.map f,⟨by simpa using hw.1,hw.2.1.map hf,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hw.2.2 x hx,rfl⟩
  · rw [cycle_map f k hscale]
    exact mul_le_mul_of_nonneg_left hl hk
variable {d : ℕ}
def scaleC (k : ℝ) (S : Config d) : Config d := (fun x : Point d => k • x) '' S
lemma scale_dist {k : ℝ} (hk : 0<k) (x y : Point d) : dist (k•x) (k•y)=k*dist x y := by
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hk]
lemma scale_inj {k : ℝ} (hk : 0<k) : Function.Injective (fun x : Point d => k•x) := by
  intro x y he
  have h := congrArg (fun u : Point d => k⁻¹•u) he
  simpa only [smul_smul,inv_mul_cancel₀ hk.ne',one_smul] using h
lemma scale_inverse {k : ℝ} (hk : 0<k) (S : Config d) : scaleC k⁻¹ (scaleC k S)=S := by
  unfold scaleC
  rw [Set.image_image]
  have he : (fun x : Point d => k⁻¹ • (k • x))=id := by
    funext x
    rw [smul_smul,inv_mul_cancel₀ hk.ne',one_smul,id]
  rw [he,Set.image_id]
lemma scale_forward {k : ℝ} (hk : 0<k) (S : Config d) {m : ℕ} {ell : ℝ} :
    CycleOK S m ell ↔ CycleOK (scaleC k S) m (k*ell) := by
  constructor
  · exact cycle_image hk.le (scale_inj hk) (scale_dist hk)
  · intro h
    have H := cycle_image (inv_pos.mpr hk).le (scale_inj (inv_pos.mpr hk)) (scale_dist (inv_pos.mpr hk)) h
    change CycleOK (scaleC k⁻¹ (scaleC k S)) m (k⁻¹*(k*ell)) at H
    rwa [scale_inverse hk,←mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] at H
lemma cube_smul_iff {k s : ℝ} (hk : 0<k) (x : Point d) :
    k•x ∈ Cube d (k*s) ↔ x∈Cube d s := by
  change (∀ i, 0≤(k•x) i ∧ (k•x) i≤k*s) ↔ (∀ i,0≤x i ∧ x i≤s)
  simp only [PiLp.smul_apply,smul_eq_mul]
  constructor
  · intro H i
    exact ⟨nonneg_of_mul_nonneg_right (H i).1 hk,le_of_mul_le_mul_left (H i).2 hk⟩
  · intro H i
    exact ⟨mul_nonneg hk.le (H i).1,mul_le_mul_of_nonneg_left (H i).2 hk.le⟩
lemma scale_inter_cube {k s : ℝ} (hk : 0<k) (S : Config d) :
    scaleC k S ∩ Cube d (k*s)=scaleC k (S∩Cube d s) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,(cube_smul_iff hk x).1 hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hxc⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(cube_smul_iff hk x).2 hxc⟩
lemma scale_CEvent {k s : ℝ} (hk : 0<k) (S : Config d) (m : ℕ) (ell : ℝ) :
    scaleC k S∈CEvent d (k*s) m (k*ell) ↔ S∈CEvent d s m ell := by
  change CycleOK (scaleC k S∩Cube d (k*s)) m (k*ell) ↔ CycleOK (S∩Cube d s) m ell
  rw [scale_inter_cube hk]
  exact (scale_forward hk _).symm
/-- Unit-rate sample restricted to the enlarged cube, then shrunk by 1/k. -/
def scaledRestrict (k s : ℝ) (S : Config d) : Config d := scaleC k⁻¹ (S∩Cube d (k*s))
lemma scaled_restrict_event {k s : ℝ} (hk : 0<k) (m : ℕ) (ell : ℝ) :
    scaledRestrict k s ⁻¹' CEvent d s m ell = CEvent d (k*s) m (k*ell) := by
  ext S
  change scaledRestrict k s S∈CEvent d s m ell ↔ S∈CEvent d (k*s) m (k*ell)
  rw [←scale_CEvent hk (scaledRestrict k s S) m ell]
  unfold scaledRestrict
  have hInv := scale_inverse (inv_pos.mpr hk) (S∩Cube d (k*s))
  simp only [inv_inv] at hInv
  rw [hInv]
  change CycleOK ((S∩Cube d (k*s))∩Cube d (k*s)) m (k*ell) ↔ CycleOK (S∩Cube d (k*s)) m (k*ell)
  simp [inter_assoc]
end
end AK
