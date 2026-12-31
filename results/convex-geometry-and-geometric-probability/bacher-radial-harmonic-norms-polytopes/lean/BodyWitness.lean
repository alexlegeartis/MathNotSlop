import Body
import Irredundant
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

/-- The strict Cauchy inequality when one vector has maximal permitted
norm and the two vectors are distinct. -/
theorem inner_lt_max_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : H} {r : ℝ} (ha : ‖a‖=r) (hb : ‖b‖≤r) (hne : b≠a) : ⟪b,a⟫_ℝ<r^2 := by
  have hN : 0<‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos : 0<‖b-a‖^2 := by positivity
  have H := real_inner_self_eq_norm_sq (b-a)
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq] at H
  rw [real_inner_comm a b,ha] at H
  have hbs : ‖b‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) (ha ▸ norm_nonneg a)).mpr hb
  rw [real_inner_comm a b]
  nlinarith

theorem plane_axes_orthogonal {m : ℕ} (i : Fin m) (z : ℂ) : ⟪axes i,plane z⟫_ℝ=0 := by
  rw [axes_inner,cubePart_plane]; rfl

/-- The original normal is exposed at its unit normal, all cube and
cut constraints being strict there. -/
theorem normal_body_witness {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) (i : Fin n) :
    ∃x : Space m,⟪plane (normal n (i.val:ℤ)),x⟫_ℝ=1 ∧
      ∀b∈allNormals T S,b≠plane (normal n (i.val:ℤ))→⟪b,x⟫_ℝ<1 := by
  let a : Space m := plane (normal n (i.val:ℤ))
  have han : ‖a‖=1 := by simp [a,plane_norm,normal_norm]
  refine ⟨a,by rw [real_inner_self_eq_norm_sq,han]; norm_num,?_⟩
  intro b hb hne
  rcases hb with (⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,hj,rfl⟩
  · have H := inner_lt_max_sq han (by rw [plane_norm,normal_norm]) hne
    simpa using H
  · change ⟪(2:ℝ)•axes j,a⟫_ℝ<1
    rw [real_inner_smul_left,show ⟪axes j,a⟫_ℝ=0 from plane_axes_orthogonal _ _]; norm_num
  · change ⟪-(2:ℝ)•axes j,a⟫_ℝ<1
    rw [real_inner_smul_left,show ⟪axes j,a⟫_ℝ=0 from plane_axes_orthogonal _ _]; norm_num
  · have H := real_inner_le_norm (cutNormal T j) a
    rw [han,mul_one] at H
    exact H.trans_lt (cutNormal_norm_lt (m:=m) T j)

theorem cut_body_witness {m n : ℕ} (hn : 2<n) (T : Threshold n) (S : Set (Fin n)) (i : Fin n) :
    ∃x : Space m,⟪cutNormal T i,x⟫_ℝ=1 ∧ ∀b∈allNormals T S,b≠cutNormal T i→⟪b,x⟫_ℝ<1 := by
  let z := T.t•middle n (i.val:ℤ)
  let x : Space m := plane z
  have hpos : 0<T.t := zero_lt_one.trans T.gt_one
  obtain ⟨hnorm,hself,hother⟩ := middle_witness hn T i
  have hx : ⟪cutNormal T i,x⟫_ℝ=1 := by
    rw [cutNormal,real_inner_smul_left,plane_inner,show planePart x=z from rfl,hself,inv_mul_cancel₀ hpos.ne']
  refine ⟨x,hx,?_⟩
  intro b hb hne
  rcases hb with (⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,hj,rfl⟩
  · rw [plane_inner,show planePart x=z from rfl]; exact hnorm j
  · rw [real_inner_smul_left,show ⟪axes j,x⟫_ℝ=0 from plane_axes_orthogonal _ _]; norm_num
  · rw [real_inner_smul_left,show ⟪axes j,x⟫_ℝ=0 from plane_axes_orthogonal _ _]; norm_num
  · have hjne : j≠i := fun h=>hne (congrArg (cutNormal T) h)
    rw [cutNormal,real_inner_smul_left,plane_inner,show planePart x=z from rfl]
    have H := mul_lt_mul_of_pos_left (hother j hjne) (inv_pos.mpr hpos)
    rwa [inv_mul_cancel₀ hpos.ne'] at H

theorem maximal_normal_witness {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) {a : Space m} (ha : ‖a‖=2) :
    ∃x : Space m,⟪a,x⟫_ℝ=1 ∧ ∀b∈allNormals T S,b≠a→⟪b,x⟫_ℝ<1 := by
  refine ⟨(1/4:ℝ)•a,by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,ha]; norm_num,?_⟩
  intro b hb hne
  have H := inner_lt_max_sq ha (allNormals_norm T S hb) hne
  rw [real_inner_smul_right]
  nlinarith

theorem bodyNormals_irredundant {m n : ℕ} (hn : 2<n) (T : Threshold n) (S : Set (Fin n)) :
    Irredundant (allNormals (m:=m) T S) := by
  rintro a ((⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,hi,rfl⟩)
  · exact normal_body_witness T S i
  · apply maximal_normal_witness T S; simp [norm_smul,axes_norm]
  · apply maximal_normal_witness T S; simp [norm_smul,axes_norm]
  · exact cut_body_witness hn T S i

theorem allNormals_unit {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) {a : Space m}
    (ha : a∈allNormals T S) (hn : ‖a‖=1) : ∃i : Fin n,a=plane (normal n (i.val:ℤ)) := by
  rcases ha with (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,hi,rfl⟩
  · exact ⟨i,rfl⟩
  · simp [norm_smul,axes_norm] at hn
  · simp [norm_smul,axes_norm] at hn
  · linarith [cutNormal_norm_lt (m:=m) T i]

theorem allNormals_small {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) {a : Space m}
    (ha : a∈allNormals T S) (hn : ‖a‖<1) : ∃i∈S,a=cutNormal T i := by
  rcases ha with (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,hi,rfl⟩
  · simp [plane_norm,normal_norm] at hn
  · simp [norm_smul,axes_norm] at hn
  · simp [norm_smul,axes_norm] at hn
  · exact ⟨i,hi,rfl⟩
end
end Bacher
