import Gauge
import Space
import CapThreshold
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

def baseNormals (m n : ℕ) : Set (Space m) :=
  range (fun i : Fin n=>plane (normal n (i.val:ℤ))) ∪
  (range (fun i : Fin m=>(2:ℝ)•axes i) ∪ range (fun i : Fin m=>-(2:ℝ)•axes i))
def cutNormal {m n : ℕ} (T : Threshold n) (i : Fin n) : Space m := T.t⁻¹•plane (middle n (i.val:ℤ))
def allNormals {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) : Set (Space m) :=
  baseNormals m n∪cutNormal T '' S

def cubeBox (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {y|∀i,|y i|≤1/2}

theorem baseNormals_finite (m n : ℕ) : (baseNormals m n).Finite :=
  (finite_range _).union ((finite_range _).union (finite_range _))
theorem allNormals_finite {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) : (allNormals (m:=m) T S).Finite :=
  (baseNormals_finite m n).union (S.toFinite.image _)

theorem baseNormals_norm {m n : ℕ} {a : Space m} (ha : a∈baseNormals m n) : ‖a‖≤2 := by
  rcases ha with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [norm_smul,plane_norm,normal_norm,axes_norm,Real.norm_eq_abs] <;> norm_num

theorem cutNormal_norm {m n : ℕ} (T : Threshold n) (i : Fin n) : ‖cutNormal (m:=m) T i‖=T.t⁻¹ := by
  rw [cutNormal,norm_smul,plane_norm,middle_norm,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans T.gt_one))]
theorem cutNormal_norm_lt {m n : ℕ} (T : Threshold n) (i : Fin n) : ‖cutNormal (m:=m) T i‖<1 := by
  rw [cutNormal_norm]
  exact (inv_lt_one₀ (zero_lt_one.trans T.gt_one)).2 T.gt_one

theorem allNormals_norm {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) {a : Space m} (ha : a∈allNormals T S) : ‖a‖≤2 := by
  rcases ha with ha|⟨i,hi,rfl⟩
  · exact baseNormals_norm ha
  · linarith [cutNormal_norm_lt (m:=m) T i]

theorem base_body_mem {m n : ℕ} (x : Space m) : x∈halfBody (baseNormals m n)↔
    planePart x∈planeBase n ∧ cubePart x∈cubeBox m := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [plane_inner] using h (plane (normal n (i.val:ℤ))) (Or.inl ⟨i,rfl⟩)
    · intro i
      have H := h ((2:ℝ)•axes i) (Or.inr (Or.inl ⟨i,rfl⟩))
      have H' := h (-(2:ℝ)•axes i) (Or.inr (Or.inr ⟨i,rfl⟩))
      rw [real_inner_smul_left,axes_inner] at H H'
      rw [abs_le]; constructor <;> linarith
  · rintro ⟨hP,hC⟩ a (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
    · rw [plane_inner]; exact hP i
    · rw [real_inner_smul_left,axes_inner]; have H: |cubePart x i|≤1/2 := hC i; linarith [le_abs_self (cubePart x i)]
    · rw [real_inner_smul_left,axes_inner]; have H: |cubePart x i|≤1/2 := hC i; linarith [neg_abs_le (cubePart x i)]

theorem cubeBox_compact (m : ℕ) : IsCompact (cubeBox m) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have he : cubeBox m=⋂i : Fin m,{y| |y i|≤(1:ℝ)/2} := by ext y; simp [cubeBox]
    rw [he]
    exact isClosed_iInter (fun i=>isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const)
  · apply (Metric.isBounded_closedBall (x:=(0:EuclideanSpace ℝ (Fin m))) (r:=(m:ℝ)+1)).subset
    intro y hy
    change dist y 0≤_
    rw [dist_zero_right]
    have hsq : ‖y‖^2≤(m:ℝ)/4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _≤∑i : Fin m,(1:ℝ)/4 := Finset.sum_le_sum (fun i _=>by have H:=hy i; rw [abs_le] at H; nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (by linarith : 0≤y i+1/2)])
        _=_ := by simp; ring
    have Hm : 0≤(m:ℝ) := by positivity
    nlinarith [sq_nonneg (m:ℝ),norm_nonneg y]

theorem base_body_compact {m n : ℕ} (hn : 2<n) (he : Even n) : IsCompact (halfBody (baseNormals m n)) := by
  have H := (base_compact hn he).prod (cubeBox_compact m)
  have heq : halfBody (baseNormals m n)=WithLp.toLp 2 '' (planeBase n×ˢcubeBox m) := by
    ext x; constructor
    · intro hx
      exact ⟨WithLp.ofLp x,(base_body_mem x).mp hx,WithLp.toLp_ofLp _ _⟩
    · rintro ⟨⟨z,y⟩,h,rfl⟩
      exact (base_body_mem _).mpr h
  rw [heq]
  exact H.image (WithLp.prod_continuous_toLp 2 ℂ (EuclideanSpace ℝ (Fin m)))

theorem body_subset_base {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) :
    halfBody (allNormals (m:=m) T S)⊆halfBody (baseNormals m n) := fun x hx a ha=>hx a (Or.inl ha)

theorem body_compact {m n : ℕ} (hn : 2<n) (he : Even n) (T : Threshold n) (S : Set (Fin n)) :
    IsCompact (halfBody (allNormals (m:=m) T S)) :=
  (base_body_compact hn he).of_isClosed_subset (halfBody_closed _) (body_subset_base T S)

theorem body_ball {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) :
    Metric.closedBall (0:Space m) (1/2)⊆halfBody (allNormals (m:=m) T S) := by
  intro x hx a ha
  have H:=real_inner_le_norm a x
  have hx' : ‖x‖≤1/2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have ht := mul_le_mul (allNormals_norm T S ha) hx' (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith

/-- Actual closed, bounded, convex polyhedron with nonempty interior.
The conventional equivalent definition of a polytope as a bounded finite
intersection of closed affine halfspaces is used. -/
def Polytope {m : ℕ} (K : Set (Space m)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∃A : Set (Space m),A.Finite ∧ K=halfBody A

theorem actual_polytope {m n : ℕ} (hn : 2<n) (he : Even n) (T : Threshold n) (S : Set (Fin n)) :
    Polytope (halfBody (allNormals (m:=m) T S)) := by
  refine ⟨body_compact hn he T S,halfBody_convex _,?_,allNormals T S,allNormals_finite T S,rfl⟩
  have H := interior_mono (body_ball (m:=m) T S)
  refine ⟨0,H ?_⟩
  have hb : Metric.ball (0:Space m) (1/2)⊆Metric.closedBall 0 (1/2) := Metric.ball_subset_closedBall
  have H' := interior_mono hb
  rw [Metric.isOpen_ball.interior_eq] at H'
  exact H' (Metric.mem_ball_self (by norm_num))
end
end Bacher
