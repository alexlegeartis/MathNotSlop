import Ray
import Mathlib.Topology.MetricSpace.Pseudo.Pi
open Set Metric Filter Topology
namespace BRZ
noncomputable section

abbrev RayParameter := Icc (0:ℝ) 1

/-- The coordinate-ray realization uses the ordinary supremum metric on
a finite product of real lines, and hence is an actual metric space. -/
def axis (i:Fin 3) (a:ℝ) : Fin 3→ℝ := fun j=>if j=i then a else 0
def triodeSet : Set (Fin 3→ℝ) := {x | ∃ i:Fin 3, ∃ a∈Icc (0:ℝ) 1,x=axis i a}
abbrev Triode := ↥triodeSet

def rayPoint (i:Fin 3) (a:RayParameter) : Triode :=
  ⟨axis i a,⟨i,a,a.property,rfl⟩⟩

lemma rayPoint_repr (x:Triode) : ∃ i:Fin 3, ∃ a:RayParameter, rayPoint i a=x := by
  obtain ⟨i,a,ha,he⟩:=x.property
  exact ⟨i,⟨a,ha⟩,Subtype.ext he.symm⟩

lemma rayPoint_coord (i:Fin 3) (a:RayParameter) (j:Fin 3) :
    (rayPoint i a).val j=if j=i then (a:ℝ) else 0 := rfl

lemma axis_dist (i j:Fin 3) {a b:ℝ} (ha:0≤a) (hb:0≤b) :
    dist (axis i a) (axis j b)=rayDist i j a b := by
  by_cases he:i=j
  · subst j
    rw [rayDist,if_pos rfl]
    apply le_antisymm
    · apply (dist_pi_le_iff (abs_nonneg _)).2
      intro k
      by_cases hk:k=i <;> simp [axis,hk,Real.dist_eq]
    · have H := dist_le_pi_dist (axis i a) (axis i b) i
      simpa [axis,Real.dist_eq] using H
  · rw [rayDist,if_neg he]
    apply le_antisymm
    · apply (dist_pi_le_iff (ha.trans (le_max_left a b))).2
      intro k
      by_cases hi:k=i
      · subst k
        simpa [axis,he,Real.dist_eq,abs_of_nonneg ha] using le_max_left a b
      · by_cases hj:k=j
        · subst k
          simpa [axis,hi,Real.dist_eq,abs_of_nonneg hb] using le_max_right a b
        · simp [axis,hi,hj,ha.trans (le_max_left a b)]
    · apply max_le
      · have H := dist_le_pi_dist (axis i a) (axis j b) i
        simpa [axis,he,Real.dist_eq,abs_of_nonneg ha] using H
      · have H := dist_le_pi_dist (axis i a) (axis j b) j
        simpa [axis,Ne.symm he,Real.dist_eq,abs_of_nonneg hb] using H

lemma rayPoint_dist (i j:Fin 3) (a b:RayParameter) :
    dist (rayPoint i a) (rayPoint j b)=rayDist i j a b :=
  axis_dist i j a.property.1 b.property.1

def zeroParam : RayParameter := ⟨0,by simp⟩
def apex : Triode := rayPoint 0 zeroParam
lemma rayPoint_zero (i:Fin 3) : rayPoint i zeroParam=apex := by
  apply Subtype.ext
  funext j
  simp [rayPoint,apex,axis,zeroParam]

theorem triode_NP : NP1 Triode := by
  intro c x y z
  obtain ⟨ic,ac,rfl⟩:=rayPoint_repr c
  obtain ⟨ix,ax,rfl⟩:=rayPoint_repr x
  obtain ⟨iy,ay,rfl⟩:=rayPoint_repr y
  obtain ⟨iz,az,rfl⟩:=rayPoint_repr z
  simp only [rayPoint_dist]
  exact rayNP ic ix iy iz ax.property.1 ay.property.1 az.property.1

theorem triode_GP : GP1 Triode := triode_NP.gp1

end
end BRZ
