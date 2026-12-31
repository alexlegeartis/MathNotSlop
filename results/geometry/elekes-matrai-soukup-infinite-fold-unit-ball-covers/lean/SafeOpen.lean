import Tree
import Mathlib.Topology.Neighborhoods

namespace EMS
open Set Filter Topology
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Axes
variable (A : Axes ι)

/-- Safe centres: closed unit balls with no point of the original witness. -/
def Safe (c : E ι) : Prop := ∀ a∈A.witness,1<dist a c
noncomputable def shift (x : E ι) (s : ℝ) : E ι := x+EuclideanSpace.single A.i3 s

lemma shift_dist_self (x : E ι) (s : ℝ) : dist (A.shift x s) x=|s| := by
  rw [shift,dist_eq_norm]
  have he : x+EuclideanSpace.single A.i3 s-x=EuclideanSpace.single A.i3 s := by abel
  rw [he]
  simp
lemma shift_sq (x a : E ι) (s : ℝ) (ha : a A.i3=0) :
    dist (A.shift x s) a^2=dist x a^2+2*s*(x A.i3)+s^2 := by
  simp only [shift,dist_eq_norm]
  have he : x+EuclideanSpace.single A.i3 s-a=(x-a)+EuclideanSpace.single A.i3 s := by abel
  rw [he,norm_add_sq_real,EuclideanSpace.inner_single_right,PiLp.norm_single]
  simp [ha,Real.norm_eq_abs,sq_abs]
  ring

/-- For every point outside the compact witness envelope there is an
open ball of safe centres whose unit balls all contain that point.
The fourth coordinate shift gives a uniform margin, not just pointwise
avoidance of the witness. -/
theorem outside_safe_open (x : E ι) (hx : x∉A.wholeCompact) :
    ∃ c : E ι,∃ ε : ℝ,0<ε ∧ ∀ z∈Metric.ball c ε,A.Safe z ∧ x∈Metric.closedBall z 1 := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp A.wholeCompact_closed.isOpen_compl x hx
  have hda (a : E ι) (ha : a∈A.witness) : d≤dist x a := by
    by_contra hn
    have hb : a∈Metric.ball x d := by rw [Metric.mem_ball,dist_comm]; exact lt_of_not_ge hn
    exact hball hb (A.witness_subset_compact ha)
  let δ : ℝ := min (d^2/4) (1/2)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ≤1/2 := min_le_right _ _
  have hδ2 : δ≤d^2/4 := min_le_left _ _
  let r : ℝ := 1-δ
  have hr0 : 0<r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; linarith
  have hmar : 1<d^2+r^2 := by dsimp [r]; nlinarith [sq_nonneg δ,sq_pos_of_pos hd]
  let s : ℝ := if 0≤x A.i3 then r else -r
  have hs2 : s^2=r^2 := by by_cases h : 0≤x A.i3 <;> simp [s,h]
  have hsabs : |s|=r := by by_cases h : 0≤x A.i3 <;> simp [s,h,abs_of_pos hr0]
  have hsprod : 0≤s*(x A.i3) := by
    by_cases h : 0≤x A.i3
    · simp [s,h,mul_nonneg hr0.le h]
    · have h' : x A.i3≤0 := le_of_lt (lt_of_not_ge h)
      simp only [s,if_neg h]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h'
  let c := A.shift x s
  let μ := Real.sqrt (d^2+r^2)
  have hμ0 : 0≤μ := Real.sqrt_nonneg _
  have hμsq : μ^2=d^2+r^2 := Real.sq_sqrt (by positivity)
  have hμ : 1<μ := by nlinarith [sq_nonneg (μ-1)]
  have hcx : dist c x=r := (A.shift_dist_self x s).trans hsabs
  have hca (a : E ι) (ha : a∈A.witness) : μ≤dist c a := by
    have he := A.shift_sq x a s (A.witness_coord3_zero ha)
    have hda2 : d^2≤dist x a^2 := (sq_le_sq₀ hd.le dist_nonneg).mpr (hda a ha)
    apply (sq_le_sq₀ hμ0 dist_nonneg).mp
    rw [hμsq]
    change dist (A.shift x s) a^2≥d^2+r^2
    rw [he,hs2]
    nlinarith
  let ε := min ((μ-1)/2) ((1-r)/2)
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  have hε1 : ε≤(μ-1)/2 := min_le_left _ _
  have hε2 : ε≤(1-r)/2 := min_le_right _ _
  refine ⟨c,ε,hε,?_⟩
  intro z hz
  have hzc : dist z c<ε := hz
  refine ⟨?_,?_⟩
  · intro a ha
    have htri := dist_triangle c z a
    rw [dist_comm c z,dist_comm z a] at htri
    have hca' := hca a ha
    linarith
  · rw [Metric.mem_closedBall]
    have htri := dist_triangle x c z
    rw [dist_comm x c,dist_comm c z,hcx] at htri
    linarith

include A
lemma ball_infinite (x : E ι) {r : ℝ} (hr : 0<r) : (Metric.ball x r).Infinite := by
  let f : ℕ→E ι := fun n=>A.shift x (r*t n)
  have hfi : Function.Injective f := by
    intro m n he
    have h := congrArg (fun z : E ι=>z A.i3) he
    change (A.shift x (r*t m)) A.i3=(A.shift x (r*t n)) A.i3 at h
    simp [shift,PiLp.single_apply] at h
    exact t_injective (h.resolve_right hr.ne')
  exact (infinite_range_of_injective hfi).mono (by
    rintro z ⟨n,rfl⟩
    rw [Metric.mem_ball,A.shift_dist_self,abs_of_pos (mul_pos hr (t_pos n))]
    have ht := t_bound n
    rw [abs_of_pos (t_pos n)] at ht
    have h := mul_le_mul_of_nonneg_left ht hr.le
    nlinarith)

lemma dense_ball_infinite {D : Set (E ι)} (hD : Dense D) (x : E ι) {r : ℝ} (hr : 0<r) :
    (Metric.ball x r∩D).Infinite := by
  intro hf
  have hc := hD.open_subset_closure_inter (Metric.isOpen_ball : IsOpen (Metric.ball x r))
  rw [hf.isClosed.closure_eq] at hc
  exact A.ball_infinite x hr (hf.subset hc)

end Axes
end EMS
