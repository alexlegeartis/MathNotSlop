import Avoid
import Chart
import LiftArc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
open Set
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem denseArc (e f : E) (he : e ≠ 0) (hf : ∀ c : ℝ, f ≠ c • e)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ A : Arc E, ∀ v : U E, ∃ t ∈ Icc 0 A.L, ‖v.val-A.u t‖ < δ ∨ ‖v.val+A.u t‖ < δ := by
  classical
  obtain ⟨s,hs,fin,cover⟩ := (isCompact_sphere (0:E) 1).finite_cover_balls hd
  let T := insert e (insert f fin.toFinset)
  obtain ⟨l,hl⟩ := avoid T
  have nz (x : E) (hx : x ∈ T) : l x ≠ 0 := by
    apply hl x hx
    simp only [T,Finset.mem_insert,Set.Finite.mem_toFinset] at hx
    rcases hx with rfl|rfl|h
    · exact he
    · simpa using hf 0
    · have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hs h
      exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  let c := fun x => (l x)⁻¹ • x
  let S := T.image c
  have ce : c e ∈ S := Finset.mem_image_of_mem _ (by simp [T])
  have cf : c f ∈ S := Finset.mem_image_of_mem _ (by simp [T])
  have ne : c f ≠ c e := by
    intro h
    apply hf (l f * (l e)⁻¹)
    rw [← smul_smul]
    change f = l f • c e
    rw [← h]
    exact (smul_inv_smul₀ (nz f (by simp [T])) f).symm
  have one (x : E) (hx : x ∈ S) : l x = 1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simp only [c,map_smul,smul_eq_mul,inv_mul_cancel₀ (nz y hy)]
  obtain ⟨m,hm⟩ := separate S
  obtain ⟨X,dx,lx,mx,node⟩ := chart S l m one hm ce cf ne
  let J := S.image m
  have hj : J.Nonempty := ⟨_,Finset.mem_image_of_mem _ ce⟩
  let a := J.min' hj
  let b := J.max' hj + 1
  have ab : a < b := lt_add_of_le_of_pos (J.min'_le _ (J.max'_mem hj)) zero_lt_one
  obtain ⟨A,len,lift⟩ := liftArc l m X dx lx mx a b ab
  refine ⟨A,?_⟩
  intro v
  have hv : v.val ∈ Metric.sphere (0:E) 1 := by simpa [Metric.mem_sphere] using v.property
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (cover hv)
  obtain ⟨hxs,hball⟩ := Set.mem_iUnion.mp hx
  have xy : ‖v.val-x‖ < δ := by simpa [Metric.mem_ball,dist_eq_norm] using hball
  have xu : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hs hxs
  have xt : x ∈ T := by simp [T,hxs]
  have xc : c x ∈ S := Finset.mem_image_of_mem _ xt
  have jx : m (c x) ∈ J := Finset.mem_image_of_mem _ xc
  refine ⟨m (c x)-a,⟨sub_nonneg.mpr (J.min'_le _ jx),?_⟩,?_⟩
  · rw [len]
    exact sub_le_sub_right ((J.le_max' _ jx).trans (le_add_of_nonneg_right zero_le_one)) _
  rw [lift,node _ xc]
  let d := (l x)⁻¹
  have dn : d ≠ 0 := inv_ne_zero (nz x xt)
  have cx : c x = d • x := rfl
  rw [cx,norm_smul,xu,mul_one,Real.norm_eq_abs,smul_smul]
  rcases lt_or_gt_of_ne dn with neg|pos
  · right
    rw [abs_of_neg neg,inv_neg,neg_mul,inv_mul_cancel₀ dn,neg_one_smul,← sub_eq_add_neg]
    exact xy
  · left
    rw [abs_of_pos pos,inv_mul_cancel₀ dn,one_smul]
    exact xy
end CW
