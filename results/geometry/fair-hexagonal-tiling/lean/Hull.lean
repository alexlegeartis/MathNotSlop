import Cover
import Mathlib.Analysis.Convex.Hull
namespace Honey
open Set
private theorem o0 : offset (0:Fin 6) = (2,0) := by decide +kernel
private theorem o1 : offset (1:Fin 6) = (1,1) := by decide +kernel
private theorem o2 : offset (2:Fin 6) = (-1,1) := by decide +kernel
private theorem o3 : offset (3:Fin 6) = (-2,0) := by decide +kernel
private theorem o4 : offset (4:Fin 6) = (-1,-1) := by decide +kernel
private theorem o5 : offset (5:Fin 6) = (1,-1) := by decide +kernel
private theorem mix_le {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (hx : x ≤ c) (hy : y ≤ c) : a*x+b*y ≤ c :=
  (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,e,one_mul])

theorem hex_hull : {p : Raw | hex p.1 p.2} =
    convexHull ℝ (range (fun i => cast (offset i))) := by
  let S := range (fun i => cast (offset i))
  have C := convex_convexHull ℝ S
  have v (i : Fin 6) : cast (offset i) ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (mem_range_self i)
  apply Subset.antisymm
  · rintro ⟨x,y⟩ h
    change hex x y at h
    obtain ⟨a,b,c,d,e,f⟩ := h
    have X : -(2-|y|) ≤ x ∧ x ≤ 2-|y| := by
      rcases le_total 0 y with t|t
      · rw [abs_of_nonneg t]; constructor <;> linarith
      · rw [abs_of_nonpos t]; constructor <;> linarith
    have Y : |y| ≤ 1 := abs_le.mpr ⟨a,b⟩
    have L : (-(2-|y|),y) ∈ convexHull ℝ S := by
      rcases le_total 0 y with t|t
      · convert C (v 3) (v 2) (sub_nonneg.mpr b) t (sub_add_cancel 1 y) using 1
        ext <;> norm_num [cast,o0,o1,o2,o3,o4,o5,abs_of_nonneg t,smul_eq_mul] <;> ring
      · convert C (v 3) (v 4) (show 0 ≤ 1+y by linarith) (neg_nonneg.mpr t) (by ring) using 1
        ext <;> norm_num [cast,o0,o1,o2,o3,o4,o5,abs_of_nonpos t,smul_eq_mul] <;> ring
    have R : (2-|y|,y) ∈ convexHull ℝ S := by
      rcases le_total 0 y with t|t
      · convert C (v 0) (v 1) (sub_nonneg.mpr b) t (sub_add_cancel 1 y) using 1
        ext <;> norm_num [cast,o0,o1,o2,o3,o4,o5,abs_of_nonneg t,smul_eq_mul] <;> ring
      · convert C (v 0) (v 5) (show 0 ≤ 1+y by linarith) (neg_nonneg.mpr t) (by ring) using 1
        ext <;> norm_num [cast,o0,o1,o2,o3,o4,o5,abs_of_nonpos t,smul_eq_mul] <;> ring
    have pos : 0 < 2-|y| := by linarith
    let u := (2-|y|-x)/(2*(2-|y|))
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr X.2) (by positivity)
    have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0<2*(2-|y|))).mpr (by linarith [X.1]))
    have eq : u • (-(2-|y|),y) + (1-u) • (2-|y|,y) = (x,y) := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        unfold u <;> field_simp <;> ring
    exact eq ▸ C L R hu hv (by ring)
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      fin_cases i <;> norm_num [hex,cast,offset]
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz a b ha hb hab
      simp only [mem_setOf_eq,hex,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hx
      obtain ⟨g1,g2,g3,g4,g5,g6⟩ := hz
      have A := mul_nonneg ha (sub_nonneg.mpr h1)
      have B := mul_nonneg hb (sub_nonneg.mpr g1)
      refine ⟨by linarith,mix_le ha hb hab h2 g2,?_,?_,?_,?_⟩
      · linarith [mul_nonneg ha (sub_nonneg.mpr h3),mul_nonneg hb (sub_nonneg.mpr g3)]
      · linarith [mix_le ha hb hab h4 g4]
      · linarith [mul_nonneg ha (sub_nonneg.mpr h5),mul_nonneg hb (sub_nonneg.mpr g5)]
      · linarith [mix_le ha hb hab h6 g6]
end Honey
