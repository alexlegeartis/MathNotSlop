import Scale
import Major
namespace Water
open Set
open scoped Topology
theorem path_bv {α : ℝ} (ha : 0<α) : BV (wlog α) (path (branch α)) := by
  obtain ⟨C,hC,H⟩:=modulus ha
  obtain ⟨B,hB,G⟩:=modulus_major ha
  apply bv_major (K:=C*B) (by positivity)
  intro i u v hu huv hv
  have hw := (log_water ha).1 i
  have HT : u∈Icc (0:ℝ) 1 := ⟨hu,huv.trans hv⟩
  have HT' : v∈Icc (0:ℝ) 1 := ⟨hu.trans huv,hv⟩
  rcases huv.eq_or_lt with he|hlt
  · subst v; simp
    positivity
  · have hd : 0<v-u := sub_pos.mpr hlt
    have hd' : v-u≤1 := by linarith
    calc
      _ ≤ wlog α i*(C*phi α (v-u)) := mul_le_mul_of_nonneg_left (H u v HT HT' hlt) hw.le
      _ = C*(wlog α i*phi α (v-u)) := by ring
      _ ≤ C*(B*((v-u)+1/((i:ℝ)+2)^2)) := mul_le_mul_of_nonneg_left (G i (v-u) hd hd') hC.le
      _ = _ := by ring
end Water
