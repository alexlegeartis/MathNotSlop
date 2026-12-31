import Dynamics
open Set
namespace Katai
lemma closed_cell_in_hole {a b lo hi w : ℝ} {N : ℕ}
    (hw : 0 < w) (hb : b = a + N*w)
    (hl : a ≤ lo) (hr : hi ≤ b) (wide : 3*w < hi-lo) :
    ∃ i : Fin N, Icc (a+i.val*w) (a+(i.val+1:ℝ)*w) ⊆ Ioo lo hi := by
  let k := ⌊(lo-a)/w⌋₊
  have h0 : (k:ℝ) ≤ (lo-a)/w := Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) hw.le)
  have h1 : (lo-a)/w < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have c := (le_div_iff₀ hw).mp h0
  have d := (div_lt_iff₀ hw).mp h1
  have e : (k:ℝ)+1 < N := lt_of_mul_lt_mul_right (by linarith) hw.le
  have hk : k+1 < N := by exact_mod_cast e
  refine ⟨⟨k+1,hk⟩,?_⟩
  rintro x ⟨hx,hy⟩
  simp only [Nat.cast_add,Nat.cast_one] at hx hy
  constructor <;> linarith
end Katai
