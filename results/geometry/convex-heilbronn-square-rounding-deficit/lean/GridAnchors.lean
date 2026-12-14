import GridStats
import FourCones
namespace OSP.HeilbronnRounding

def onDiamond (x:ℝ) : ℝ × ℝ := (dx x,dy x)

theorem diamond_side0 (x : ℝ) (h : x≤1) : onDiamond x = (1-x,x) := by
  unfold onDiamond dx dy ramp
  rw [max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
    max_eq_right (by linarith : x-3≤0)]
  congr 1 <;> ring

theorem diamond_side1 (x : ℝ) (hl : 1≤x) (hr : x≤2) : onDiamond x = (1-x,2-x) := by
  unfold onDiamond dx dy ramp
  rw [max_eq_left (by linarith : 0≤x-1),max_eq_right (by linarith : x-2≤0),
    max_eq_right (by linarith : x-3≤0)]
  congr 1 <;> ring

theorem diamond_side2 (x : ℝ) (hl : 2≤x) (hr : x≤3) : onDiamond x = (x-3,2-x) := by
  unfold onDiamond dx dy ramp
  rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
    max_eq_right (by linarith : x-3≤0)]
  congr 1 <;> ring

theorem diamond_side3 (x : ℝ) (h : 3≤x) : onDiamond x = (x-3,x-4) := by
  unfold onDiamond dx dy ramp
  rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
    max_eq_left (by linarith : 0≤x-3)]
  congr 1 <;> ring

theorem move_onDiamond_corner (x : ℝ) (i : Fin 4)
    (_h₀ : 0≤x) (_h₄ : x≤4) (hd : |x-(i.val:ℝ)|≤1/2) :
    move (onDiamond x) (corner i) = 2*|x-(i.val:ℝ)| := by
  have hb := abs_le.mp hd
  fin_cases i <;> simp only [Nat.cast_zero,Nat.cast_one] at hb ⊢
  · change -(1/2:ℝ)≤x-0 ∧ x-0≤1/2 at hb
    rw [diamond_side0 _ (by linarith only [hb.2])]
    change |1-x-1|+|x-0|=2*|x-0|
    rw [show 1-x-1 = -x by ring,abs_neg,sub_zero]
    ring
  · change -(1/2:ℝ)≤x-1 ∧ x-1≤1/2 at hb
    rcases le_total x 1 with h|h
    · rw [diamond_side0 _ h]
      change |1-x-0|+|x-1|=2*|x-1|
      rw [sub_zero,abs_sub_comm 1 x]
      ring
    · rw [diamond_side1 _ h (by linarith only [hb.2])]
      change |1-x-0|+|2-x-1|=2*|x-1|
      rw [sub_zero,show 2-x-1=1-x by ring,abs_sub_comm 1 x]
      ring
  · change -(1/2:ℝ)≤x-2 ∧ x-2≤1/2 at hb
    rcases le_total x 2 with h|h
    · rw [diamond_side1 _ (by linarith only [hb.1]) h]
      change |1-x-(-1)|+|2-x-0|=2*|x-2|
      rw [show 1-x-(-1)=2-x by ring,sub_zero,abs_sub_comm 2 x]
      ring
    · rw [diamond_side2 _ h (by linarith only [hb.2])]
      change |x-3-(-1)|+|2-x-0|=2*|x-2|
      rw [show x-3-(-1)=x-2 by ring,sub_zero,abs_sub_comm 2 x]
      ring
  · change -(1/2:ℝ)≤x-3 ∧ x-3≤1/2 at hb
    rcases le_total x 3 with h|h
    · rw [diamond_side2 _ (by linarith only [hb.1]) h]
      change |x-3-0|+|2-x-(-1)|=2*|x-3|
      rw [sub_zero,show 2-x-(-1)=3-x by ring,abs_sub_comm 3 x]
      ring
    · rw [diamond_side3 _ h]
      change |x-3-0|+|x-4-(-1)|=2*|x-3|
      rw [sub_zero,show x-4-(-1)=x-3 by ring]
      ring

theorem boxed_grid (x : ℝ) (h₀ : 0≤x) (h₄ : x≤4) : unitBox (onDiamond x) := by
  unfold unitBox onDiamond dx dy ramp
  simp only [max_def,abs_le]
  split_ifs <;> constructor <;> constructor <;> linarith

def corner_index (n : ℕ) (i : Fin 4) : ℕ := (n*i.val+2)/4

theorem corner_index_lt {n : ℕ} (hn : 16≤n) (i : Fin 4) : corner_index n i<n := by
  have B : i.val≤3 := by omega
  have N := Nat.mul_le_mul_left n B
  unfold corner_index
  omega

theorem corner_index_position {n : ℕ} (hn : 16≤n) (i : Fin 4) :
    |(corner_index n i:ℝ)*(4/(n:ℝ))-(i.val:ℝ)|≤(4/(n:ℝ))/2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have E := Nat.mod_add_div (n*i.val+2) 4
  have B := Nat.mod_lt (n*i.val+2) (by decide : 0<4)
  have lo : n*i.val≤4*corner_index n i+2 := by unfold corner_index; omega
  have hi : 4*corner_index n i≤n*i.val+2 := by unfold corner_index; omega
  have lo' : (n:ℝ)*i.val≤4*(corner_index n i:ℝ)+2 := by exact_mod_cast lo
  have hi' : 4*(corner_index n i:ℝ)≤(n:ℝ)*i.val+2 := by exact_mod_cast hi
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hn'
    field_simp
    nlinarith only [lo']
  · apply le_of_mul_le_mul_right _ hn'
    field_simp
    nlinarith only [hi']

theorem corner_index_near {n : ℕ} (hn : 16≤n) (i : Fin 4) :
    move (onDiamond ((corner_index n i:ℝ)*(4/(n:ℝ)))) (corner i) ≤ 4/(n:ℝ) := by
  have hN : (16:ℝ)≤n := by exact_mod_cast hn
  have hpos : 0<(n:ℝ) := by linarith
  have hΔ : 4/(n:ℝ)≤1/4 := (div_le_iff₀ hpos).2 (by linarith only [hN])
  have H := corner_index_position hn i
  have hi : (corner_index n i:ℝ)≤n := by exact_mod_cast (corner_index_lt hn i).le
  have h4 : (corner_index n i:ℝ)*(4/(n:ℝ))≤4 := by field_simp; linarith only [hi]
  rw [move_onDiamond_corner _ _ (by positivity) h4 (H.trans (by linarith only [hΔ]))]
  linarith only [H]

#print axioms boxed_grid
#print axioms corner_index_near
end OSP.HeilbronnRounding
