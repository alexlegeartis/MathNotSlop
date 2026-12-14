import GridQuadrature

namespace OSP.HeilbronnRounding
open scoped BigOperators

def dx (x:ℝ) : ℝ := 1-x+2*ramp 2 x
def dy (x:ℝ) : ℝ := x-2*ramp 1 x+2*ramp 3 x
def ax (x:ℝ) : ℝ := 1-x+2*ramp 1 x-2*ramp 2 x+2*ramp 3 x
def ay (x:ℝ) : ℝ := x-2*ramp 1 x+2*ramp 2 x-2*ramp 3 x

theorem abs_dx (x : ℝ) : |dx x|=ax x := by
  unfold dx ax ramp
  rcases le_or_gt x 1 with h|h
  · rw [max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
      max_eq_right (by linarith : x-3≤0),abs_of_nonneg (by linarith : 0≤1-x+2*0)]
    ring
  rcases le_or_gt x 2 with h'|h'
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_right (by linarith : x-2≤0),
      max_eq_right (by linarith : x-3≤0),abs_of_nonpos (by linarith : 1-x+2*0≤0)]
    ring
  rcases le_or_gt x 3 with h''|h''
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
      max_eq_right (by linarith : x-3≤0),abs_of_nonpos (by linarith : 1-x+2*(x-2)≤0)]
    ring
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
      max_eq_left (by linarith : 0≤x-3),abs_of_nonneg (by linarith : 0≤1-x+2*(x-2))]
    ring

theorem abs_dy (x : ℝ) (hx : 0≤x) (hX : x≤4) : |dy x|=ay x := by
  unfold dy ay ramp
  rcases le_or_gt x 1 with h|h
  · rw [max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
      max_eq_right (by linarith : x-3≤0),abs_of_nonneg (by linarith : 0≤x-2*0+2*0)]
    ring
  rcases le_or_gt x 2 with h'|h'
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_right (by linarith : x-2≤0),
      max_eq_right (by linarith : x-3≤0),abs_of_nonneg (by linarith : 0≤x-2*(x-1)+2*0)]
    ring
  rcases le_or_gt x 3 with h''|h''
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
      max_eq_right (by linarith : x-3≤0),abs_of_nonpos (by linarith : x-2*(x-1)+2*0≤0)]
    ring
  · rw [max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
      max_eq_left (by linarith : 0≤x-3),
      abs_of_nonpos (by linarith : x-2*(x-1)+2*(x-3)≤0)]
    ring

theorem linear_trap (Δ a b x : ℝ) :
    trap Δ (fun t=>a+b*t) x = (a*(x+Δ)+b*(x+Δ)^2/2)-(a*x+b*x^2/2) := by
  unfold trap
  ring

noncomputable def quad (n:ℕ) (Δ:ℝ) (f : ℝ→ℝ) : ℝ := ∑ i∈Finset.range n,trap Δ f ((i:ℝ)*Δ)

theorem quad_add (n:ℕ) (Δ:ℝ) (f g : ℝ→ℝ) :
    quad n Δ (fun x=>f x+g x) = quad n Δ f+quad n Δ g := by
  unfold quad
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by unfold trap; ring)

theorem quad_smul (n:ℕ) (Δ a:ℝ) (f : ℝ→ℝ) :
    quad n Δ (fun x=>a*f x) = a*quad n Δ f := by
  unfold quad
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by unfold trap; ring)

theorem quad_linear (n:ℕ) (Δ a b:ℝ) (h : (n:ℝ)*Δ=4) :
    quad n Δ (fun x=>a+b*x) = 4*a+8*b := by
  unfold quad
  simp_rw [linear_trap]
  have T := Finset.sum_range_sub (fun i : ℕ=>a*((i:ℝ)*Δ)+b*((i:ℝ)*Δ)^2/2) n
  conv_lhs =>
    arg 2
    intro i
    rw [show (i:ℝ)*Δ+Δ=((i+1:ℕ):ℝ)*Δ by push_cast; ring]
  rw [T,h]
  simp
  ring

theorem diamond_quad_error (n : ℕ) (Δ : ℝ) (hΔ : 0<Δ) (h : (n:ℝ)*Δ=4) :
    |quad n Δ dx|≤Δ^2 ∧ |quad n Δ dy|≤Δ^2 ∧
    |quad n Δ ax-2|≤Δ^2 ∧ |quad n Δ ay-2|≤Δ^2 := by
  have bounds1 := ramp_grid_error 1 Δ hΔ n
  have bounds2 := ramp_grid_error 2 Δ hΔ n
  have bounds3 := ramp_grid_error 3 Δ hΔ n
  have E1 : primitive 1 4 - primitive 1 0 = 9/2 := by norm_num [primitive,ramp,max_def]
  have E2 : primitive 2 4 - primitive 2 0 = 2 := by norm_num [primitive,ramp,max_def]
  have E3 : primitive 3 4 - primitive 3 0 = 1/2 := by norm_num [primitive,ramp,max_def]
  rw [h,E1] at bounds1
  rw [h,E2] at bounds2
  rw [h,E3] at bounds3
  change 0≤quad n Δ (ramp 1)-9/2 ∧ quad n Δ (ramp 1)-9/2 ≤ Δ^2/8 at bounds1
  change 0≤quad n Δ (ramp 2)-2 ∧ quad n Δ (ramp 2)-2 ≤ Δ^2/8 at bounds2
  change 0≤quad n Δ (ramp 3)-1/2 ∧ quad n Δ (ramp 3)-1/2 ≤ Δ^2/8 at bounds3
  have L1 : quad n Δ (fun x=>1-x) = -4 := by
    have F : (fun x : ℝ=>1-x)=(fun x => 1+(-1)*x) := by funext x; ring
    rw [F,quad_linear n Δ 1 (-1) h]
    norm_num
  have L2 : quad n Δ (fun x=>x) = 8 := by
    have F : (fun x : ℝ=>x) = (fun x=>0+1*x) := by funext x; ring
    rw [F,quad_linear n Δ 0 1 h]
    norm_num
  have subQ (f g : ℝ→ℝ) : quad n Δ (fun x=>f x-g x)=quad n Δ f-quad n Δ g := by
    unfold quad
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold trap; ring)
  have P := sq_nonneg Δ
  refine ⟨?_,?_,?_,?_⟩
  · unfold dx
    rw [quad_add,quad_smul,L1,abs_le]
    constructor <;> linarith only [bounds2.1,bounds2.2,P]
  · unfold dy
    rw [quad_add,subQ,quad_smul,quad_smul,L2,abs_le]
    constructor <;> linarith only [bounds1.1,bounds1.2,bounds3.1,bounds3.2,P]
  · unfold ax
    rw [quad_add,subQ,quad_add,quad_smul,quad_smul,quad_smul,L1,abs_le]
    constructor <;> linarith only [bounds1.1,bounds1.2,bounds2.1,bounds2.2,bounds3.1,bounds3.2,P]
  · unfold ay
    rw [subQ,quad_add,subQ,quad_smul,quad_smul,quad_smul,L2,abs_le]
    constructor <;> linarith only [bounds1.1,bounds1.2,bounds2.1,bounds2.2,bounds3.1,bounds3.2,P]

#print axioms abs_dx
#print axioms abs_dy
#print axioms diamond_quad_error
end OSP.HeilbronnRounding
