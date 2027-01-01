import Base
import Mathlib.Tactic.Module
namespace Larman
lemma center_unique (S : Set V) (c : V) (h0 : (0:V) ∈ S)
    (bound : ∀ x ∈ S, dot x x ≤ 1) (neg : ∀ x ∈ S, -x ∈ S)
    (cen : ∀ x ∈ S, (2:ℝ) • c - x ∈ S) : c=0 := by
  by_contra hc
  have pos := dot_pos hc
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / dot c c)
  have mem (i : ℕ) : ((2:ℝ)*i) • c ∈ S := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have h := cen _ (neg _ ih)
      rw [show (2:ℝ) • c - -(((2:ℝ)*i) • c) = (2*((i+1:ℕ):ℝ)) • c by push_cast; module] at h
      exact h
  have E := bound _ (mem n)
  rw [dot_smul_left,dot_smul_right] at E
  have hh := (div_lt_iff₀ pos).mp hn
  have n1 : (1:ℝ) ≤ n := by
    have hn0 : n ≠ 0 := by intro e; rw [e] at hh; norm_num at hh
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  nlinarith [mul_nonneg (sub_nonneg.mpr n1) (show 0 ≤ (n:ℝ)*dot c c by positivity)]

lemma not_Ellipsoid : ¬ Ellipsoid K := by
  rintro ⟨c,Q,_,hom,par,h⟩
  have hc : c=0 := by
    apply center_unique K c zero_mem (fun _ hx => dot_bound hx)
    · intro x hx
      change F (-x) ≤ 1
      rw [F_neg]
      exact hx
    · intro x hx
      rw [h,show (2:ℝ) • c - x - c = (-1:ℝ) • (x-c) by module,hom]
      simpa using (h x).mp hx
  subst c
  simp only [sub_zero] at h
  have A : 1 < (2/3:ℝ)*Q e₁ := by
    have t : Real.sqrt (2/3)^2 = 2/3 := Real.sq_sqrt (by norm_num)
    have H : Real.sqrt (2/3) • e₁ ∉ K := by
      unfold K; simp only [Set.mem_setOf_eq]
      simp only [F,a,b,e₁,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero]
      rw [t]
      norm_num
    rw [h,hom,t] at H
    exact lt_of_not_ge H
  have B : 1 < (17/16:ℝ)*Q e₃ := by
    have t : Real.sqrt (17/16)^2 = 17/16 := Real.sq_sqrt (by norm_num)
    have H : Real.sqrt (17/16) • e₃ ∉ K := by
      unfold K; simp only [Set.mem_setOf_eq]
      simp only [F,a,b,e₃,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero]
      rw [t]
      norm_num
    rw [h,hom,t] at H
    exact lt_of_not_ge H
  let x := (1/2:ℝ) • e₁
  let y := Real.sqrt (11/16) • e₃
  have t : Real.sqrt (11/16)^2 = 11/16 := Real.sq_sqrt (by norm_num)
  have hp : x+y ∈ K := by
    change F (x+y) ≤ 1
    simp only [F,a,b,x,y,e₁,e₃,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_sq]
    rw [t]
    norm_num
  have hm : x-y ∈ K := by
    change F (x-y) ≤ 1
    simp only [F,a,b,x,y,e₁,e₃,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_sq]
    rw [t]
    norm_num
  have p := (h _).mp hp
  have m := (h _).mp hm
  have w := par x y
  have qx : Q x = (1/2:ℝ)^2*Q e₁ := hom _ _
  have qy : Q y = (11/16:ℝ)*Q e₃ := by unfold y; rw [hom,t]
  rw [qx,qy] at w
  linarith
end Larman
