import Core
namespace Joag
open Finset
def bits3 (n : ℕ) : Fin 3 → Bool := fun i => (n / 2^(2-i.val)) % 2 == 1
/-- Each row retains the seven positive entries of the original coupling
    certificate. Triple entries are source code, target code, numerator /30. -/
def couplings (i : Fin 4) : List (ℕ × ℕ × ℕ) :=
  match i.val with
  | 0 => [(0,1,5),(0,2,2),(0,4,5),(2,2,3),(2,7,3),(5,7,6),(7,7,6)]
  | 1 => [(0,1,5),(0,3,2),(0,4,5),(2,3,3),(2,7,3),(5,7,6),(6,7,6)]
  | 2 => [(0,0,5),(0,3,2),(0,4,5),(3,3,3),(3,7,3),(5,7,6),(6,7,6)]
  | _ => [(0,2,5),(0,3,2),(0,4,5),(1,3,3),(1,7,3),(5,7,6),(6,7,6)]
def entry (i : Fin 4) (r : Fin 7) : ℕ × ℕ × ℕ :=
  (couplings i)[r.val]?.getD (0,0,0)
def src (i : Fin 4) (r : Fin 7) : Ω := Fin.insertNth i false (bits3 (entry i r).1)
def dst (i : Fin 4) (r : Fin 7) : Ω := Fin.insertNth i true (bits3 (entry i r).2.1)
def cw (i : Fin 4) (r : Fin 7) : ℕ := (entry i r).2.2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem src_marginal : ∀ (i : Fin 4) (x : Ω),
  (∑ r : Fin 7, if src i r = x then cw i r else 0) =
    (if x i then 0 else 6*w x) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem dst_marginal : ∀ (i : Fin 4) (x : Ω),
  (∑ r : Fin 7, if dst i r = x then cw i r else 0) =
    (if x i then 5*w x else 0) := by decide +kernel
set_option maxRecDepth 10000 in
theorem src_le_dst : ∀ (i : Fin 4) (r : Fin 7), src i r ≤ dst i r := by
  change ∀ (i : Fin 4) (r : Fin 7) (j : Fin 4), src i r j ≤ dst i r j
  decide +kernel
set_option maxRecDepth 10000 in
theorem mass_bit : ∀ i : Fin 4, mass (fun x => x i)=6 := by decide +kernel

noncomputable def lower (i : Fin 4) (g : Ω → ℝ) : ℝ :=
  ∑ x : Ω, if x i then 0 else (w x : ℝ)*g x
noncomputable def upper (i : Fin 4) (g : Ω → ℝ) : ℝ :=
  ∑ x : Ω, if x i then (w x : ℝ)*g x else 0
lemma fiber_sums (p : Fin 7 → Ω) (a : Fin 7 → ℕ) (g : Ω → ℝ) :
    ∑ r : Fin 7, (a r : ℝ)*g (p r) =
      ∑ x : Ω, ((∑ r : Fin 7, if p r = x then a r else 0 : ℕ):ℝ)*g x := by
  calc
    _ = ∑ r : Fin 7, ∑ x : Ω, (if p r=x then (a r:ℝ) else 0)*g x := by
      apply Finset.sum_congr rfl
      intro r _
      simp [ite_mul]
    _ = ∑ x : Ω, ∑ r : Fin 7, (if p r=x then (a r:ℝ) else 0)*g x := Finset.sum_comm
    _ = _ := by
      simp only [Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp
lemma src_sum (i : Fin 4) (g : Ω → ℝ) :
    ∑ r : Fin 7, (cw i r : ℝ)*g (src i r) = 6*lower i g := by
  rw [fiber_sums,lower,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [src_marginal]
  cases h:x i <;> simp [h] <;> ring
lemma dst_sum (i : Fin 4) (g : Ω → ℝ) :
    ∑ r : Fin 7, (cw i r : ℝ)*g (dst i r) = 5*upper i g := by
  rw [fiber_sums,upper,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [dst_marginal]
  cases h:x i <;> simp [h] <;> ring
lemma M_split (i : Fin 4) (g : Ω → ℝ) : M g=lower i g+upper i g := by
  unfold M lower upper
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h:x i <;> simp [h]
lemma M_bit_mul (i : Fin 4) (g : Ω → ℝ) : M (fun x=>X i x*g x)=upper i g := by
  unfold M X bit upper
  apply Finset.sum_congr rfl
  intro x _
  cases h:x i <;> simp [h]
lemma M_bit (i : Fin 4) : M (X i)=6 := by
  change M (ind (fun x => x i))=6
  rw [M_ind,mass_bit]
  norm_num
/-- The actual singleton covariance against an arbitrary increasing function. -/
theorem singleton_basis (i : Fin 4) (g : Ω → ℝ) (hg : Monotone g) : 0 ≤ C (X i) g := by
  have H : ∑ r : Fin 7, (cw i r:ℝ)*g (src i r) ≤ ∑ r : Fin 7, (cw i r:ℝ)*g (dst i r) :=
    Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hg (src_le_dst i r)) (by positivity))
  rw [src_sum,dst_sum] at H
  unfold C
  rw [M_bit_mul,M_bit,M_split i]
  linarith
end Joag
