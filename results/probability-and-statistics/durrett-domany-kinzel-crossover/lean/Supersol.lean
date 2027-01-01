import ContactRec
import BackRec
import Bellman
namespace DK
open Finset
noncomputable def F (R : ℕ→ℕ→ℝ) (t j : ℕ) : ℝ := ∑ i∈range t,R i j
lemma F_zero (R : ℕ→ℕ→ℝ) (j : ℕ) : F R 0 j=0 := by simp [F]
lemma F_upper (R : ℕ→ℕ→ℝ) (h : ∀ t j,R t j ≤ 1) (t j : ℕ) : F R t j≤t := by
 unfold F; calc
   _ ≤ ∑ i∈range t,(1:ℝ) := sum_le_sum fun i _=>h i j
   _ = _ := by simp
lemma F_avg (R : ℕ→ℕ→ℝ) (h : ∀ j, Antitone (fun t=>R t j)) (t j : ℕ) :
 R t j*(t:ℝ) ≤ F R t j := by
 unfold F
 calc
   _ = ∑ i∈range t,R t j := by simp [mul_comm]
   _ ≤ _ := sum_le_sum fun i hi => h j (mem_range.mp hi).le
lemma F_step (R : ℕ→ℕ→ℝ) (p : Params)
 (init : ∀ j,0<j→R 0 j=1)
 (step : ∀ t j, 0<j→R (t+1) j = u p*R t (j+1)+v p*R t (j-1)+w p*R t j)
 (t j : ℕ) (hj : 0<j) :
 F R (t+1) j=1+u p*F R t (j+1)+v p*F R t (j-1)+w p*F R t j := by
 unfold F
 rw [sum_range_succ']
 simp_rw [step _ j hj,init j hj,sum_add_distrib,← mul_sum]
 ring
lemma F_contact_zero (p : Params) (t : ℕ) :
 F (C p) (t+1) 0 = 1+(1-p.ε)*((1-p.d)*F (C p) t 0+p.d*F (C p) t 1) := by
 unfold F; rw [sum_range_succ']
 simp_rw [C_step_zero,C_zero,← mul_sum,sum_add_distrib,←mul_sum]
 ring
lemma F_D_zero (p : Params) (t : ℕ) : F (D p) t 0=0 := by simp [F,D_zero]
lemma contact_life (p : Params) (H : ℕ) (hH : 1≤H) (hd : p.d=1/(16*(H:ℝ))) :
 F (C p) ((16*H)^2) 0 ≤ 33/p.ε := by
 let N : ℕ := 16*H
 let c := 33/p.ε
 have he : 0≤c := div_nonneg (by norm_num) p.he.le
 have hu := prob_nonneg p
 have hh : (↑(N^2):ℝ) ≤ 256*(H:ℝ)^2 := by simp [N]; ring_nf; linarith
 have hn : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
 have eq0 : 8*p.d*(H:ℝ)=1/2 := by rw [hd]; field_simp [hn.ne'] <;> ring
 have hsmall : 8*p.d*(H:ℝ) ≤ 1 := by rw [eq0]; norm_num
 have hc : 1+2*p.d*256*(H:ℝ) ≤ p.ε*c := by
   have e1 : 2*p.d*256*(H:ℝ)=32 := by rw [hd]; field_simp [hn.ne'] <;> ring
   have e2 : p.ε*c=33 := by dsimp [c]; field_simp [p.he.ne']
   rw [e1,e2]; norm_num
 have edge (t : ℕ) (hx : F (C p) t 0≤c) (hy : F (C p) t 1≤DKBellman.G H 256 c 1) :
   F (C p) (t+1) 0≤c := by
   rw [F_contact_zero]
   exact DKBellman.killing _ _ _ _ _ _ _ p.he p.he1.le p.hd.le
     (by linarith [p.hd1]) (by norm_num) (by positivity) hc hx hy
 have h := DKBellman.bound (F (C p)) H (N^2) p.d (u p) (v p) (w p) 256 c
    hH hh p.hd.le hu.1 hu.2.1 hu.2.2 (prob_sum p) (prob_diff p) (prob_jump p)
    hsmall (by norm_num) he
    (by intro j; simp [F]) (F_upper _ (C_le_one p))
    edge
    (by intro t j hj hjH; exact (F_step _ p (fun j _=>C_zero p j) (C_step_pos p) t j hj).le)
    (N^2) le_rfl 0 (by omega)
 simpa [DKBellman.G,N,c] using h
lemma single_small (p : Params) (H : ℕ) (hH : 1≤H) (hd : p.d=1/(16*(H:ℝ))) :
 C p ((16*H)^2) 0 * (((16*H)^2 : ℕ):ℝ) ≤ 33/p.ε :=
 (F_avg _ (C_anti p) _ _).trans (contact_life p H hH hd)
lemma width_life (p : Params) (H : ℕ) (hH : 1≤H) (hd : p.d=1/(16*(H:ℝ))) :
 F (D p) ((16*H)^2) 1 ≤ 32*(16*(H:ℝ)) := by
 let N : ℕ := 16*H
 have hu := prob_nonneg p
 have hh : (↑(N^2):ℝ) ≤ 256*(H:ℝ)^2 := by simp [N]; ring_nf; linarith
 have hn : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
 have eq0 : 8*p.d*(H:ℝ)=1/2 := by rw [hd]; field_simp [hn.ne'] <;> ring
 have hsmall : 8*p.d*(H:ℝ) ≤ 1 := by rw [eq0]; norm_num
 have h := DKBellman.bound (F (D p)) H (N^2) p.d (u p) (v p) (w p) 256 0
    hH hh p.hd.le hu.1 hu.2.1 hu.2.2 (prob_sum p) (prob_diff p) (prob_jump p)
    hsmall (by norm_num) le_rfl (by intro; simp [F]) (F_upper _ (fun t j=>P_le_one _ _))
    (by intro t _ _; simp [F_D_zero])
    (by intro t j hj hjH; exact (F_step _ p (fun j hj=>by rw [D_init]; simp [Nat.ne_of_gt hj])
       (D_step p) t j hj).le)
    (N^2) le_rfl 1 hH
 unfold DKBellman.G at h
 dsimp [N] at h
 norm_num at h
 linarith
lemma width_small (p : Params) (H : ℕ) (hH : 1≤H) (hd : p.d=1/(16*(H:ℝ))) :
 D p ((16*H)^2) 1 * (((16*H)^2 : ℕ):ℝ) ≤ 32*(16*(H:ℝ)) :=
 (F_avg _ (D_anti p) _ _).trans (width_life p H hH hd)
end DK
