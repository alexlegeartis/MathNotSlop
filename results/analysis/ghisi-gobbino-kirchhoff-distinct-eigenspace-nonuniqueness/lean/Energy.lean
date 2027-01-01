import Model
import Departure
import Mathlib.Topology.Algebra.Monoid
open Set Filter Topology
open scoped BigOperators
namespace Kirchhoff
noncomputable section

lemma energy_deriv {n:ℕ} {lam a b:Vec n} {c:ℝ→ℝ} {R:ℝ} (U:LinearPath lam c R a b)
    {t:ℝ} (ht:t∈Ioo (-R) R) :
    HasDerivAt (fun s=>energy lam (U.f s)) (energyD lam (U.f t) (U.g t)) t := by
  unfold energy energyD
  have H (i:Fin n) : HasDerivAt (fun s=>lam i*(U.f s i)^2) (2*lam i*U.f t i*U.g t i) t := by
    have H := ((U.diff t ht i).pow 2).const_mul (lam i)
    have E' : lam i*(2*(U.f t i)^(2-1)*U.g t i)=2*lam i*U.f t i*U.g t i := by ring
    rw [←E']
    exact H
  have E : (∑ i:Fin n,fun s=>lam i*(U.f s i)^2)=(fun s=>∑ i:Fin n,lam i*(U.f s i)^2) := by
    funext s
    rw [Finset.sum_apply]
  rw [←E]
  exact HasDerivAt.sum (u:=Finset.univ) (fun i _=>H i)

lemma energy_cont {n:ℕ} {lam a b:Vec n} {c:ℝ→ℝ} {R T:ℝ}
    (U:LinearPath lam c R a b) (hR:0<R) (hT:T<R) :
    ContinuousOn (fun s=>energy lam (U.f s)) (Icc 0 T) := by
  intro t ht
  exact (energy_deriv U ⟨by linarith [ht.1],ht.2.trans_lt hT⟩).continuousAt.continuousWithinAt

lemma energy_nonneg {n:ℕ} {lam:Vec n} (hp:∀ i,0≤lam i) (x:Vec n):0≤energy lam x :=
  Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (sq_nonneg _)

/-- The leading derivative difference, obtained by finite summation of the
scalar departure limits, with no Taylor remainder assumed. -/
theorem energy_depart {n:ℕ} {lam a b:Vec n} {k:ℕ}
    (U:LinearPath lam (fun t=>1+t^k) 1 a b)
    (V:LinearPath lam (fun _=>1) 1 a b) :
    Tendsto (fun t=>(deriv (fun s=>energy lam (U.f s)) t-
      deriv (fun s=>energy lam (V.f s)) t)/t^(k+1)) rightZero
      (𝓝 (-2*normA2 lam a/((k:ℝ)+1))) := by
  have h0:(0:ℝ)∈Ioo (-1) 1:=by norm_num
  have hi (i:Fin n):
      Tendsto (fun t=>(2*lam i*U.f t i*U.g t i-2*lam i*V.f t i*V.g t i)/t^(k+1))
        rightZero (𝓝 (2*lam i*(a i*(-lam i*a i/((k:ℝ)+1))))) := by
    have H := departure zero_lt_one k (fun t=>U.f t i) (fun t=>V.f t i)
      (fun t=>U.g t i) (fun t=>V.g t i)
      (by rw [U.f0,V.f0]) (by rw [U.g0,V.g0])
      (fun t ht=>U.diff t ht i) (fun t ht=>V.diff t ht i)
      (fun t ht=>U.accel t ht i) (fun t ht=>by simpa using V.accel t ht i)
    have hu : Tendsto (fun t=>U.g t i) rightZero (𝓝 (b i)) := by
      simpa only [U.g0] using (U.accel 0 h0 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hv : Tendsto (fun t=>V.f t i) rightZero (𝓝 (a i)) := by
      simpa only [V.f0] using (V.diff 0 h0 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have P := (H.1.mul hu).add (hv.mul H.2.1)
    have P' := P.const_mul (2*lam i)
    simp only [U.f0,zero_mul,zero_add] at P'
    apply P'.congr'
    filter_upwards [right_pos] with t ht
    field_simp [pow_ne_zero _ ht.ne']
    <;> ring
  have A := tendsto_finsetSum Finset.univ (fun i (_:i∈Finset.univ)=>hi i)
  have E : (∑ i:Fin n,2*lam i*(a i*(-lam i*a i/((k:ℝ)+1))))=-2*normA2 lam a/((k:ℝ)+1) := by
    unfold normA2
    simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [E] at A
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  have ht' : t∈Ioo (-1) 1:=⟨by linarith [ht.1],ht.2⟩
  rw [(energy_deriv U ht').deriv,(energy_deriv V ht').deriv]
  unfold energyD
  rw [←Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv,Finset.sum_mul]
end
end Kirchhoff
