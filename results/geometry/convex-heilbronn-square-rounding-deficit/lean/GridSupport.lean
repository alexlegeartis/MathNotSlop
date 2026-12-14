import RotatedSigns
import ClosedVertices
import Convexity

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem grid_strict_edge_support {n : ℕ} [NeZero n] (hn : 16≤n)
    (L : Fin n→ℝ) (hL : ∀i,0<L i)
    (hx : ∑ i,L i*(gridDir n i).1=0) (hy : ∑ i,L i*(gridDir n i).2=0)
    (i k : Fin n) (hk : 1<k.val) :
    let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
    0<cross (e i) (difference (gridVertex n e (i+k)) (gridVertex n e i)) := by
  let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
  let v : Fin n→ℝ×ℝ := gridVertex n e
  let fc : ℕ→Fin n := fun j => Fin.ofNat n j
  let F : ℕ→ℝ := fun j => cross (e i) (difference (v (i+fc (j+1))) (v i))
  let f : ℕ→ℝ := fun j=>if j<n-1 then cross (e i) (e (i+fc (j+1))) else 0
  let p := (n-1)/2
  have e_cross (a b : Fin n) :
      cross (e a) (e b) = (L a*L b)*cross (gridDir n a) (gridDir n b) := by
    dsimp [e,cross]; ring
  have offset (j : ℕ) (h : j<n) : (fc j).val=j := by
    change (j%n)=j
    exact Nat.mod_eq_of_lt h
  have succ_offset (j : ℕ) : fc (j+1)=fc j+1 := by
    apply Fin.ext
    have Hn : 1<n := by omega
    change (j+1)%n=(j%n+1%n)%n
    exact Nat.add_mod j 1 n
  have F0 : F 0=0 := by
    have H : fc (0+1)=1 := by rfl
    dsimp [F]
    rw [H,vertex_edge (by omega) e hx hy i]
    unfold cross
    ring
  have Fn : F (n-1)=0 := by
    have H : fc (n-1+1)=0 := by
      rw [show n-1+1=n by omega]
      apply Fin.ext
      change n%n=0
      exact Nat.mod_self _
    simp [F,H,difference,cross]
  have diff (j : ℕ) (hj : j<n-1) : F (j+1)-F j=f j := by
    dsimp [f,F]
    rw [if_pos hj,succ_offset (j+1),← add_assoc]
    have H := vertex_edge (by omega) e hx hy (i+fc (j+1))
    have E (a b c d : ℝ×ℝ) :
        cross a (difference b d)-cross a (difference c d)=cross a (difference b c) := by
      unfold difference cross
      simp
      ring
    change cross (e i) (difference (v (i+fc (j+1)+1)) (v i))-
      cross (e i) (difference (v (i+fc (j+1))) (v i)) = cross (e i) (e (i+fc (j+1)))
    rw [E,H]
  have telesc (m : ℕ) (hm : m≤n-1) : (∑ j∈Finset.range m,f j)=F m := by
    have E : ∑ j∈Finset.range m,f j = ∑ j∈Finset.range m,(F (j+1)-F j) :=
      Finset.sum_congr rfl (fun j hj=>(diff j ((Finset.mem_range.mp hj).trans_le hm)).symm)
    rw [E,Finset.sum_range_sub,F0,sub_zero]
  have hp1 : 0<f 0 := by
    have h0 : 0<n-1 := by omega
    rw [show f 0 = cross (e i) (e (i+fc 1)) by simp [f,h0],e_cross]
    have hk1 := offset 1 (by omega)
    exact mul_pos (mul_pos (hL _) (hL _)) ((grid_turn_sign i (fc 1) (by omega)).1 (by omega))
  have hp2 : f (n-1-1)<0 := by
    have h0 : n-1-1<n-1 := by omega
    dsimp [f]
    rw [if_pos h0,e_cross]
    have hk1 := offset (n-1-1+1) (by omega)
    exact mul_neg_of_pos_of_neg (mul_pos (hL _) (hL _))
      ((grid_turn_sign i _ (by omega)).2.2 (by omega))
  have hpp (j : ℕ) (hj : j<p) : 0≤f j := by
    dsimp [p] at hj
    have h : j<n-1 := by omega
    dsimp [f]
    rw [if_pos h,e_cross]
    have E := offset (j+1) (by omega)
    exact mul_nonneg (mul_nonneg (hL _).le (hL _).le) ((grid_turn_sign i _ (by omega)).1 (by omega)).le
  have hpn (j : ℕ) (hj : p≤j) : f j≤0 := by
    dsimp [p] at hj
    by_cases h : j<n-1
    · dsimp [f]
      rw [if_pos h,e_cross]
      have E := offset (j+1) (by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hL _).le (hL _).le)
        ((grid_turn_sign i _ (by omega)).2.1 (by omega))
    · simp [f,h]
  have ht : k.val-1<n-1 := by have := k.isLt; omega
  have H := signed_height_positive f (n:=n-1) (p:=p) (m:=k.val-1)
    (by omega) ht (by dsimp [p]; omega) hp1 hp2 hpp hpn
    (by rw [telesc _ le_rfl,Fn])
  rw [telesc _ ht.le] at H
  have q : fc (k.val-1+1)=k := by
    apply Fin.ext
    rw [offset _ (by have := k.isLt; omega),show k.val-1+1=k.val by omega]
  simpa only [F,q,v] using H

#print axioms grid_strict_edge_support
end OSP.HeilbronnRounding
