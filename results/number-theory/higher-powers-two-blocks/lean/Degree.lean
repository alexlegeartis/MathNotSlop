import Blocks
namespace HB

theorem degree_equal {k l m n d : ℕ} (hk : 3≤k) (hl : 3≤l)
    (hmn : 0<m+n) (hd : 2≤d)
    (hx : (k-1)*m+2≤d) (hy : (l-1)*n+2≤d)
    (hu : (d:ℝ)-2≤((k:ℝ)*m+(l:ℝ)*n)/3) :
    k=3 ∧ l=3 ∧ 0<m ∧ m=n ∧ d=2*m+2 := by
  have K : (3:ℝ)≤k := by exact_mod_cast hk
  have L : (3:ℝ)≤l := by exact_mod_cast hl
  have M : (0:ℝ)≤m := Nat.cast_nonneg _
  have N : (0:ℝ)≤n := Nat.cast_nonneg _
  have D : (2:ℝ)≤d := by exact_mod_cast hd
  have X : ((k:ℝ)-1)*m+2≤d := by
    have h : (((k-1)*m+2:ℕ):ℝ)≤d := by exact_mod_cast hx
    push_cast [Nat.cast_sub (by omega : 1≤k)] at h
    exact h
  have Y : ((l:ℝ)-1)*n+2≤d := by
    have h : (((l-1)*n+2:ℕ):ℝ)≤d := by exact_mod_cast hy
    push_cast [Nat.cast_sub (by omega : 1≤l)] at h
    exact h
  have A : (k:ℝ)*m≤(3/2:ℝ)*((k:ℝ)-1)*m := by nlinarith [mul_nonneg (sub_nonneg.mpr K) M]
  have B : (l:ℝ)*n≤(3/2:ℝ)*((l:ℝ)-1)*n := by nlinarith [mul_nonneg (sub_nonneg.mpr L) N]
  have E₁ : (k:ℝ)*m=(3/2:ℝ)*((k:ℝ)-1)*m := by linarith
  have E₂ : (l:ℝ)*n=(3/2:ℝ)*((l:ℝ)-1)*n := by linarith
  have E₃ : ((k:ℝ)-1)*m+2=d := by linarith
  have E₄ : ((l:ℝ)-1)*n+2=d := by linarith
  have hM : 0<m := by
    by_contra! h
    have e : m=0 := by omega
    rw [e,Nat.cast_zero,mul_zero,zero_add] at E₃
    have nP : 0<n := by omega
    have hprod : 0<((l:ℝ)-1)*(n:ℝ) := mul_pos (by linarith) (by exact_mod_cast nP)
    linarith
  have hN : 0<n := by
    by_contra! h
    have e : n=0 := by omega
    rw [e,Nat.cast_zero,mul_zero,zero_add] at E₄
    have hprod : 0<((k:ℝ)-1)*(m:ℝ) := mul_pos (by linarith) (by exact_mod_cast hM)
    linarith
  have eK : ((k:ℝ)-3)*(m:ℝ)=0 := by linarith
  have eL : ((l:ℝ)-3)*(n:ℝ)=0 := by linarith
  have eK' : (k:ℝ)=3 := by
    rcases mul_eq_zero.mp eK with h|h
    · linarith
    · exact False.elim ((Nat.cast_ne_zero.mpr hM.ne') h)
  have eL' : (l:ℝ)=3 := by
    rcases mul_eq_zero.mp eL with h|h
    · linarith
    · exact False.elim ((Nat.cast_ne_zero.mpr hN.ne') h)
  have K' : k=3 := by exact_mod_cast eK'
  have L' : l=3 := by exact_mod_cast eL'
  rw [eK'] at E₃
  rw [eL'] at E₄
  have eMN : (m:ℝ)=(n:ℝ) := by linarith
  have eD : (d:ℝ)=2*(m:ℝ)+2 := by linarith
  exact ⟨K',L',hM,by exact_mod_cast eMN,by exact_mod_cast eD⟩
end HB
