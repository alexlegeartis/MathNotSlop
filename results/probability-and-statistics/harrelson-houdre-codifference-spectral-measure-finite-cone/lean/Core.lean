import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
open scoped BigOperators ComplexConjugate
open Set
namespace Codiff
noncomputable section

abbrev Vec (m : ℕ) := Fin (m+1) → ℂ
abbrev Data (m : ℕ) := Fin m → ℂ

def mass {m : ℕ} (u : Vec m) : ℝ := ∑ k, Complex.normSq (u k)
def RealVec {m : ℕ} (u : Vec m) : Prop := ∀ k, (u k).im = 0
def Circ {m : ℕ} (u : Vec m) : Prop := ∀ k, 2*(u k).re + Complex.normSq (u k)=0

def lag {m : ℕ} (u : Vec m) (h : ℕ) : ℂ :=
  ∑ k : Fin (m+1), if hh : k.val+h<m+1 then u k * conj (u ⟨k.val+h,hh⟩) else 0

def dat {m : ℕ} (u : Vec m) : Data m := fun h => lag u (h.val+1)

def poly {m : ℕ} (u : Vec m) (z : ℂ) : ℂ := ∑ k, u k * z^k.val

def sqpoly {m : ℕ} (u : Vec m) (z : ℂ) : ℝ := Complex.normSq (poly u z)

theorem mass_nonneg {m : ℕ} (u : Vec m) : 0 ≤ mass u :=
  Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _

theorem coord_le_mass {m : ℕ} (u : Vec m) (k : Fin (m+1)) :
    Complex.normSq (u k) ≤ mass u :=
  Finset.single_le_sum (f := fun i => Complex.normSq (u i))
    (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ _)

theorem mass_eq_zero {m : ℕ} (u : Vec m) : mass u = 0 ↔ u=0 := by
  constructor
  · intro hm
    ext k
    exact Complex.normSq_eq_zero.mp (le_antisymm ((coord_le_mass u k).trans_eq hm) (Complex.normSq_nonneg _))
  · rintro rfl
    simp [mass]

theorem mass_pos {m : ℕ} {u : Vec m} (hu : u≠0) : 0 < mass u :=
  lt_of_le_of_ne (mass_nonneg _) (Ne.symm (fun h => hu ((mass_eq_zero u).mp h)))

theorem mass_smul {m : ℕ} (r : ℝ) (u : Vec m) : mass (r • u)=r^2*mass u := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]

theorem lag_smul {m : ℕ} (r : ℝ) (u : Vec m) (h : ℕ) :
    lag (r • u) h = (r^2:ℝ) • lag u h := by
  unfold lag
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with hh
  · simp [Pi.smul_apply, Complex.real_smul, map_mul, pow_two]
    ring
  · simp

theorem dat_smul {m : ℕ} (r : ℝ) (u : Vec m) :
    dat (r • u) = (r^2:ℝ) • dat u := by
  ext h
  exact lag_smul r u (h.val+1)

theorem lag_zero {m : ℕ} (u : Vec m) : lag u 0 = (mass u:ℂ) := by
  unfold lag mass
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Nat.add_zero, dif_pos k.isLt, Fin.eta]
  exact Complex.mul_conj _

theorem lag_large {m : ℕ} (u : Vec m) {h : ℕ} (hh : m<h) : lag u h=0 := by
  unfold lag
  apply Finset.sum_eq_zero
  intro k hk
  have hn : ¬ k.val + h < m+1 := by omega
  simp [hn]

theorem lag_I {m : ℕ} (u : Vec m) (h : ℕ) : lag (Complex.I • u) h=lag u h := by
  unfold lag
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with hh
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
    have hi := Complex.I_mul_I
    calc
      Complex.I * u k * (-Complex.I * conj (u ⟨k.val+h,hh⟩))
          = -(Complex.I*Complex.I) * (u k * conj (u ⟨k.val+h,hh⟩)) := by ring
      _ = _ := by rw [hi]; ring
  · rfl

theorem dat_I {m : ℕ} (u : Vec m) : dat (Complex.I • u)=dat u := by
  ext h; exact lag_I u (h.val+1)

theorem mass_I {m : ℕ} (u : Vec m) : mass (Complex.I • u)=mass u := by
  unfold mass
  apply Finset.sum_congr rfl
  intro k hk
  simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

theorem continuous_mass {m : ℕ} : Continuous (mass : Vec m → ℝ) := by
  unfold mass
  simp only [Complex.normSq_apply]
  fun_prop

theorem continuous_lag {m : ℕ} (h : ℕ) : Continuous (fun u : Vec m => lag u h) := by
  unfold lag
  apply continuous_finset_sum
  intro k hk
  by_cases hh : k.val+h<m+1
  · simp only [dif_pos hh]
    fun_prop
  · simp only [dif_neg hh]
    exact continuous_const

theorem continuous_dat {m : ℕ} : Continuous (dat : Vec m → Data m) :=
  continuous_pi fun h => continuous_lag (h.val+1)

theorem circ_iff_normSq {m : ℕ} (u : Vec m) :
    Circ u ↔ ∀ k, Complex.normSq (1+u k)=1 := by
  unfold Circ
  simp only [Complex.normSq_add,Complex.normSq_one,one_mul,Complex.conj_re]
  constructor <;> intro H k <;> specialize H k <;> linarith

theorem circ_sum_re {m : ℕ} {u : Vec m} (hu : Circ u) :
    (∑ k, (u k).re) = - mass u / 2 := by
  have h : ∑ k : Fin (m+1), (2*(u k).re + Complex.normSq (u k)) = ∑ _k : Fin (m+1), (0:ℝ) :=
    Finset.sum_congr rfl (fun k _ => hu k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero] at h
  unfold mass
  linarith

theorem poly_smul {m : ℕ} (r : ℝ) (u : Vec m) (z : ℂ) :
    poly (r • u) z = (r:ℂ)*poly u z := by
  unfold poly; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk; simp [Pi.smul_apply, Complex.real_smul,mul_assoc]

theorem sqpoly_smul {m : ℕ} (r : ℝ) (u : Vec m) (z : ℂ) :
    sqpoly (r • u) z = r^2 * sqpoly u z := by
  simp [sqpoly,poly_smul,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

theorem sqpoly_nonneg {m : ℕ} (u : Vec m) (z : ℂ) : 0 ≤ sqpoly u z :=
  Complex.normSq_nonneg _

theorem poly_I {m : ℕ} (u : Vec m) (z : ℂ) :
    poly (Complex.I • u) z=Complex.I*poly u z := by
  unfold poly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem sqpoly_I {m : ℕ} (u : Vec m) (z : ℂ) :
    sqpoly (Complex.I • u) z = sqpoly u z := by
  simp [sqpoly,poly_I,Complex.normSq_mul]

end
end Codiff
