import TorsionOverlap
import Mathlib.Data.Int.GCD
namespace OSP.Erdos660

theorem difference_exponent_ranges {K : Type*} [Field K] (ζ : K) (hζ : ζ≠0)
    (a b d : ℕ) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hab : Nat.Coprime a b) (hper : ζ ^ (d*a*b)=1) (k : ℕ) :
    ∃ i<d*a, ∃ j<d*b, ζ^((b:ℤ)*i-(a:ℤ)*j) = ζ^k := by
  let I : ℤ := (k:ℤ)*Nat.gcdB a b
  let J : ℤ := -(k:ℤ)*Nat.gcdA a b
  have H := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at H
  have HB : (b:ℤ)*I-(a:ℤ)*J=(k:ℤ) := by
    dsimp [I,J]
    push_cast at H
    linear_combination -(k:ℤ)*H
  let m := d*a
  let n := d*b
  have hm : 0<m := Nat.mul_pos hd ha
  have hn : 0<n := Nat.mul_pos hd hb
  let i := (I % (m:ℤ)).toNat
  let j := (J % (n:ℤ)).toNat
  have Hi : (i:ℤ)=I % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))
  have Hj : (j:ℤ)=J % (n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))
  have Hi' : i<m := by
    have H := Int.emod_lt_of_pos I (show (0:ℤ)<m by exact_mod_cast hm)
    rw [←Hi] at H; exact_mod_cast H
  have Hj' : j<n := by
    have H := Int.emod_lt_of_pos J (show (0:ℤ)<n by exact_mod_cast hn)
    rw [←Hj] at H; exact_mod_cast H
  refine ⟨i,Hi',j,Hj',?_⟩
  have he : (b:ℤ)*i-(a:ℤ)*j = (k:ℤ) + (↑(d*a*b):ℤ)*(J/(n:ℤ)-I/(m:ℤ)) := by
    have hI := Int.emod_add_mul_ediv I (m:ℤ)
    have hJ := Int.emod_add_mul_ediv J (n:ℤ)
    rw [←Hi] at hI
    rw [←Hj] at hJ
    have hmn : ((m:ℤ)*b : ℤ) = ↑(d*a*b) := by simp [m]
    have hnm : ((n:ℤ)*a : ℤ) = ↑(d*a*b) := by push_cast; simp [n]; ring
    rw [← hmn]
    linear_combination (b:ℤ)*hI - (a:ℤ)*hJ + HB + (J/(n:ℤ))*(hnm-hmn)
  rw [he,zpow_add₀ hζ,zpow_mul,zpow_natCast,zpow_natCast,hper,one_zpow,mul_one]

noncomputable def powerOrbit (ζ : ℂ) (N : ℕ) : Finset ℂ := by
  classical
  exact (Finset.range N).image (fun i : ℕ => ζ^i)

theorem powerOrbit_card (ζ : ℂ) (N : ℕ)
    (hinj : ∀ i<N, ∀ j<N, ζ^i=ζ^j → i=j) : (powerOrbit ζ N).card=N := by
  classical
  unfold powerOrbit
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb h
  exact hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h

theorem cross_orbit_realized (ζ : ℂ) (hζ : ζ≠0)
    (a b d : ℕ) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hab : Nat.Coprime a b) (hper : ζ ^ (d*a*b)=1)
    (C A : ℝ) (u : ℂ) (D : Finset ℂ)
    (H : ∀ i<d*a, ∀ j<d*b, phaseTrace C A u (ζ^((b:ℤ)*i-(a:ℤ)*j))∈D) :
    letI := Classical.decEq ℂ
    (powerOrbit ζ (d*a*b)).image (phaseTrace C A u)⊆D := by
  classical
  intro x hx
  obtain ⟨t,ht,htx⟩ := Finset.mem_image.mp hx
  obtain ⟨k,hk,hkt⟩ := Finset.mem_image.mp ht
  obtain ⟨i,hi,j,hj,h⟩ := difference_exponent_ranges ζ hζ a b d ha hb hd hab hper k
  rw [←htx,←hkt,←h]
  exact H i hi j hj

#print axioms cross_orbit_realized
end OSP.Erdos660
