import Potential
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM
def index (i : ℕ) : ℝ := (i:ℝ)+1
def Z : ℝ := (Real.exp 1-1)⁻¹
def mu (i : ℕ) : ℝ := Real.exp (-index i)/Z
def rate (a : ℝ) (i : ℕ) : ℝ := (Real.log (index i+Real.exp 1))^a
def lam (a : ℝ) (i : ℕ) : ℝ := index i*rate a i
def absMass (g : ℕ → ℝ) : ℝ := ∑' i, |g i|
def sqMass (g : ℕ → ℝ) (i : ℕ) : ℝ := (g i)^2/mu i
def squareNorm (g : ℕ → ℝ) : ℝ := ∑' i, sqMass g i
def energyTerm (a : ℝ) (g : ℕ → ℝ) (i : ℕ) : ℝ := lam a i*sqMass g i
def atomicEnergy (a : ℝ) (g : ℕ → ℝ) : ℝ := ∑' i, energyTerm a g i
def atomicAction (a t : ℝ) (g : ℕ → ℝ) (i : ℕ) : ℝ := Real.exp (-t*lam a i)*g i
def atom (k : ℕ) (u : ℝ) (i : ℕ) : ℝ := if i=k then u else 0
def atomicDomain (a : ℝ) (g : ℕ → ℝ) : Prop :=
  Summable (fun i => |g i|) ∧ Summable (sqMass g) ∧ Summable (energyTerm a g)

def NashOrder (a x : ℝ) : ℝ := x*Real.log x*(Real.log (Real.log x))^a
def exponentialNash (a r : ℝ) : ℝ := Real.exp r*r*(Real.log r)^a

theorem Nash_exp (a r : ℝ) : NashOrder a (Real.exp r)=exponentialNash a r := by
  simp [NashOrder,exponentialNash,Real.log_exp]

theorem index_pos (i : ℕ) : 0 < index i := by unfold index; positivity
theorem Z_pos : 0<Z := by unfold Z; have := Real.exp_pos 1; have := Real.one_lt_exp_iff.2 (by norm_num : (0:ℝ)<1); positivity
theorem mu_pos (i : ℕ) : 0<mu i := div_pos (Real.exp_pos _) Z_pos
theorem log_index_pos (i : ℕ) : 0<Real.log (index i+Real.exp 1) := by
  apply Real.log_pos
  have hh : 1<Real.exp 1 := Real.one_lt_exp_iff.2 (by norm_num)
  linarith [index_pos i]
theorem rate_pos (a : ℝ) (i : ℕ) : 0<rate a i := Real.rpow_pos_of_pos (log_index_pos i) _
theorem lam_pos (a : ℝ) (i : ℕ) : 0<lam a i := mul_pos (index_pos i) (rate_pos a i)
theorem rate_mono {a : ℝ} (ha : 0≤a) : Monotone (rate a) := by
  intro i j hij
  unfold rate
  apply Real.rpow_le_rpow (le_of_lt (log_index_pos i)) _ ha
  apply Real.log_le_log (by linarith [index_pos i, Real.exp_pos 1])
  unfold index
  have h : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
  linarith
theorem lam_mono {a : ℝ} (ha : 0≤a) : Monotone (lam a) := by
  intro i j hij
  unfold lam
  apply mul_le_mul _ (rate_mono ha hij) (le_of_lt (rate_pos a i)) (le_of_lt (index_pos j))
  unfold index
  have h : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
  linarith

theorem sqMass_nonneg (g : ℕ → ℝ) (i : ℕ) : 0≤sqMass g i :=
  div_nonneg (sq_nonneg _) (le_of_lt (mu_pos i))
theorem energyTerm_nonneg (a : ℝ) (g : ℕ → ℝ) (i : ℕ) : 0≤energyTerm a g i :=
  mul_nonneg (le_of_lt (lam_pos a i)) (sqMass_nonneg g i)
theorem abs_le_total (g : ℕ → ℝ) (hs : Summable (fun i => |g i|)) (i : ℕ) :
    |g i|≤absMass g := by
  simpa [absMass] using hs.sum_le_tsum {i} (fun j _ => abs_nonneg (g j))

theorem inv_mu (i : ℕ) : 1/mu i=Z*Real.exp (index i) := by
  unfold mu
  rw [div_div_eq_mul_div,div_eq_mul_inv,←Real.exp_neg,neg_neg]
  simp

theorem atomic_split (a : ℝ) (ha : 0≤a) (g : ℕ → ℝ) (hg : atomicDomain a g)
    (h1 : absMass g≤1) (m : ℕ) :
    squareNorm g≤Z*Real.exp (index m)+atomicEnergy a g/lam a m := by
  have hpt : ∀ i, sqMass g i ≤ (Z*Real.exp (index m))*|g i|+(lam a m)⁻¹*energyTerm a g i := by
    intro i
    have hab := (abs_le_total g hg.1 i).trans h1
    have hab0 : 0≤|g i| := abs_nonneg _
    by_cases hi : i≤m
    · have hq : (g i)^2≤|g i| := by
        have hsq := sq_abs (g i)
        nlinarith [mul_nonneg hab0 (show 0≤1-|g i| by linarith)]
      have hm : 1/mu i≤Z*Real.exp (index m) := by
        rw [inv_mu]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt Z_pos)
        apply Real.exp_le_exp.mpr
        unfold index
        have h : (i:ℝ)≤(m:ℝ) := by exact_mod_cast hi
        linarith
      have hh : sqMass g i≤(Z*Real.exp (index m))*|g i| := by
        unfold sqMass
        rw [div_eq_mul_inv]
        have hh' : (mu i)⁻¹ ≤ Z*Real.exp (index m) := by simpa [one_div] using hm
        have := mul_le_mul hq hh' (inv_nonneg.mpr (le_of_lt (mu_pos i))) (abs_nonneg _)
        nlinarith only [this]
      have hp : 0≤(lam a m)⁻¹*energyTerm a g i := mul_nonneg (inv_nonneg.mpr (le_of_lt (lam_pos a m))) (energyTerm_nonneg _ _ _)
      linarith
    · have hla : lam a m≤lam a i := lam_mono ha (le_of_lt (lt_of_not_ge hi))
      have hc : sqMass g i≤(lam a m)⁻¹*energyTerm a g i := by
        apply (mul_le_mul_iff_right₀ (lam_pos a m)).1
        rw [energyTerm]
        have he : lam a m*((lam a m)⁻¹*(lam a i*sqMass g i))=lam a i*sqMass g i := by field_simp [(lam_pos a m).ne']
        rw [he]
        exact mul_le_mul_of_nonneg_right hla (sqMass_nonneg g i)
      have hp : 0≤(Z*Real.exp (index m))*|g i| := mul_nonneg (mul_nonneg (le_of_lt Z_pos) (Real.exp_nonneg _)) (abs_nonneg _)
      linarith
  have hs := hg.2.1.tsum_le_tsum hpt ((hg.1.mul_left _).add (hg.2.2.mul_left _))
  rw [Summable.tsum_add (hg.1.mul_left _) (hg.2.2.mul_left _),tsum_mul_left,tsum_mul_left] at hs
  unfold squareNorm atomicEnergy absMass at *
  have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt Z_pos) (Real.exp_nonneg (index m)))
  rw [mul_one] at hm
  rw [div_eq_mul_inv]
  nlinarith only [hs,hm]

theorem atom_abs (k : ℕ) (u : ℝ) : absMass (atom k u)=|u| := by
  unfold absMass
  rw [tsum_eq_single k (fun i hi => by simp [atom,hi])]
  simp [atom]
theorem atom_square (k : ℕ) (u : ℝ) : squareNorm (atom k u)=u^2/mu k := by
  unfold squareNorm
  rw [tsum_eq_single k (fun i hi => by simp [sqMass,atom,hi])]
  simp [sqMass,atom]
theorem atom_energy (a : ℝ) (k : ℕ) (u : ℝ) : atomicEnergy a (atom k u)=lam a k*(u^2/mu k) := by
  unfold atomicEnergy
  rw [tsum_eq_single k (fun i hi => by simp [energyTerm,sqMass,atom,hi])]
  simp [energyTerm,sqMass,atom]
theorem atom_domain (a : ℝ) (k : ℕ) (u : ℝ) : atomicDomain a (atom k u) := by
  refine ⟨?_,?_,?_⟩ <;> apply summable_of_ne_finset_zero (s := {k}) <;> intro i hi <;>
    simp_all [atom,sqMass,energyTerm]
theorem atom_test (a x : ℝ) (hx : 0≤x) (k : ℕ) (hk : x*mu k≤1) :
    ∃ g, atomicDomain a g ∧ absMass g≤1 ∧ squareNorm g=x ∧ atomicEnergy a g=x*lam a k := by
  let u := Real.sqrt (x*mu k)
  have hu : u^2=x*mu k := Real.sq_sqrt (mul_nonneg hx (le_of_lt (mu_pos k)))
  have hu0 : 0≤u := Real.sqrt_nonneg _
  have hu1 : u≤1 := by nlinarith
  have he : u^2/mu k=x := by rw [hu]; field_simp [(mu_pos k).ne']
  refine ⟨atom k u,atom_domain _ _ _,?_,?_,?_⟩
  · rw [atom_abs,abs_of_nonneg hu0]; exact hu1
  · rw [atom_square,he]
  · rw [atom_energy,he,mul_comm]

def atomicNash (a x : ℝ) : ℝ := sInf {e | ∃ g, atomicDomain a g ∧ absMass g≤1 ∧ squareNorm g=x ∧ atomicEnergy a g=e}
end BM

