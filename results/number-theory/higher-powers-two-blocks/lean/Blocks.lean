import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped BigOperators
namespace HB

def block (k x : ℕ) : ℕ := ∏ i∈Finset.range k, (x+i)
def fall (k U : ℕ) : ℕ := ∏ i∈Finset.range k, (U-i)
def Pstart (k l x y : ℕ) : ℕ := block k x * block l y
def P (k l U V : ℕ) : ℕ := fall k U * fall l V
def rad (N : ℕ) : ℕ := ∏ p∈N.primeFactors,p
def Good (k l U V : ℕ) : Prop := k≤U ∧ l≤V ∧ (U+l≤V ∨ V+k≤U)
def GoodStart (k l x y : ℕ) : Prop := 0<x ∧ 0<y ∧ (x+k≤y ∨ y+l≤x)
def Tower (N : ℕ) : Prop := ∀ p∈N.primeFactors,3≤N.factorization p
def L (N : ℕ) : ℝ := Real.log (N:ℝ)

theorem fall_eq_block {k x : ℕ} (hk : 0<k) (hx : 0<x) :
    fall k (x+k-1)=block k x := by
  unfold fall block
  rw [← Finset.prod_range_reflect (fun i=>x+i) k]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  omega

theorem end_good {k l x y : ℕ} (hk : 0<k) (hl : 0<l) (h : GoodStart k l x y) :
    Good k l (x+k-1) (y+l-1) := by
  obtain ⟨hx,hy,hsep⟩ := h
  rcases hsep with hsep|hsep
  · exact ⟨by omega,by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,by omega,Or.inr (by omega)⟩

theorem P_end {k l x y : ℕ} (hk : 0<k) (hl : 0<l) (h : GoodStart k l x y) :
    P k l (x+k-1) (y+l-1)=Pstart k l x y := by
  unfold P Pstart
  rw [fall_eq_block hk h.1,fall_eq_block hl h.2.1]

theorem fall_pos {k U : ℕ} (h : k≤U) : 0<fall k U := by
  unfold fall
  apply Finset.prod_pos
  intro i hi; simp only [Finset.mem_range] at hi
  omega

theorem fall_ge {k U : ℕ} (hk : 0<k) (h : k≤U) : U≤fall k U := by
  unfold fall
  have hh : ∀ i∈Finset.range k,1≤U-i := by
    intro i hi; simp only [Finset.mem_range] at hi; omega
  simpa only [Nat.sub_zero] using Finset.single_le_prod' hh (show 0∈Finset.range k from Finset.mem_range.mpr hk)

theorem fall_le_pow (k U : ℕ) : fall k U≤U^k := by
  unfold fall
  simpa only [Finset.card_range] using Finset.prod_le_pow_card (Finset.range k) (fun i=>U-i) U (fun i _=>Nat.sub_le U i)

theorem fall_lower_pow {k U : ℕ} (hk : 0<k) (h : k≤U) :
    ((U:ℝ)/(k:ℝ))^k ≤ (fall k U:ℝ) := by
  unfold fall
  rw [Nat.cast_prod]
  rw [← show (∏ i∈Finset.range k, ((U:ℝ)/(k:ℝ))) = ((U:ℝ)/(k:ℝ))^k by rw [Finset.prod_const,Finset.card_range]]
  apply Finset.prod_le_prod
  · intro i hi; positivity
  · intro i hi
    have hh : i<k := Finset.mem_range.mp hi
    have hUi : i≤U := hh.le.trans h
    rw [Nat.cast_sub hUi,div_le_iff₀ (by exact_mod_cast hk)]
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    have hU' : (k:ℝ)≤U := by exact_mod_cast h
    have hi' : (i:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show i+1≤k by omega)
    nlinarith [mul_nonneg (by linarith : 0≤(k:ℝ)-1) (by linarith : 0≤(U:ℝ)-k)]

theorem P_pos {k l U V : ℕ} (h : Good k l U V) : 0<P k l U V :=
  Nat.mul_pos (fall_pos h.1) (fall_pos h.2.1)

theorem P_ge_left {k l U V : ℕ} (hk : 0<k) (h : Good k l U V) : U≤P k l U V :=
  (fall_ge hk h.1).trans (Nat.le_mul_of_pos_right _ (fall_pos h.2.1))

theorem P_ge_right {k l U V : ℕ} (hl : 0<l) (h : Good k l U V) : V≤P k l U V := by
  unfold P
  exact (fall_ge hl h.2.1).trans (Nat.le_mul_of_pos_left _ (fall_pos h.1))

theorem P_gt_one {k l U V : ℕ} (hk : 3≤k) (h : Good k l U V) : 1<P k l U V :=
  lt_of_lt_of_le (by have hh:=h.1; omega : 1<U) (P_ge_left (by omega : 0<k) h)

theorem L_pos {N : ℕ} (h : 1<N) : 0<L N := Real.log_pos (by exact_mod_cast h)
theorem L_nonneg {N : ℕ} (h : 0<N) : 0≤L N := Real.log_nonneg (by exact_mod_cast h)

theorem log_fall_upper {k U : ℕ} (hk : 0<k) (h : k≤U) : L (fall k U)≤(k:ℝ)*L U := by
  unfold L
  have hp : (0:ℝ)<U := by exact_mod_cast (hk.trans_le h)
  calc Real.log (fall k U:ℝ) ≤ Real.log ((U:ℝ)^k) :=
    Real.log_le_log (by exact_mod_cast (fall_pos h)) (by exact_mod_cast (fall_le_pow k U))
    _ = _ := Real.log_pow _ _

theorem log_P_upper {k l U V : ℕ} (hk : 0<k) (hl : 0<l) (h : Good k l U V) :
    L (P k l U V)≤(k:ℝ)*L U+(l:ℝ)*L V := by
  unfold P L
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (fall_pos h.1).ne') (by exact_mod_cast (fall_pos h.2.1).ne')]
  exact add_le_add (log_fall_upper hk h.1) (log_fall_upper hl h.2.1)

theorem log_fall_lower {k U : ℕ} (hk : 0<k) (h : k≤U) :
    (k:ℝ)*L U-(k:ℝ)*L k≤L (fall k U) := by
  have hp : (0:ℝ)<U := by exact_mod_cast (hk.trans_le h)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hh := Real.log_le_log (pow_pos (div_pos hp hk') k) (fall_lower_pow hk h)
  rw [Real.log_pow,Real.log_div hp.ne' hk'.ne',mul_sub] at hh
  exact hh

theorem log_P_lower {k l U V : ℕ} (hk : 0<k) (hl : 0<l) (h : Good k l U V) :
    (k:ℝ)*L U+(l:ℝ)*L V-((k:ℝ)*L k+(l:ℝ)*L l)≤L (P k l U V) := by
  have hs := add_le_add (log_fall_lower hk h.1) (log_fall_lower hl h.2.1)
  unfold P L at *
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (fall_pos h.1).ne') (by exact_mod_cast (fall_pos h.2.1).ne')]
  linarith

theorem rad_pos (N : ℕ) : 0<rad N := by
  unfold rad
  exact Finset.prod_pos (fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos)

theorem cube_full_bound {N : ℕ} (hN : 0<N) (h : Tower N) : rad N^3≤N := by
  rw [rad,← Finset.prod_pow]
  conv_rhs=>rw [Nat.prod_primeFactors_pow_factorization hN.ne']
  apply Finset.prod_le_prod'
  intro p hp
  exact pow_le_pow_right₀ (Nat.prime_of_mem_primeFactors hp).one_lt.le (h p hp)

theorem tower_pow {z e : ℕ} (hz : 1<z) (he : 3≤e) : Tower (z^e) := by
  intro p hp
  rw [Nat.primeFactors_pow z (by omega : e≠0)] at hp
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega : z≠0) (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  exact he.trans (Nat.le_mul_of_pos_right _ h)

theorem log_cube_bound {N : ℕ} (hN : 0<N) (h : Tower N) : 3*L (rad N)≤L N := by
  have hh := Real.log_le_log (pow_pos (by exact_mod_cast rad_pos N : (0:ℝ)<rad N) 3)
    (by exact_mod_cast cube_full_bound hN h : (rad N:ℝ)^3≤(N:ℝ))
  rw [Real.log_pow] at hh
  exact hh

def Growth (k l : ℕ) : Prop :=
  ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ U V : ℕ, Good k l U V → N≤P k l U V →
    (1/3+η)*L (P k l U V)<L (rad (P k l U V))

def GrowthStart (k l : ℕ) : Prop :=
  ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ x y : ℕ, GoodStart k l x y → N≤Pstart k l x y →
    (Pstart k l x y:ℝ)^(1/3+η)<(rad (Pstart k l x y):ℝ)

theorem growth_start {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (h : Growth k l) : GrowthStart k l := by
  obtain ⟨η,hη,N,hN⟩ := h
  refine ⟨η,hη,N,fun x y hxy hP=>?_⟩
  let U:=x+k-1
  let V:=y+l-1
  have hg := end_good (by omega : 0<k) (by omega : 0<l) hxy
  have hP' : P k l U V=Pstart k l x y := P_end (by omega) (by omega) hxy
  have hh := hN U V hg (by rwa [hP'])
  rw [hP'] at hh
  have hp : (0:ℝ)<Pstart k l x y := by rw [←hP']; exact_mod_cast P_pos hg
  have hr : (0:ℝ)<rad (Pstart k l x y) := by exact_mod_cast rad_pos _
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hp _) hr).mp
  rw [Real.log_rpow hp]
  exact hh

theorem bounded_starts {k l N : ℕ} (hk : 0<k) (hl : 0<l) :
    {u : ℕ×ℕ | GoodStart k l u.1 u.2 ∧ Pstart k l u.1 u.2≤N}.Finite := by
  refine ((Set.finite_le_nat N).prod (Set.finite_le_nat N)).subset ?_
  rintro ⟨x,y⟩ ⟨hxy,hP⟩
  have hg := end_good hk hl hxy
  have hh := P_end hk hl hxy
  have hx := (P_ge_left hk hg).trans (hh.le.trans hP)
  have hy := (P_ge_right hl hg).trans (hh.le.trans hP)
  change x≤N ∧ y≤N
  change x+k-1≤N at hx
  change y+l-1≤N at hy
  exact ⟨by omega,by omega⟩

theorem finite_tower {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (g : Growth k l) :
    {u : ℕ×ℕ | GoodStart k l u.1 u.2 ∧ Tower (Pstart k l u.1 u.2)}.Finite := by
  obtain ⟨η,hη,N,hN⟩ := g
  refine (bounded_starts (k:=k) (l:=l) (N:=N) (by omega) (by omega)).subset ?_
  rintro ⟨x,y⟩ ⟨hxy,hpow⟩
  refine ⟨hxy,?_⟩
  by_contra! h
  let U:=x+k-1; let V:=y+l-1
  have hg := end_good (by omega : 0<k) (by omega : 0<l) hxy
  have heq : P k l U V=Pstart k l x y := P_end (by omega) (by omega) hxy
  have hpos := P_pos hg
  have h1 := P_gt_one hk hg
  have hh := hN U V hg (by rw [heq]; exact h.le : N≤P k l U V)
  have hlog := L_pos h1
  have hlograd := log_cube_bound hpos (by rwa [heq] : Tower (P k l U V))
  nlinarith [mul_pos hη hlog]

theorem finite_powers {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (g : Growth k l) :
    {u : ℕ×ℕ | GoodStart k l u.1 u.2 ∧ ∃ z e : ℕ, 1<z ∧ 3≤e ∧ Pstart k l u.1 u.2=z^e}.Finite := by
  refine (finite_tower hk hl g).subset ?_
  rintro ⟨x,y⟩ ⟨hxy,z,e,hz,he,hpow⟩
  exact ⟨hxy,hpow.symm ▸ tower_pow hz he⟩
end HB
