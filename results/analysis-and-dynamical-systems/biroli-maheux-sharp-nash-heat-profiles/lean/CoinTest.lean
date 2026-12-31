import CoinProduct
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
def allFalse (m : ℕ) : Bits m := fun _ => false
def testP (m : ℕ) (u : ℝ) (ω : Omega) : ℝ := cubeAtom (allFalse m) (prefixBits m ω)*u
theorem testP_meas (K : CoinFacts) (m : ℕ) (u : ℝ) : Measurable (testP m u) :=
  (measurable_of_finite (fun b : Bits m => cubeAtom (allFalse m) b*u)).comp (K.prefix_meas m)
theorem testP_norm1 (K : CoinFacts) (m : ℕ) (u : ℝ) :
    Integrable (fun ω => |testP m u ω|) K.μ ∧ norm1P K.μ (testP m u)=cubeW m*|u| := by
  obtain ⟨hi,he⟩ := K.cylinder m (fun b => |cubeAtom (allFalse m) b*u|)
  refine ⟨hi,?_⟩
  unfold norm1P
  rw [show (fun ω => |testP m u ω|) = (fun ω => |cubeAtom (allFalse m) (prefixBits m ω)*u|) by rfl,he]
  congr 1
  rw [Finset.sum_eq_single (allFalse m)]
  · simp [cubeAtom]
  · intro b hb hne; simp [cubeAtom,hne]
  · simp
theorem testP_normSq (K : CoinFacts) (m : ℕ) (u : ℝ) :
    Integrable (fun ω => (testP m u ω)^2) K.μ ∧ normSqP K.μ (testP m u)=cubeW m*u^2 := by
  obtain ⟨hi,he⟩ := K.cylinder m (fun b => (cubeAtom (allFalse m) b*u)^2)
  refine ⟨hi,?_⟩
  unfold normSqP
  rw [show (fun ω => (testP m u ω)^2) = (fun ω => (cubeAtom (allFalse m) (prefixBits m ω)*u)^2) by rfl,he]
  congr 1
  rw [Finset.sum_eq_single (allFalse m)]
  · simp [cubeAtom]
  · intro b hb hne; simp [cubeAtom,hne]
  · simp

theorem testP_disjoint {m i : ℕ} (hi : i < m) (u : ℝ) (ω : Omega) :
    testP m u ω * testP m u (flip i ω)=0 := by
  by_cases h : prefixBits m ω=allFalse m
  · have hh : ω i=false := congrFun h (⟨i,hi⟩ : Fin m)
    have hne : prefixBits m (flip i ω)≠allFalse m := by
      intro he
      have hh' := congrFun he (⟨i,hi⟩ : Fin m)
      change flip i ω i=false at hh'
      simp [flip,hh] at hh'
    simp [testP,cubeAtom,h,hne]
  · simp [testP,cubeAtom,h]

theorem testP_same {m i : ℕ} (hi : m ≤ i) (u : ℝ) (ω : Omega) :
    testP m u (flip i ω)=testP m u ω := by
  have hh : prefixBits m (flip i ω)=prefixBits m ω := by
    funext j
    have hne : (j:ℕ)≠i := ne_of_lt (j.isLt.trans_le hi)
    simp [prefixBits,flip,hne]
  simp [testP,hh]

theorem testP_var (K : CoinFacts) (m i : ℕ) (u : ℝ) :
    varP K.μ (testP m u) i=if i < m then normSqP K.μ (testP m u)/2 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi]
    have he : fiberVar i (testP m u)=fun ω => ((testP m u ω)^2+(testP m u (flip i ω))^2)/4 := by
      funext ω
      unfold fiberVar varBit
      nlinarith only [testP_disjoint hi u ω]
    unfold varP
    rw [he,integral_div]
    obtain ⟨hif,hef⟩ := K.flip_integral i (fun ω => (testP m u ω)^2) (testP_normSq K m u).1
    rw [integral_add (testP_normSq K m u).1 hif,hef]
    unfold normSqP
    ring
  · rw [if_neg hi]
    have he : fiberVar i (testP m u)=fun _ => 0 := by
      funext ω
      unfold fiberVar varBit
      rw [testP_same (le_of_not_gt hi)]
      ring
    simp [varP,he]

theorem testP_domain (K : CoinFacts) (a : ℝ) (m : ℕ) (u : ℝ) :
    productDomain K.μ a (testP m u) := by
  refine ⟨testP_meas K m u,(testP_norm1 K m u).1,(testP_normSq K m u).1,?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range m)
  intro i hi
  rw [testP_var,if_neg (by simpa using hi),mul_zero]

theorem testP_energy (K : CoinFacts) (a : ℝ) (m : ℕ) (u : ℝ) :
    energyP K.μ a (testP m u)=(normSqP K.μ (testP m u)/2)*∑ i∈Finset.range m, rate a i := by
  unfold energyP
  rw [tsum_eq_sum (s := Finset.range m) (fun i hi => by rw [testP_var,if_neg (by simpa using hi),mul_zero])]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [testP_var,if_pos (Finset.mem_range.mp hi)]
  ring

theorem product_test (K : CoinFacts) (a x : ℝ) (hx : 0≤x) (m : ℕ) (hm : x*cubeW m≤1) :
    ∃ f, productDomain K.μ a f ∧ norm1P K.μ f≤1 ∧ normSqP K.μ f=x ∧
      energyP K.μ a f=x/2*∑ i∈Finset.range m, rate a i := by
  let u := Real.sqrt (x/cubeW m)
  have hu0 : 0≤u := Real.sqrt_nonneg _
  have hu : u^2=x/cubeW m := Real.sq_sqrt (div_nonneg hx (cubeW_pos m).le)
  have hnorm : cubeW m*u^2=x := by rw [hu]; field_simp [(cubeW_pos m).ne']
  have hmass : cubeW m*u≤1 := by
    have hsq : (cubeW m*u)^2=x*cubeW m := by rw [mul_pow,hu]; field_simp [(cubeW_pos m).ne']
    have hpos : 0≤cubeW m*u := mul_nonneg (cubeW_pos m).le hu0
    nlinarith
  refine ⟨testP m u,testP_domain K a m u,?_,?_,?_⟩
  · rw [(testP_norm1 K m u).2,abs_of_nonneg hu0]; exact hmass
  · rw [(testP_normSq K m u).2,hnorm]
  · rw [testP_energy,(testP_normSq K m u).2,hnorm]
end BM

