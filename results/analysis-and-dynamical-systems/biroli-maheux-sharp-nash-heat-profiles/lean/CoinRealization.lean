import FormModel
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
def cylFun {m : ℕ} (F : Bits m→ℝ) (ω : Omega) : ℝ := F (prefixBits m ω)

-- Classical countable independent two-state refresh semigroup with a
-- Walsh/cylinder form core (the rates are arbitrary strictly positive).
-- Its actual form and finite-dimensional matrix action, not an optimal
-- profile or analytical bound, are the known construction data.
structure CoinRealization (a : ℝ) (K : CoinFacts) where
  M : FormModel Omega
  same_measure : M.μ=K.μ
  conservative : ModelConservative M
  domain : ∀ f, M.D f ↔ L2OK K.μ f ∧ Summable (fun i => rate a i*varP K.μ f i)
  energy : ∀ f, M.D f → M.E f=energyP K.μ a f
  cyl_action : ∀ t≥0, ∀ m (F : Bits m→ℝ),
    M.T t (cylFun F) =ᵐ[K.μ] cylFun (cubeAction a t (fun b => cubeW m*F b))
  -- simultaneous L¹/L² cylinder-core approximation; output squared norm
  -- convergence is the immediate continuity consequence of L² contraction.
  approximation : ∀ t≥0, ∀ f, L2OK K.μ f → L1OK K.μ f →
    ∃ F : (m : ℕ) → Bits m → ℝ,
      Tendsto (fun m => L1N K.μ (cylFun (F m))) atTop (𝓝 (L1N K.μ f)) ∧
      Tendsto (fun m => L2Sq K.μ (M.T t (cylFun (F m)))) atTop (𝓝 (L2Sq K.μ (M.T t f)))

theorem coin_model_nash {a : ℝ} {K : CoinFacts} (B : CoinRealization a K) :
    modelNash B.M=productNash K.μ a := by
  funext x
  unfold modelNash productNash
  congr 1
  ext e
  constructor
  · rintro ⟨f,hd,h1,hb,hx,he⟩
    obtain ⟨h2,hE⟩ := (B.domain f).1 hd
    rw [B.same_measure] at h1 hb hx
    exact ⟨f,⟨h2.1,h1.2,h2.2,hE⟩,hb,hx,(B.energy f hd) ▸ he⟩
  · rintro ⟨f,⟨hm,h1,h2,hE⟩,hb,hx,he⟩
    have hd := (B.domain f).2 ⟨⟨hm,h2⟩,hE⟩
    exact ⟨f,hd,by rw [B.same_measure]; exact ⟨hm,h1⟩,by rw [B.same_measure]; exact hb,
      by rw [B.same_measure]; exact hx,by rw [B.energy f hd]; exact he⟩

theorem cube_action_bound_scaled {m : ℕ} (a t : ℝ) (g : Bits m→ℝ) :
    cubeNormSq (cubeAction a t g)≤(cubeNorm1 g)^2*cubeMoment a t m := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Bits m))) (fun b _ => cube_kernel_bound a t g b)
  unfold cubeNormSq
  refine (mul_le_mul_of_nonneg_left hs (cubeW_pos m).le).trans ?_
  rw [←Finset.mul_sum]
  -- distribute the (L^1) mass and interchange the two finite sums.
  have he : cubeW m*(cubeNorm1 g*∑ b : Bits m, ∑ c : Bits m, |g c| *(kernel a t b c)^2)
      =(cubeNorm1 g)*(cubeW m*∑ c : Bits m, ∑ b : Bits m, |g c| *(kernel a t b c)^2) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits m))) (t := (Finset.univ : Finset (Bits m)))]
    ring
  -- mul_sum direction already factored mass on left
  rw [he,Finset.mul_sum]
  have hsum : (∑ c : Bits m, cubeW m*∑ b : Bits m, |g c| *(kernel a t b c)^2)
      =∑ c : Bits m, |g c| *cubeMoment a t m := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [←Finset.mul_sum]
    have he := cube_column a t c
    unfold cubeNormSq at he
    linear_combination |g c| *he
  rw [hsum,←Finset.sum_mul]
  change cubeNorm1 g*(cubeNorm1 g*cubeMoment a t m)≤_
  ring_nf
  exact le_rfl

theorem cyl_meas (K : CoinFacts) {m : ℕ} (F : Bits m→ℝ) :
    Measurable (cylFun F) := (measurable_of_finite F).comp (K.prefix_meas m)
theorem cyl_L1 (K : CoinFacts) {m : ℕ} (F : Bits m→ℝ) :
    L1OK K.μ (cylFun F) := ⟨cyl_meas K F,(K.cylinder m (fun b => |F b|)).1⟩
theorem cyl_L2 (K : CoinFacts) {m : ℕ} (F : Bits m→ℝ) :
    L2OK K.μ (cylFun F) := ⟨cyl_meas K F,(K.cylinder m (fun b => (F b)^2)).1⟩

theorem cyl_norm1 (K : CoinFacts) {m : ℕ} (F : Bits m→ℝ) :
    L1N K.μ (cylFun F)=cubeNorm1 (fun b => cubeW m*F b) := by
  unfold L1N cubeNorm1 cylFun
  rw [(K.cylinder m (fun b => |F b|)).2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [abs_mul,abs_of_nonneg (cubeW_pos m).le]

theorem cyl_action_norm {a : ℝ} {K : CoinFacts} (B : CoinRealization a K) {m : ℕ}
    (F : Bits m→ℝ) (t : ℝ) (ht : 0≤t) :
    L2Sq K.μ (B.M.T t (cylFun F))=
      cubeNormSq (cubeAction a t (fun b => cubeW m*F b)) := by
  unfold L2Sq
  have h : (fun ω => (B.M.T t (cylFun F) ω)^2)=ᵐ[K.μ]
      (fun ω => (cylFun (cubeAction a t (fun b => cubeW m*F b)) ω)^2) := by
    filter_upwards [B.cyl_action t ht m F] with ω hω
    rw [hω]
  rw [integral_congr_ae h]
  exact (K.cylinder m (fun b => (cubeAction a t (fun b => cubeW m*F b) b)^2)).2

theorem coin_model_heat {a : ℝ} {K : CoinFacts} (B : CoinRealization a K) (t : ℝ)
    (ht : 0≤t) (hs : Summable (term a t)) :
    BddAbove (modelHeatSet B.M t) ∧ modelHeat B.M t=prodHeat a t := by
  let L : ℝ := sSup (Set.range (cubeMoment a t))
  have hbound : BddAbove (Set.range (cubeMoment a t)) := by
    refine ⟨Real.exp (∑' i, Real.log (1+term a t i)),?_⟩
    rintro _ ⟨m,rfl⟩
    apply (Real.log_le_iff_le_exp (cubeMoment_pos a t m)).1
    rw [cube_log_moment]
    exact (log_term_summable a t ht hs).sum_le_tsum _ (fun i _ => Real.log_nonneg (by linarith [(term_range a t ht i).1]))
  have hL : 0<L := (cubeMoment_pos a t 0).trans_le (le_csSup hbound ⟨0,rfl⟩)
  have hevery : ∀ z∈modelHeatSet B.M t,z≤Real.sqrt L := by
    rintro z ⟨f,h2,h1,hb,rfl⟩
    rw [B.same_measure] at h2 h1 hb ⊢
    obtain ⟨F,hF1,hF2⟩ := B.approximation t ht f h2 h1
    have hpt : ∀ m, L2Sq K.μ (B.M.T t (cylFun (F m)))≤(L1N K.μ (cylFun (F m)))^2*L := by
      intro m
      rw [cyl_action_norm B (F m) t ht,cyl_norm1 K (F m)]
      exact (cube_action_bound_scaled a t _).trans (mul_le_mul_of_nonneg_left (le_csSup hbound ⟨m,rfl⟩) (sq_nonneg _))
    have hlim := (hF1.pow 2).mul_const L
    have hh := le_of_tendsto_of_tendsto' hF2 hlim hpt
    have hn : 0≤L1N K.μ f := integral_nonneg (fun _ => abs_nonneg _)
    have hsq : (L1N K.μ f)^2≤1 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hsq hL.le
    rw [one_mul] at h
    exact Real.sqrt_le_sqrt (hh.trans h)
  have hbb : BddAbove (modelHeatSet B.M t) := ⟨_,hevery⟩
  have htest : ∀ m, Real.sqrt (cubeMoment a t m)∈modelHeatSet B.M t := by
    intro m
    let c : Bits m := fun _ => false
    let F : Bits m→ℝ := fun b => cubeAtom c b/cubeW m
    have hmass : (fun b => cubeW m*F b)=cubeAtom c := by
      funext b
      unfold F
      field_simp [(cubeW_pos m).ne']
    refine ⟨cylFun F,by rw [B.same_measure]; exact cyl_L2 K F,by rw [B.same_measure]; exact cyl_L1 K F,?_,?_⟩
    · rw [B.same_measure,cyl_norm1,hmass,cubeAtom_norm1]
    · rw [B.same_measure,cyl_action_norm B F t ht,hmass,cubeAtom_action,cube_column]
  let H := modelHeat B.M t
  have hH : 0<H := (Real.sqrt_pos.2 (cubeMoment_pos a t 0)).trans_le (le_csSup hbb (htest 0))
  have hbelow : L≤H^2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    have h := le_csSup hbb (htest m)
    change Real.sqrt (cubeMoment a t m)≤H at h
    have hh : (Real.sqrt (cubeMoment a t m))^2≤H^2 := by
      have hh0 := Real.sqrt_nonneg (cubeMoment a t m)
      nlinarith [mul_nonneg (show 0≤H-Real.sqrt (cubeMoment a t m) by linarith) (show 0≤H+Real.sqrt (cubeMoment a t m) by linarith)]
    rwa [Real.sq_sqrt (cubeMoment_pos _ _ _).le] at hh
  have hle : Real.sqrt L≤H := by
    have hh := Real.sqrt_le_sqrt hbelow
    rwa [Real.sqrt_sq hH.le] at hh
  have hge : H≤Real.sqrt L := csSup_le ⟨_,htest 0⟩ hevery
  refine ⟨hbb,?_⟩
  change H=_
  rw [le_antisymm hge hle,product_heat_exact a t ht hs]

end BM

