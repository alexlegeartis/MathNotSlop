import SumModels
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
theorem Nash_compare_halves (a b r y : ℝ) (ha : 0<a) (hab : a≤b) (hr : 4≤r)
    (hre : 2*Real.exp 1≤r) (hy : Real.exp r/2≤y) :
    exponentialNash a r/(4*(2:ℝ)^a)≤NashOrder b y := by
  have hy0 : 0<y := (by positivity : 0<Real.exp r/2).trans_le hy
  have hlog := Real.log_le_log (by positivity : 0<Real.exp r/2) hy
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp] at hlog
  have h2 : Real.log 2≤1 := log2_le_one
  have hly : r/2≤Real.log y := by linarith
  have hlpos : 0<Real.log y := by linarith
  have hll : Real.log (r/2)≤Real.log (Real.log y) := Real.log_le_log (by linarith) hly
  have hllr : Real.log r/2≤Real.log (Real.log y) := by
    have hh : r≤(r/2)^2 := by nlinarith [mul_nonneg (show 0≤r by linarith) (show 0≤r-4 by linarith)]
    have hh' := Real.log_le_log (by linarith : 0<r) hh
    rw [Real.log_pow] at hh'
    norm_num at hh'
    linarith
  have hll1 : 1≤Real.log (Real.log y) := (Real.le_log_iff_exp_le hlpos).2 (by linarith)
  have hlo : (Real.log r)^a/(2:ℝ)^a≤(Real.log (Real.log y))^a := by
    rw [←Real.div_rpow (Real.log_nonneg (by linarith)) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity [Real.log_nonneg (by linarith : 1≤r)]) hllr ha.le
  have hhi : (Real.log (Real.log y))^a≤(Real.log (Real.log y))^b :=
    Real.rpow_le_rpow_of_exponent_le hll1 hab
  have hN : (Real.exp r/2)*(r/2)*((Real.log r)^a/(2:ℝ)^a)≤y*Real.log y*(Real.log (Real.log y))^b := by
    apply mul_le_mul ?_ (hlo.trans hhi)
      (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg hy0.le hlpos.le)
    exact mul_le_mul hy hly (by linarith) hy0.le
  unfold NashOrder
  have he : exponentialNash a r/(4*(2:ℝ)^a)=(Real.exp r/2)*(r/2)*((Real.log r)^a/(2:ℝ)^a) := by
    unfold exponentialNash
    field_simp [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a |>.ne'] <;> ring
  rwa [he]

theorem model_nash_value_le {α : Type*} [MeasurableSpace α] (M : FormModel α) {f : α→ℝ}
    (hd : M.D f) (h1 : L1OK M.μ f) (hb : L1N M.μ f≤1) :
    modelNash M (L2Sq M.μ f)≤M.E f := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨g,hg,_,_,_,rfl⟩; exact M.E_nonneg g hg⟩
  · exact ⟨f,hd,h1,hb,rfl,rfl⟩

theorem nash_set_nonempty {α : Type*} [MeasurableSpace α] (M : FormModel α) {x : ℝ}
    (hx : 0<modelNash M x) :
    {e | ∃ f, M.D f ∧ L1OK M.μ f ∧ L1N M.μ f≤1 ∧ L2Sq M.μ f=x ∧ M.E f=e}.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty] at hn
  unfold modelNash at hx
  rw [hn,Real.sInf_empty] at hx
  linarith

theorem sum_nash {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : FormModel α} {B : FormModel β} (S : SumRealization A B) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) (hA : SharpNash a (modelNash A)) (hB : SharpNash b (modelNash B)) :
    SharpNash a (modelNash S.M) := by
  obtain ⟨lA,hlA,uA,huA,hA⟩ := hA
  obtain ⟨lB,hlB,uB,huB,hB⟩ := hB
  obtain ⟨cA,hcA⟩ := eventually_atTop.1 hA
  obtain ⟨cB,hcB⟩ := eventually_atTop.1 hB
  let l := min lA lB / (4*(2:ℝ)^a)
  have hl : 0<l := div_pos (lt_min hlA hlB) (by positivity)
  have hEA := (tendsto_atTop.1 Real.tendsto_exp_atTop) (2*max cA cB)
  apply sharpNash_of_exp (l := l) (u := uA) hl huA
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (2*Real.exp 1),hEA,
    Real.tendsto_exp_atTop.eventually hA] with r hr hre hE hAexp
  let x := Real.exp r
  let P := {e | ∃ f, S.M.D f ∧ L1OK S.M.μ f ∧ L1N S.M.μ f≤1 ∧ L2Sq S.M.μ f=x ∧ S.M.E f=e}
  let PA := {e | ∃ f, A.D f ∧ L1OK A.μ f ∧ L1N A.μ f≤1 ∧ L2Sq A.μ f=x ∧ A.E f=e}
  have hNJ : 0<NashOrder a x := by rw [Nash_exp]; unfold exponentialNash; positivity [Real.log_pos (by linarith : 1<r)]
  have hApos : 0<modelNash A x := (mul_pos hlA hNJ).trans_le hAexp.1
  have hneA : PA.Nonempty := nash_set_nonempty A hApos
  have hsubA : PA⊆P := by
    rintro e ⟨f,hd,h1,hb,hx,he⟩
    let F : Sum α β→ℝ := Sum.elim f (fun _ => 0)
    have hFdom : S.M.D F := (S.dom F).2 ⟨hd,S.zeroDomB⟩
    have hF1 : L1OK S.M.μ F := (S.l1 F).2 ⟨h1,L1_zero _⟩
    refine ⟨F,hFdom,hF1,?_,?_,?_⟩
    · rw [S.n1 F hF1]; change L1N A.μ f+L1N B.μ (fun _ => 0)≤1
      simpa [L1N] using hb
    · rw [S.n2 F (form_l2 S.M hFdom)]
      change L2Sq A.μ f+L2Sq B.μ (fun _ => 0)=x
      simpa [L2Sq] using hx
    · rw [S.energy F hFdom]
      change A.E f+B.E (fun _ => 0)=e
      rwa [S.zeroEB,add_zero]
  have hne : P.Nonempty := hneA.mono hsubA
  have hlow : ∀ e∈P, l*exponentialNash a r≤e := by
    rintro e ⟨f,hd,h1,hb1,hx,he⟩
    obtain ⟨haD,hbD⟩ := (S.dom f).1 hd
    obtain ⟨ha1,hb_1⟩ := (S.l1 f).1 h1
    rw [S.n1 f h1] at hb1
    rw [S.n2 f (form_l2 S.M hd)] at hx
    rw [S.energy f hd] at he
    have haM : L1N A.μ (leftF f)≤1 := by linarith [L1_nonneg B.μ (rightF f)]
    have hbM : L1N B.μ (rightF f)≤1 := by linarith [L1_nonneg A.μ (leftF f)]
    rcases le_or_gt (x/2) (L2Sq A.μ (leftF f)) with hlarge|hsmall
    · have hY : cA≤L2Sq A.μ (leftF f) := by
        have hmax := le_max_left cA cB
        dsimp [x] at hlarge
        linarith
      have hN := Nash_compare_halves a a r (L2Sq A.μ (leftF f)) ha le_rfl hr hre hlarge
      have hh := (hcA _ hY).1.trans (model_nash_value_le A haD ha1 haM)
      have hd' := mul_le_mul_of_nonneg_left hN hlA.le
      have hmin := mul_le_mul_of_nonneg_right (min_le_left lA lB) (show 0≤exponentialNash a r/(4*(2:ℝ)^a) by unfold exponentialNash; positivity [Real.log_pos (by linarith : 1<r)])
      have heq : l*exponentialNash a r=min lA lB*(exponentialNash a r/(4*(2:ℝ)^a)) := by unfold l; ring
      rw [heq]
      linarith [B.E_nonneg _ hbD]
    · have hlarge : x/2≤L2Sq B.μ (rightF f) := by linarith
      have hY : cB≤L2Sq B.μ (rightF f) := by
        have hmax := le_max_right cA cB
        dsimp [x] at hlarge
        linarith
      have hN := Nash_compare_halves a b r (L2Sq B.μ (rightF f)) ha hab hr hre hlarge
      have hh := (hcB _ hY).1.trans (model_nash_value_le B hbD hb_1 hbM)
      have hd' := mul_le_mul_of_nonneg_left hN hlB.le
      have hmin := mul_le_mul_of_nonneg_right (min_le_right lA lB) (show 0≤exponentialNash a r/(4*(2:ℝ)^a) by unfold exponentialNash; positivity [Real.log_pos (by linarith : 1<r)])
      have heq : l*exponentialNash a r=min lA lB*(exponentialNash a r/(4*(2:ℝ)^a)) := by unfold l; ring
      rw [heq]
      linarith [A.E_nonneg _ haD]
  have hpbb : BddBelow P := ⟨_,hlow⟩
  have hn : modelNash S.M x≤modelNash A x := le_csInf hneA (fun e he => csInf_le hpbb (hsubA he))
  refine ⟨le_csInf hne hlow,?_⟩
  have h := hn.trans hAexp.2
  rwa [Nash_exp] at h
end BM

