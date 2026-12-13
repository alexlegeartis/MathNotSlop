import BarrierActualTail
import BarrierTruncationBudget
import BarrierWindowSubtype
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def relaxedCount (ε C : ℝ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range x).filter (fun n => ∀ j : Fin (numberLabels ε (scaleL x)),
    ((primeWindow ε C x).filter (fun p =>
      residueLabel (numberLabels ε (scaleL x)) (n%p)=some j)).card ≤ labelCount ε j.val)).card

theorem concrete_lower_bound {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    ∀ᶠ x : ℕ in atTop, (1/2:ℝ)*lowerIndependentWeight ε C x -
      Real.exp (-(7/10)*Real.log (x:ℝ)) ≤ (relaxedCount ε C x:ℝ)/x := by
  classical
  dsimp only
  let C := 1000*(1+ε)
  have hc : 0<C := by dsimp [C];positivity
  have ht := trunc_budget hε
  have ht' := actual_marked_tail_relative hε hc hmert (fun x => 2*truncHalf ε x+1)
    (ht.mono fun _ h => h.1)
  have hy := ((upperIndex_atTop hc).comp scaleL_atTop).eventually_gt_atTop 0
  filter_upwards [ht,ht',crt_integer_transfer_error C hc, hy,window_numberLabels_eventually ε hε,
    scaleL_atTop.eventually_gt_atTop 0, eventually_gt_atTop (1:ℕ),
    (tendsto_order.1 (window_shifted_rate hε hc hmert)).1 (1/2) (by norm_num)]
    with x htr htail herror hy hm hL hx hRs
  change (1/2:ℝ)*lowerIndependentWeight ε C x - Real.exp (-(7/10)*Real.log (x:ℝ)) ≤ (relaxedCount ε C x:ℝ)/x
  let P := primeWindow ε C x
  let m := numberLabels ε (scaleL x)
  let y := upperIndex C (scaleL x)
  let k := truncHalf ε x
  let r := 2*k+1
  let J := Fin m
  let U := {p // p∈P}
  let cnt (j:J) := labelCount ε j.val
  let e := ((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^((∑ j : J,cnt j)+r)
  have Hm : m≤m^4 := by
    calc
      _ ≤ m*m := by nlinarith
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp (p:U) : m<p.val := Hm.trans_lt (primeWindow_mem_lower p.property)
  have hprime (p:U) := primeWindow_mem_prime p.property
  have hpp : Pairwise (fun i j : U => i.val.Coprime j.val) := by
    intro a b hab
    exact (Nat.coprime_primes (hprime a) (hprime b)).mpr (fun H => hab (Subtype.ext H))
  have hR : 0<shiftedWindowMass ε C x := by
    have H := (lt_div_iff₀ hL).mp hRs
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) hL).trans H
  have hmy : 1≤m*y := by
    have hmp : 0<m := by omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hmp.ne' hy.ne')
  have hy' : Fintype.card U ≤ y := by
    rw [Fintype.card_coe]
    calc
      P.card ≤ (Nat.primesLE y).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ y := by
        have H : Nat.primesLE y ⊆ (Finset.range y).image Nat.succ := by
          intro p hp
          rw [Nat.mem_primesLE] at hp
          refine Finset.mem_image.mpr ⟨p-1,Finset.mem_range.mpr ?_,?_⟩ <;> have := hp.2.pos <;> omega
        exact (Finset.card_le_card H).trans (by rw [Finset.card_image_of_injective _ Nat.succ_injective,Finset.card_range])
  have herr := template_transfer_error (P:=U) cnt y r hy' (by simpa [J] using hmy)
  have hk : ((∑ j : J,cnt j:ℕ):ℝ)≤ε*(scaleL x)^2 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact label_total_simple hε hL
  have ha : (m:ℝ)≤C*scaleL x := by
    have H : (m:ℝ)≤ε*scaleL x := Nat.floor_le (by positivity)
    dsimp [C]
    nlinarith only [H,hL,hε]
  have hb : (((∑ j : J,cnt j)+r:ℕ):ℝ)≤(C/5)*(scaleL x)^2 := by
    push_cast only [Nat.cast_add]
    dsimp [C]
    have H := htr.2
    change (r:ℝ)≤103*(1+ε)*(scaleL x)^2 at H
    nlinarith only [hk,H,mul_nonneg hε.le (sq_nonneg (scaleL x)),sq_nonneg (scaleL x)]
  have he : e/(x:ℝ) ≤ Real.exp (-(7/10)*Real.log (x:ℝ)) :=
    herror m r (∑ j : J,cnt j) (by omega) ha hb
  have CRT := finite_exact_vector_analytic_lower (fun _ : U => residueLabel m)
    (fun (_ : U) (j : J) => j.val+1)
    (fun _ _ _ => residueLabel_eq _) Subtype.val
    (by simpa [J] using hp) hpp (fun p j => (Nat.succ_le_of_lt j.isLt).trans_lt (hp p))
    cnt x k (1/2) e (by constructor <;> norm_num)
  dsimp only at CRT
  simp only [Fintype.card_fin] at CRT
  have h1 : 0 < ∑ p : U, ((1:ℝ)/(p.val:ℝ))/(1-(m:ℝ)/(p.val:ℝ)) := by
    rw [← Finset.sum_subtype P (by simp) (fun p : ℕ => ((1:ℝ)/(p:ℝ))/(1-(m:ℝ)/(p:ℝ)))]
    change 0<(∑ p ∈ P, (1:ℝ)/((p:ℝ)-m)) at hR
    convert hR using 1
    apply Finset.sum_congr rfl
    intro p h
    have H : (m:ℝ)<(p:ℝ) := by exact_mod_cast hp ⟨p,h⟩
    have H0 : (0:ℝ)<p := (Nat.cast_nonneg (α:=ℝ) m).trans_lt H
    have H1 : 0<1-(m:ℝ)/(p:ℝ) := by
      rw [sub_pos,div_lt_iff₀ H0,one_mul]; exact H
    field_simp [H0.ne', H1.ne', (sub_pos.mpr H).ne']
    <;> ring
  have h2 (t : U → Option J) :
      (∑ s ∈ (vacant t).powersetCard r, ∏ p ∈ s, (m:ℝ)/(p.val:ℝ)) ≤
        (1/2:ℝ)*(∏ p : U,(1-(m:ℝ)/(p.val:ℝ))) := by
    rw [subtype_symmetric_mass P _ r (fun p => (m:ℝ)/(p:ℝ))]
    rw [← Finset.prod_subtype P (by simp) (fun p : ℕ => 1-(m:ℝ)/(p:ℝ))]
    exact htail _ (by intro p hp; rcases Finset.mem_map.mp hp with ⟨a,ha,rfl⟩; exact a.property)
  have H := CRT h1 (fun t _ => h2 t) (by simpa [J,r,e] using herr)
  rw [window_subtype_normalization ε C x hm] at H
  have hcount : (((Finset.range x).filter (fun n =>
    exactCounts (fun p : U => residueLabel m (n % p.val)) cnt)).card:ℝ) ≤ relaxedCount ε C x := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn',h⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨hn',fun j => ?_⟩
    have hj := h j
    rw [← Finset.card_map (f:=Function.Embedding.subtype (·∈P))] at hj
    apply le_of_eq
    refine (congrArg Finset.card (Finset.ext (fun p => ?_))).trans hj
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
  have hx0 : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
  have hx' := div_le_div_of_nonneg_right (H.trans hcount) hx0.le
  rw [sub_div, mul_comm (x:ℝ), mul_div_cancel_right₀ _ hx0.ne'] at hx'
  norm_num at hx'
  exact (sub_le_sub_left he (1 / 2 * lowerIndependentWeight ε C x)).trans (sub_le_iff_le_add.mpr hx')

#print axioms concrete_lower_bound
end OSP.Erdos413
