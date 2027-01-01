import Curves

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

lemma positive_compl_mass (w:Dist) (B:Set ℕ) (hb:mass w.p B<1) : 0<mass w.p Bᶜ := by
  have H := mass_add_compl w.nonneg w.total.summable B
  rw [w.total.tsum_eq] at H; linarith
lemma mass_total_one (w:Dist) (B:Set ℕ) : mass w.p Bᶜ+mass w.p B=1 := by
  rw [add_comm,mass_add_compl w.nonneg w.total.summable,w.total.tsum_eq]
lemma gamma_min_bound (w y:Dist) (spec:RaceSpec w y) (B:Set ℕ) (hb:0<mass w.p B) (hb1:mass w.p B<1)
    {G:TimeLaw} (hG:GammaSpec (Real.sqrt (mass w.p B)) G) :
    ∃ V:TimeLaw,(∀ t:ℝ,0<t → surv V t=groupSurv w Bᶜ t) ∧ race G V≤mass y.p B ∧
      ((∃ i,0<mask w.p B i ∧ mask w.p B i<mass w.p B) → race G V<mass y.p B) := by
  obtain ⟨U,V,hU,hV,he⟩:=spec.2.2 B hb hb1
  refine ⟨V,hV,?_,?_⟩
  · rw [he]; apply race_first_le
    intro t ht; rw [hU t ht,hG.1 t ht]; exact surv_of_bounded_group w B ht hb
  · rintro ⟨i,hi,hil⟩; rw [he]; apply race_first_lt
    intro t ht; rw [hU t ht,hG.1 t ht]; exact surv_of_bounded_group_strict w B ht hb hi hil

lemma finite_compare (gamma:GammaPrior) {w y:Dist} (spec:RaceSpec w y) (B:Set ℕ)
    (hb:0<mass w.p B) (hb1:mass w.p B<1) (s:Finset ℕ) {n:ℕ} (hn:0<n)
    (hs:s.card≤n) (hsupp:∀ i∉s,mask w.p Bᶜ i=0) :
    mass w.p B-mass y.p B≤finiteRaw n (Real.sqrt (mass w.p B)/Real.sqrt (mass w.p Bᶜ/n)) ∧
    ((∃ i,0<mask w.p B i ∧ mask w.p B i<mass w.p B) ∨ s.card<n ∨
      (∃ i∈s,mask w.p Bᶜ i≠mass w.p Bᶜ/n) →
      mass w.p B-mass y.p B<finiteRaw n (Real.sqrt (mass w.p B)/Real.sqrt (mass w.p Bᶜ/n))) := by
  let a:=mass w.p Bᶜ; let b:=mass w.p B
  have ha:0<a:=positive_compl_mass w B hb1
  obtain ⟨G,hG⟩:=gamma (Real.sqrt b) (Real.sqrt_pos.mpr hb)
  obtain ⟨V,hV,hGV,hstrict⟩:=gamma_min_bound w y spec B hb hb1 hG
  have Hle:expectation G (equalSurv n a)≤race G V := by
    apply expect_le G (equalSurv_measurable n a) (surv_measurable V) (equalSurv_bounds n a)
      (fun t=>⟨surv_nonneg V t,surv_le_one V t⟩)
    intro t ht; rw [hV t ht]; exact surv_equal_lower w Bᶜ s hn hs hsupp ht ha
  have Hwin:=finiteWin_scale ha hb hn hG
  rw [Hwin] at Hle
  have hb' := finite_mass_formula ha hb (mass_total_one w B) hn
  unfold finiteRaw; change _≤(Real.sqrt b/Real.sqrt (a/n))^2/((Real.sqrt b/Real.sqrt (a/n))^2+n)-_ ∧ (_ → _ < (Real.sqrt b/Real.sqrt (a/n))^2/((Real.sqrt b/Real.sqrt (a/n))^2+n)-_)
  rw [hb']; constructor
  · linarith
  · intro hbad
    rcases hbad with h|h
    · have Hlt := hstrict h; linarith
    · have Hlt:expectation G (equalSurv n a)<race G V := by
        apply expect_lt G (equalSurv_measurable n a) (surv_measurable V) (equalSurv_bounds n a)
          (fun t=>⟨surv_nonneg V t,surv_le_one V t⟩)
        intro t ht; rw [hV t ht]; exact surv_equal_lower_strict w Bᶜ s hn hs hsupp ht ha h
      rw [Hwin] at Hlt; linarith
lemma dust_compare (gamma:GammaPrior) {w y:Dist} (spec:RaceSpec w y) (B:Set ℕ)
    (hb:0<mass w.p B) (hb1:mass w.p B<1) :
    mass w.p B-mass y.p B<dustRaw (Real.sqrt (mass w.p B)/Real.sqrt (mass w.p Bᶜ)) := by
  let a:=mass w.p Bᶜ; let b:=mass w.p B
  have ha:0<a:=positive_compl_mass w B hb1
  obtain ⟨G,hG⟩:=gamma (Real.sqrt b) (Real.sqrt_pos.mpr hb)
  obtain ⟨V,hV,hGV,_⟩:=gamma_min_bound w y spec B hb hb1 hG
  have Hlt:expectation G (dustSurv a)<race G V := by
    apply expect_lt G (dustSurv_measurable a) (surv_measurable V) (dustSurv_bounds ha.le)
      (fun t=>⟨surv_nonneg V t,surv_le_one V t⟩)
    intro t ht; rw [hV t ht]; exact surv_dust_lower w Bᶜ ht ha
  rw [dustWin_scale ha hb hG] at Hlt
  unfold dustRaw; rw [dust_mass_formula ha hb (mass_total_one w B)]; linarith

lemma singleton_group_loss (w:Dist) (i:ℕ) (t:ℝ) : groupLoss w {i} t=loss t (w.p i) := by
  unfold groupLoss; rw [tsum_eq_sum (s:={i}) (fun j hj=>by simp [mask,Finset.notMem_singleton.mp hj]),Finset.sum_singleton]; simp [mask]
lemma exact_group_win (gamma:GammaPrior) {w y:Dist} (spec:RaceSpec w y) (B:Set ℕ)
    (hb:0<mass w.p B) (hb1:mass w.p B<1) (n:ℕ) (hn:0<n)
    (hB:∀t:ℝ,0<t → groupLoss w B t=loss t (mass w.p B))
    (hA:∀t:ℝ,0<t → groupLoss w Bᶜ t=(n:ℝ)*loss t (mass w.p Bᶜ/n)) :
    mass w.p B-mass y.p B=finiteRaw n (Real.sqrt (mass w.p B)/Real.sqrt (mass w.p Bᶜ/n)) := by
  let a:=mass w.p Bᶜ; let b:=mass w.p B
  have ha:0<a:=positive_compl_mass w B hb1
  obtain ⟨G,hG⟩:=gamma (Real.sqrt b) (Real.sqrt_pos.mpr hb)
  obtain ⟨U,V,hU,hV,he⟩:=spec.2.2 B hb hb1
  have HB (t:ℝ) (ht:0<t) : surv U t=surv G t := by
    rw [hU t ht,hG.1 t ht,groupSurv,if_pos ht,hB t ht,loss_exp ht hb.le]
  have HA (t:ℝ) (ht:0<t) : surv V t=equalSurv n a t := by
    rw [hV t ht,groupSurv,if_pos ht,hA t ht,equalSurv,if_pos ht]; dsimp [a]; ring_nf
  have H1:race U V=race G V := le_antisymm (race_first_le G U V (fun t ht=>(HB t ht).symm.le)) (race_first_le U G V (fun t ht=>(HB t ht).le))
  have H2 : race G V=expectation G (equalSurv n a):=expect_eq_pos G HA
  rw [H1,H2,finiteWin_scale ha hb hn hG] at he
  unfold finiteRaw; rw [finite_mass_formula ha hb (mass_total_one w B) hn]; linarith
end PairSampling
