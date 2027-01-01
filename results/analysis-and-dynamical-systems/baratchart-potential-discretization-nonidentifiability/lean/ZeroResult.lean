import FitResult
import PoissonZero
import Green
import Weak
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma exact_at0 {n N : ℕ} (hN : 0<N) : optimal (ker n) N (at0 n) := by
  have hf : Fits (ker n) (at0 n) 0 := ⟨le_rfl,fun x hx=>by rw [at0_pot,sub_self,abs_zero]⟩
  have hc : atomCount (at0 n)≤N := by rw [at0_count]; omega
  have he : (errors (ker n) N).Nonempty := ⟨0,at0 n,hc,hf⟩
  have h0 := le_antisymm (error_le hc hf) (err_nonneg he)
  exact ⟨hc,by simpa only [h0] using hf⟩
lemma unique_at0 {n N : ℕ} (hn : 2≤n) (hN : 0<N) (v : PotentialPrior n)
    {a : Atom n} (ha : optimal (ker n) N a) : a=at0 n := by
  classical
  have hf := (exact_at0 (n:=n) hN).2
  have h0 : err (ker n) N=0 := le_antisymm
    (error_le (show atomCount (at0 n)≤N by rw [at0_count]; omega) (show Fits (ker n) (at0 n) 0 from
      ⟨le_rfl,fun x hx=>by rw [at0_pot,sub_self,abs_zero]⟩)) hf.1
  let F := insert (0:E n) a.w.support
  let C := D n ∪ (↑F : Set (E n))
  have hC : compactInside C := compact_union ⟨D_compact _,D_inside hn⟩ (atomCompact a)
  have hc : carried (atomMeasure a) C := carried_atom a (fun x hx=>Or.inr (Finset.mem_insert_of_mem hx))
  have h0c : (0:E n)∈C := Or.inr (Finset.mem_insert_self _ _)
  have hnul : volume C=0 := measure_union_null (disk_null hn _ _) (finite_null hn F)
  have hconn : IsConnected Cᶜ := disk_union_connected hn 0 (1/4) F
  have H := v.unique (atomMeasure a) (Measure.dirac (0:E n)) C (prob_atom a)
    (by simp [prob]) hC hc (dirac_carried h0c) hnul hconn (by
      intro x hx
      rw [pot_atom]
      have he := ha.2.2 x hx
      rw [h0] at he
      simpa [pot] using sub_eq_zero.mp (abs_nonpos_iff.mp he))
  apply atomMeasure_injective
  rw [at0_measure,H]

theorem zero_equilibrium_exists {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (ep : EquilibriumPrior n) :
    ∃ l : Measure (E n),equilibrium (Kzero n) l ∧ energy n l<∞ := by
  apply ep _ (Kzero_inside hn)
  refine ⟨sigma n (1/2),⟨sigma_prob p (by norm_num),carried_mono (sigma_carried n _) subset_union_left⟩,?_⟩
  exact p.energy_fin _ (std_S n (by norm_num)) ⟨S_compact _ _, S_inside (by norm_num)⟩
theorem zero_not_equilibrium {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) :
    ¬ equilibrium (Kzero n) (Measure.dirac (0:E n)) := by
  intro h
  have hfin := p.energy_fin _ (std_S n (r:=1/2) (by norm_num)) ⟨S_compact _ _,S_inside (by norm_num)⟩
  have H := h.2 (sigma n (1/2)) ⟨sigma_prob p (by norm_num),carried_mono (sigma_carried n _) subset_union_left⟩
  rw [energy_dirac_zero] at H
  exact hfin.not_ge H

theorem nondegenerate {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n) (ep : EquilibriumPrior n) :
    (∀ r∈Ioo (1/4:ℝ) (1/2),
      SmoothSource n (mu n r) (K n r) ∧
      (∀ x : E n,1≤‖x‖→ pot n (mu n r) x=commonF n x) ∧
      (∃ l : Measure (E n),equilibrium (K n r) l ∧ energy n l<∞)) ∧
    (∀ N,0<N→(∃ a : Atom n,optimal (commonF n) N a) ∧ 0<err (commonF n) N) ∧
    Tendsto (err (commonF n)) atTop (𝓝 0) ∧
    (∀ a : ℕ→ Atom n,(∀ N,0<N→ optimal (commonF n) N (a N)) →
      Tendsto (fun N=>atomCount (a N)) atTop atTop ∧
      {r : ℝ | r∈Ioo (1/4:ℝ) (1/2) ∧ ∃ l : Measure (E n),
        equilibrium (K n r) l ∧ weakLimit a l}.Subsingleton) := by
  refine ⟨?_,fun N hN=>positive_attained hn hN p v,errors_limit hn p v,?_⟩
  · intro r hr
    have h0 : 0<r := (by norm_num : (0:ℝ)<1/4).trans hr.1
    exact ⟨mu_smooth hn p h0 hr.2,fun x hx=>mu_exterior hn p v h0 hr.2 hx,eq_exists hn p ep h0 hr.2⟩
  · intro a ha
    refine ⟨counts_escape hn p v a ha,?_⟩
    rintro r ⟨hr,l,hl,hlim⟩ s ⟨hs,m,hm,hlim'⟩
    by_contra he
    exact eq_distinct hn p ((by norm_num : (0:ℝ)<1/4).trans hr.1) hr.2 he hl hm
      (weak_unique hl.1.1 hm.1.1 hlim hlim')

theorem unique_optimizer {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n)
    (q : PoissonPrior n) (ep : EquilibriumPrior n) :
    SmoothSource n (muZero n) (Kzero n) ∧
    (∀ x∈S n 1,pot n (muZero n) x=ker n x) ∧
    (∀ N,0<N→∃! a : Atom n,optimal (ker n) N a) ∧
    (∃ l : Measure (E n),equilibrium (Kzero n) l ∧ energy n l<∞) ∧
    (∀ a : ℕ→ Atom n,(∀ N,0<N→ optimal (ker n) N (a N))→
      ∀ l : Measure (E n),equilibrium (Kzero n) l → ¬ weakLimit a l) := by
  refine ⟨muZero_smooth hn p q,fun x hx=>muZero_boundary hn p q v hx,
    fun N hN=>⟨at0 n,exact_at0 hN,fun a ha=>unique_at0 hn hN v ha⟩,
    zero_equilibrium_exists hn p ep,?_⟩
  intro a ha l hl hlim
  have h0 : weakLimit a (Measure.dirac (0:E n)) := by
    intro f
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    rw [unique_at0 hn (by omega) v (ha N (by omega)),at0_count_measure]
  have hdir : prob (Measure.dirac (0:E n)) := by simp [prob]
  have he := weak_unique hl.1.1 hdir hlim h0
  exact zero_not_equilibrium hn p (he ▸ hl)

end
end Baratchart
