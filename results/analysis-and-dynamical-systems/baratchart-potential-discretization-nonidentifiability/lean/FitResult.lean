import AreaLaw
import AtomLaw
import MinFit
import AtomApprox
import Null
import DiskConn
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma errors_bdd {n : ℕ} (F : E n→ ℝ) (N : ℕ) : BddBelow (errors F N) :=
  ⟨0,fun e ⟨a,ha,hf⟩=>hf.1⟩
lemma error_le {n : ℕ} {F : E n→ ℝ} {a : Atom n} {N : ℕ} {e : ℝ}
    (hN : atomCount a≤N) (he : Fits F a e) : err F N≤e :=
  csInf_le (errors_bdd F N) ⟨a,hN,he⟩
lemma err_nonempty {n N : ℕ} (hn : 2≤n) (hN : 0<N)
    {F : E n→ ℝ} (hF : ContinuousOn F (S n 1)) : (errors F N).Nonempty := by
  have hc : ContinuousOn (fun x : E n => |potA (at0 n) x-F x|) (S n 1) := by
    refine ContinuousOn.abs (ContinuousOn.sub ?_ hF)
    unfold potA
    exact continuousOn_finsetSum _ (fun y hy=>continuousOn_const.mul (ker_ctOn ((at0 n).inside y hy)))
  obtain ⟨x,hx,hmax⟩ := (S_compact n 1).exists_isMaxOn (S_nonempty hn (by norm_num)) hc
  refine ⟨|potA (at0 n) x-F x|,at0 n,by rw [at0_count]; omega,abs_nonneg _,?_⟩
  intro y hy
  exact hmax hy
lemma err_nonneg {n N : ℕ} {F : E n→ ℝ} (h : (errors F N).Nonempty) : 0≤err F N :=
  le_csInf h (fun e he=>he.choose_spec.2.1)

/-- The upper-bound formulation really attains the exact uniform
error, and not only some loose nonnegative upper bound. -/
lemma optimal_uniform_eq {n N : ℕ} (hn : 2≤n) {F : E n→ ℝ}
    (hF : ContinuousOn F (S n 1)) {a : Atom n} (ha : optimal F N a) :
    ∃ x∈ S n 1, |potA a x-F x|=err F N := by
  have hc : ContinuousOn (fun x : E n => |potA a x-F x|) (S n 1) := by
    refine ContinuousOn.abs (ContinuousOn.sub ?_ hF)
    unfold potA
    exact continuousOn_finsetSum _ (fun y hy=>continuousOn_const.mul (ker_ctOn (a.inside y hy)))
  obtain ⟨x,hx,hmax⟩ := (S_compact n 1).exists_isMaxOn (S_nonempty hn (by norm_num)) hc
  have hf : Fits F a |potA a x-F x| := ⟨abs_nonneg _,fun y hy=>hmax hy⟩
  exact ⟨x,hx,le_antisymm (ha.2.2 x hx) (error_le ha.1 hf)⟩

lemma finite_area_null {n : ℕ} (hn : 2≤n) (C : Set (E n)) (F : Finset (E n)) :
    area n C (↑F : Set (E n))=0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [Finset.coe_insert,Set.insert_eq]
    exact measure_union_null (area_singleton hn C x) ih

lemma atomCompact {n : ℕ} (a : Atom n) : compactInside (↑(insert (0:E n) a.w.support) : Set (E n)) := by
  classical
  refine ⟨(Finset.finite_toSet _).isCompact,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with h|h
  · rw [h]; exact origin_B n
  · exact mem_B.mpr (a.inside x h)
lemma compact_union {n : ℕ} {C E' : Set (E n)} (hC : compactInside C) (hE : compactInside E') :
    compactInside (C∪E') := ⟨hC.1.union hE.1,union_subset hC.2 hE.2⟩
lemma dirac_carried {n : ℕ} {C : Set (E n)} (h : (0:E n)∈C) :
    carried (Measure.dirac (0:E n)) C := by
  simp [carried,Measure.dirac_apply,Set.indicator,h]

lemma eta_not_atomic {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (a : Atom n) :
    atomMeasure a ≠ eta n := by
  classical
  intro h
  let F : Set (E n) := ↑a.w.support
  have hs : rho n F=0 := finite_area_null hn (A n) a.w.support
  have ht := rho_prob p
  letI : IsFiniteMeasure (rho n) := prob_finite ht
  have hc : rho n Fᶜ=1 := by rw [measure_compl a.w.support.finite_toSet.measurableSet (measure_ne_top _ _), hs, tsub_zero]; exact ht
  have ha : atomMeasure a Fᶜ=0 := carried_atom a (fun i hi=>hi)
  rw [h,eta,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hc,smul_eq_mul,smul_eq_mul,mul_one] at ha
  exact half_pos.ne' (le_antisymm (by rw [← ha]; exact le_add_of_nonneg_left bot_le) bot_le)

lemma no_exact_common {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n) (a : Atom n) :
    ¬ Fits (commonF n) a 0 := by
  classical
  intro hf
  let F := insert (0:E n) a.w.support
  let C := A n ∪ (↑F : Set (E n))
  have hC : compactInside C := compact_union ⟨A_compact _,A_inside hn⟩ (atomCompact a)
  have hc : carried (atomMeasure a) C := carried_atom a (fun x hx=>Or.inr (Finset.mem_insert_of_mem hx))
  have h0 : (0:E n)∈C := Or.inr (Finset.mem_insert_self _ _)
  have he : carried (eta n) C :=
    carried_add_smul (dirac_carried h0) (carried_mono (rho_carried n) subset_union_left) _ _
  have hnul : volume C=0 := measure_union_null (disk_null hn _ _) (finite_null hn F)
  have hconn : IsConnected Cᶜ := disk_union_connected hn (3/4) (1/128) F
  have h := v.unique (atomMeasure a) (eta n) C (prob_atom a) (eta_prob p) hC hc he hnul hconn (by
    intro x hx
    rw [pot_atom,eta_boundary hn p v hx]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hf.2 x hx)))
  exact eta_not_atomic hn p a h

theorem positive_attained {n N : ℕ} (hn : 2≤n) (hN : 0<N) (p : SurfacePrior n) (v : PotentialPrior n) :
    (∃ a : Atom n,optimal (commonF n) N a) ∧ 0<err (commonF n) N := by
  have hc := common_cont hn p v
  have he := err_nonempty hn hN hc
  obtain ⟨a,ha⟩ := attained hn hc he
  refine ⟨⟨a,ha⟩,lt_of_le_of_ne (err_nonneg he) ?_⟩
  intro h
  exact no_exact_common hn p v a (by simpa only [← h] using ha.2)

theorem errors_limit {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n) :
    Tendsto (err (commonF n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact hl.trans (positive_attained hn (by omega) p v).2
  · intro u hu
    have hr : (0:ℝ)<3/8 := by norm_num
    have hr' : (3:ℝ)/8<1/2 := by norm_num
    obtain ⟨a,ha⟩ := atomic_fit (mu n (3/8)) (K n (3/8)) (mu_prob p hr) (K_inside hn hr') (mu_carried n _) (u/2) (by linarith)
    have hfit : Fits (commonF n) a (u/2) := ⟨ha.1,fun x hx=>by
      rw [← mu_boundary hn p v hr hr' hx]
      exact ha.2 x hx⟩
    filter_upwards [eventually_ge_atTop (atomCount a)] with N hN
    exact (error_le hN hfit).trans_lt (by linarith)

theorem counts_escape {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n)
    (a : ℕ→ Atom n) (h : ∀ N,0<N→ optimal (commonF n) N (a N)) :
    Tendsto (fun N=>atomCount (a N)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (errors_limit hn p v).eventually (gt_mem_nhds (positive_attained hn (Nat.succ_pos M) p v).2)] with N hN hl
  change err (commonF n) N < err (commonF n) (M+1) at hl
  by_contra hh
  exact hl.not_ge (error_le (by omega) (h N (by omega)).2)

end
end Baratchart
