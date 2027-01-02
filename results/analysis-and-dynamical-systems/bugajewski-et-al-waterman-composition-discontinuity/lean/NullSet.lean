import Safe
import PathLimit
import Slope
namespace Water
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal
noncomputable section
open Classical
def cell (n q : ℕ) : Set ℝ := Icc ((q:ℝ)*r n) (((q:ℝ)+1)*r n)
def cover (m n : ℕ) : Set ℝ := ⋃ q ∈ (range (2^n)).filter (safe m n), cell n q
def E (m : ℕ) : Set ℝ := ⋂ n, cover m n
theorem cell_sub (n q : ℕ) (hq : q<2^n) : cell n q⊆Icc (0:ℝ) 1 := by
  intro x hx
  refine ⟨?_,?_⟩
  · exact (mul_nonneg (Nat.cast_nonneg _) (r_pos n).le).trans hx.1
  · have H : (q:ℝ)+1≤(2:ℝ)^n := by exact_mod_cast hq
    have H' := mul_le_mul_of_nonneg_right H (r_pos n).le
    rw [mul_comm ((2:ℝ)^n) (r n),r_inv] at H'
    exact hx.2.trans H'
theorem parent_cell (n q : ℕ) : cell (n+1) q⊆cell n (q/2) := by
  have h : q=2*(q/2)+q%2 := (Nat.div_add_mod _ _).symm
  have hm : q%2<2 := Nat.mod_lt _ (by decide)
  have he : (q:ℝ)=2*((q/2:ℕ):ℝ)+(q%2:ℕ) := by exact_mod_cast h
  have hM : ((q%2:ℕ):ℝ)≤1 := by exact_mod_cast (show q%2≤1 by omega)
  have h0 : 0≤((q%2:ℕ):ℝ) := Nat.cast_nonneg _
  intro x hx
  change (q:ℝ)*r (n+1)≤x ∧ x≤((q:ℝ)+1)*r (n+1) at hx
  rw [r_step] at hx
  change ((q/2:ℕ):ℝ)*r n≤x ∧ x≤(((q/2:ℕ):ℝ)+1)*r n
  constructor <;> nlinarith [mul_nonneg h0 (r_pos n).le,mul_le_mul_of_nonneg_right hM (r_pos n).le]
theorem cover_step (m n : ℕ) : cover m (n+1) ⊆ cover m n := by
  intro x hx
  obtain ⟨q,hq,hxq⟩ := Set.mem_iUnion₂.mp hx
  have hp := mem_filter.mp hq
  have hq' : q/2<2^n := by
    have h := mem_range.mp hp.1; rw [pow_succ] at h; omega
  apply Set.mem_iUnion₂.mpr
  exact ⟨q/2,mem_filter.mpr ⟨mem_range.mpr hq',safe_parent hp.2⟩,parent_cell n q hxq⟩
theorem cover_anti (m : ℕ) : Antitone (cover m) := antitone_nat_of_succ_le (cover_step m)
theorem cover_closed (m n : ℕ) : IsClosed (cover m n) := by
  unfold cover cell
  exact isClosed_biUnion_finset (fun _ _=>isClosed_Icc)
theorem E_compact (m : ℕ) : IsCompact (E m) := by
  have H : E m⊆Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx 0)
    exact cell_sub _ _ (mem_range.mp (mem_filter.mp hq).1) hxq
  exact isCompact_Icc.of_isClosed_subset (isClosed_iInter (cover_closed m)) H
theorem safe_left {m n q : ℕ} (hm : 0<m) (hk : m≤K mark n) (hs : safe m n q) (hq : q<2^n) :
    (q:ℝ)*r n∈E m := by
  have H : ∀ N≥n, ∃ p<2^N, safe m N p ∧ (p:ℝ)*r N=(q:ℝ)*r n := by
    intro N hN
    induction N,hN using Nat.le_induction with
    | base=>exact ⟨q,hq,hs,rfl⟩
    | succ N hN ih=>
      obtain ⟨p,hp,hsp,he⟩:=ih
      refine ⟨2*p,by rw [pow_succ]; omega,safe_extend hm (hk.trans (Kmono mark hN)) hsp,?_⟩
      rw [Nat.cast_mul,Nat.cast_ofNat,r_step,←he]; ring
  apply Set.mem_iInter.mpr
  intro N
  by_cases hN : n≤N
  · obtain ⟨p,hp,hsp,he⟩:=H N hN
    apply Set.mem_iUnion₂.mpr
    refine ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,hsp⟩,?_⟩
    rw [←he]
    exact ⟨le_rfl,by nlinarith [r_pos N]⟩
  · apply cover_anti m (le_of_not_ge hN)
    apply Set.mem_iUnion₂.mpr
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr hq,hs⟩,⟨le_rfl,by nlinarith [r_pos n]⟩⟩
theorem E_null {m : ℕ} (hm : 0<m) : volume (E m)=0 := by
  have hbound : ∀ n, m≤K mark n → volume (E m)≤ENNReal.ofReal (cU^(K mark n)) := by
    intro n hn
    let s := (range (2^n)).filter (safe m n)
    have hE : E m⊆cover m n := fun x hx=>Set.mem_iInter.mp hx n
    apply (measure_mono hE).trans
    apply (measure_biUnion_finset_le s (cell n)).trans
    have hlen : ∀ q : ℕ, volume (cell n q)=ENNReal.ofReal (r n) := by
      intro q; rw [cell,Real.volume_Icc]
      congr 1; ring
    simp_rw [hlen]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>(r_pos n).le)]
    apply ENNReal.ofReal_le_ofReal
    have HB := goodNow_bound n
    rw [avg_uniform] at HB
    rw [Finset.sum_const,nsmul_eq_mul]
    have eq : r n=(1:ℝ)/2^n := by unfold r; rw [div_pow,one_pow]
    rw [eq,mul_one_div]
    apply le_trans _ HB
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (s.card:ℝ)=∑ q∈s,(1:ℝ) := by simp
      _ ≤ ∑ q∈s,goodNow n q := by
        apply sum_le_sum; intro q hq
        have hsq := (mem_filter.mp hq).2
        have hG := (safe_good hm hsq).resolve_left (not_lt.mpr hn)
        simp [goodNow,hG]
      _ ≤ ∑ q∈range (2^n),goodNow n q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _=>by unfold goodNow; split_ifs <;> norm_num)
  have HL : Tendsto (fun n=>ENNReal.ofReal (cU^(K mark n))) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one cU_bounds.1 cU_bounds.2).comp K_diverge)
  apply le_antisymm _ bot_le
  rw [ENNReal.ofReal_zero] at HL
  exact ge_of_tendsto HL ((K_diverge.eventually_ge_atTop m).mono (fun n hn=>hbound n hn))
end
end Water
