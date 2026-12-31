import Circulant
import Bound
open Finset Filter Topology
namespace ALS

/-- Admissible orders for finite simple r-regular graphs. We use this
version in case the source supremum is read as requiring every admissible
order rather than just a cofinal subsequence. -/
def admissible (r v : ℕ) : Prop := r<v ∧ Even (v*r)
instance (r v : ℕ) : Decidable (admissible r v) := by unfold admissible; infer_instance

abbrev FullSequence (r : ℕ) := ∀ v:ℕ, admissible r v→{G:RegularGraph r // order G=v}

noncomputable def fullRho (S:SourceCG) {r:ℕ} (F:FullSequence r) (v:ℕ) : ℝ :=
  if h:admissible r v then S.rho r (F v h).val else 0

theorem fullRho_bounds (S:SourceCG) {r:ℕ} (F:FullSequence r) (v:ℕ) :
    0≤fullRho S F v ∧ fullRho S F v≤1 := by
  unfold fullRho
  split_ifs
  · exact ⟨S.rho_nonneg _ _,S.rho_le_one _ _⟩
  · norm_num

noncomputable def aStarAll (S:SourceCG) (r:ℕ) : ℝ :=
  sSup (Set.range (fun F:FullSequence r=>limsup (fullRho S F) atTop))

lemma block_admissible (r B:ℕ) (hr:2≤r) (hB:0<B) : admissible r (2*r*B) := by
  constructor
  · have h : 0<2*r := by omega
    have H := Nat.le_mul_of_pos_right (2*r) hB
    omega
  · refine ⟨r*B*r,?_⟩
    ring

noncomputable def completion (r:ℕ) (hr:2≤r) : FullSequence r := by
  intro v hv
  by_cases hd : 2*r∣v
  · let B := v/(2*r)
    have hpos : 0<2*r := by omega
    have hEq : 2*r*B=v := by dsimp [B]; exact Nat.mul_div_cancel' hd
    have hB : 0<B := by
      by_contra hn
      have hz : B=0 := Nat.eq_zero_of_not_pos hn
      rw [hz,mul_zero] at hEq
      have := hv.1
      omega
    exact ⟨blockGraph B r hB hr,(block_order B r hB hr).trans hEq⟩
  · exact ⟨Circulant.graph hv.1 hr hv.2,Circulant.graph_order hv.1 hr hv.2⟩

theorem completion_block (r B:ℕ) (hr:2≤r) (hB:0<B) :
    (completion r hr (2*r*B) (block_admissible r B hr hB)).val=blockGraph B r hB hr := by
  unfold completion
  have hd : 2*r∣2*r*B := dvd_mul_right _ _
  rw [dif_pos hd]
  have hpos:0<2*r := by omega
  simp [Nat.mul_div_cancel_left _ hpos]

theorem full_star_ge (S:SourceCG) {r:ℕ} (F:FullSequence r) :
    limsup (fullRho S F) atTop≤aStarAll S r := by
  apply le_csSup
  · use 1
    rintro x ⟨F,rfl⟩
    apply limsup_le_of_le
    · use 0
      intro b hb
      change ∀ᶠ n:ℕ in atTop,fullRho S F n≤b at hb
      obtain ⟨n,hn⟩:=hb.exists
      exact (fullRho_bounds S F n).1.trans hn
    · exact Eventually.of_forall (fun n=>(fullRho_bounds S F n).2)
  · exact Set.mem_range_self F

theorem full_star_lower (S:SourceCG) (N n:ℕ) (hr:2≤n+1) (hm:N+16≤2*(n+1)) :
    prefixLower N n/2≤((n+1:ℕ):ℝ)*aStarAll S (n+1) := by
  let r := n+1
  let F := completion r hr
  have h : prefixLower N n/(2*(n+1):ℝ)≤limsup (fullRho S F) atTop := by
    apply le_limsup_of_le
    · use 1
      change ∀ᶠ k:ℕ in atTop,fullRho S F k≤1
      exact Eventually.of_forall (fun k=>(fullRho_bounds S F k).2)
    · intro b hb
      obtain ⟨k,hk⟩ := eventually_atTop.1 hb
      let B := k+1
      have hB : 0<B := by dsimp [B]; omega
      have hl : k≤2*r*B := by
        have hpos : 0<2*r := by dsimp [r]; omega
        exact le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left B hpos)
      have hh := hk (2*r*B) hl
      have hh' : S.rho r (blockGraph B r hB hr)≤b := by
        simpa [fullRho,block_admissible r B hr hB,F,completion_block r B hr hB] using hh
      exact (rho_lower S N n B hB hr hm).trans hh'
  have hh := h.trans (full_star_ge S F)
  have hm' := mul_le_mul_of_nonneg_left hh (show 0≤((n+1:ℕ):ℝ) by positivity)
  have hEq : ((n+1:ℕ):ℝ)*(prefixLower N n/(2*(n+1):ℝ))=prefixLower N n/2 := by
    push_cast
    field_simp
  rw [hEq] at hm'
  exact hm'

theorem all_sizes_eventual (S : SourceCG) (d : ℝ) (hd : d<C/2) :
    ∀ᶠ r:ℕ in atTop, d≤(r:ℝ)*aStarAll S r := by
  have hmean := mean_limit
  have hlt : 2*d<C := by linarith
  obtain ⟨N,hN⟩ := (hmean.eventually (lt_mem_nhds hlt)).exists
  have hs : ∀ᶠ n:ℕ in atTop, 2*d<prefixLower N n := (sampling_limit N).eventually (lt_mem_nhds hN)
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hs
  apply eventually_atTop.2
  refine ⟨n0+N+17,?_⟩
  intro r hr
  have hp := full_star_lower S N (r-1) (by omega) (by omega)
  have he := hn0 (r-1) (by omega)
  have hr' : r-1+1=r := by omega
  rw [hr'] at hp
  linarith

theorem all_sizes_liminf (S : SourceCG) :
    ENNReal.ofReal (C/2)≤liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStarAll S r)) atTop := by
  let L := liminf (fun r:ℕ=>ENNReal.ofReal ((r:ℝ)*aStarAll S r)) atTop
  change ENNReal.ofReal (C/2)≤L
  by_cases ht : L=⊤
  · rw [ht]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal ht]
  by_contra hn
  let d := (L.toReal + C/2)/2
  have hd : d<C/2 := by dsimp [d]; push_neg at hn; linarith
  have hd' : L.toReal<d := by dsimp [d]; push_neg at hn; linarith
  have he : ENNReal.ofReal d≤L := by
    apply le_liminf_of_le
    · use ⊤
      intro b hb
      exact le_top
    · exact (all_sizes_eventual S d hd).mono (fun r hr=>ENNReal.ofReal_le_ofReal hr)
  rw [ENNReal.ofReal_le_iff_le_toReal ht] at he
  exact (not_lt_of_ge he) hd'

theorem conjecture_false_all_sizes (S : SourceCG) :
    ¬ Tendsto (fun r:ℕ=>(r:ℝ)*aStarAll S r) atTop (𝓝 2) := by
  have hvalue : (2:ℝ)<C/2 := by linarith [constant_strict]
  let d := ((2:ℝ)+C/2)/2
  have hd1 : (2:ℝ)<d := by dsimp [d]; linarith
  have hd2 : d<C/2 := by dsimp [d]; linarith
  intro H
  obtain ⟨r,hr1,hr2⟩ := ((all_sizes_eventual S d hd2).and (H.eventually_lt_const hd1)).exists
  exact (not_lt_of_ge hr1) hr2

end ALS
