import Dynamics
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Katai
noncomputable section

def porosityConstant (q a b : ℝ) : ℝ := min (1/4) ((b-a)/(2*L q))
def UniformPorous (E : Set ℝ) (M c : ℝ) : Prop :=
  ∀ l r : ℝ,0≤l → l<r → r≤M →
    ∃ u v : ℝ,l≤u ∧ v≤r ∧ c*(r-l)≤v-u ∧ Disjoint (Ioo u v) E

theorem porosityConstant_pos {q a b : ℝ} (hq : 1<q) (hab : a<b) :
    0<porosityConstant q a b := by
  unfold porosityConstant
  exact lt_min (by norm_num) (div_pos (sub_pos.mpr hab) (by linarith [L_pos hq]))

theorem width_small_hole {E : Set ℝ} {M c l r : ℝ}
    (hc : c≤1/4) (hlr : l<r)
    (hdiam : ∀ x∈E∩Icc l r,∀ y∈E∩Icc l r,y-x≤(r-l)/2) :
    ∃ u v : ℝ,l≤u ∧ v≤r ∧ c*(r-l)≤v-u ∧ Disjoint (Ioo u v) E := by
  let A := E∩Icc l r
  have hA : A⊆Icc l r := fun _ h=>h.2
  have hB : BddBelow A := ⟨l,fun _ h=>h.2.1⟩
  have hC : BddAbove A := ⟨r,fun _ h=>h.2.2⟩
  have hc' : c*(r-l)≤(r-l)/4 := by
    calc
      _ ≤ (1/4:ℝ)*(r-l) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hlr.le)
      _ = _ := by ring
  by_cases hn : A.Nonempty
  · have hlo : l≤sInf A := le_csInf hn (fun _ hx=>hx.2.1)
    have hhi : sSup A≤r := csSup_le hn (fun _ hx=>hx.2.2)
    obtain ⟨z,hz⟩ := hn
    have hmid : sInf A≤sSup A := (csInf_le hB hz).trans (le_csSup hC hz)
    have hw : sSup A-sInf A≤(r-l)/2 := by
      have hh : ∀ x∈A,sSup A≤x+(r-l)/2 := by
        intro x hx
        apply csSup_le ⟨z,hz⟩
        intro y hy
        linarith [hdiam x hx y hy]
      have h := le_csInf (show A.Nonempty from ⟨z,hz⟩) (show ∀ x∈A,sSup A-(r-l)/2≤x from by
        intro x hx; linarith [hh x hx])
      linarith
    by_cases hleft : (r-l)/4≤sInf A-l
    · refine ⟨l,sInf A,le_rfl,hmid.trans hhi,hc'.trans hleft,?_⟩
      rw [Set.disjoint_left]
      intro x hx he
      have hxA : x∈A := ⟨he,hx.1.le,hx.2.le.trans (hmid.trans hhi)⟩
      exact (not_le_of_gt hx.2) (csInf_le hB hxA)
    · have hright : (r-l)/4≤r-sSup A := by linarith
      refine ⟨sSup A,r,hlo.trans hmid,le_rfl,hc'.trans hright,?_⟩
      rw [Set.disjoint_left]
      intro x hx he
      have hxA : x∈A := ⟨he,(hlo.trans hmid).trans hx.1.le,hx.2.le⟩
      exact (not_le_of_gt hx.1) (le_csSup hC hxA)
  · refine ⟨l,r,le_rfl,le_rfl,by linarith [hc'],?_⟩
    rw [Set.disjoint_left]
    intro x hx he
    exact hn ⟨x,he,hx.1.le,hx.2.le⟩

theorem choose_growth {q M ℓ : ℝ} (hq : 1<q) (hℓ : 0<ℓ) (hM : 0<M) :
    ∃ N : ℕ,2*M≤q^N*ℓ ∧ ∀ j<N,q^j*ℓ<2*M := by
  have hex : ∃ n : ℕ,2*M≤q^n*ℓ := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*M/ℓ) hq
    exact ⟨n,(div_lt_iff₀ hℓ).mp hn |>.le⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun j hj=>lt_of_not_ge (Nat.find_min hex hj)⟩

theorem agreement_porous {q a b : ℝ} (hq : 1<q) (hqa : Admissible q a)
    (hqb : Admissible q b) (hab : a<b) (ta tb : Bool) :
    UniformPorous (agreement q a b ta tb) (L q) (porosityConstant q a b) := by
  classical
  intro l r hl hlr hr
  let E := agreement q a b ta tb
  let A := E∩Icc l r
  let ℓ := r-l
  let c := porosityConstant q a b
  have hℓ : 0<ℓ := sub_pos.mpr hlr
  have hL := L_pos hq
  have hp := q_pos hq
  obtain ⟨N,hN,hNmin⟩ := choose_growth hq hℓ hL
  let P (j : ℕ) : Prop := ∃ x∈A,∃ y∈A,expansion q a ta x j≠expansion q a ta y j
  by_cases hsplit : ∃ j<N,P j
  · have hex : ∃ j,P j := by obtain ⟨j,_,hj⟩ := hsplit; exact ⟨j,hj⟩
    let j := Nat.find hex
    have hjN : j<N := by
      obtain ⟨k,hk,hP⟩ := hsplit
      exact (Nat.find_min' hex hP).trans_lt hk
    have hj : P j := Nat.find_spec hex
    have hbefore (i : ℕ) (hi : i<j) (x : ℝ) (hx : x∈A) (y : ℝ) (hy : y∈A) :
        expansion q a ta x i=expansion q a ta y i := by
      by_contra hn
      exact (Nat.find_min hex hi) ⟨x,hx,y,hy,hn⟩
    have hxy : ∃ x∈A,∃ y∈A,expansion q a ta x j=0 ∧ expansion q a ta y j=1 := by
      obtain ⟨x,hx,y,hy,hneq⟩ := hj
      rcases expansion_binary q a ta x j with hx0|hx1 <;> rcases expansion_binary q a ta y j with hy0|hy1
      · exact False.elim (hneq (hx0.trans hy0.symm))
      · exact ⟨x,hx,y,hy,hx0,hy1⟩
      · exact ⟨y,hy,x,hx,hy0,hx1⟩
      · exact False.elim (hneq (hx1.trans hy1.symm))
    obtain ⟨x,hx,y,hy,hx0,hy1⟩ := hxy
    have hxle := common_zero hx.1 hx0
    have hyge := common_one hy.1 hy1
    let X := residual q a ta x j
    let Y := residual q a ta y j
    let Q := q^j
    have hQ : 0<Q := pow_pos hp _
    have hdiff : Y-X=Q*(y-x) := residual_diff (fun i hi=>hbefore i hi x hx y hy)
    let u := x+(a-X)/Q
    let v := x+(b-X)/Q
    have hux : x≤u := by unfold u; exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hxle) hQ.le)
    have hvy : v≤y := by
      unfold v
      have hh : (b-X)/Q≤y-x := (div_le_iff₀ hQ).mpr (by nlinarith only [hdiff,hyge])
      linarith
    have huv : v-u=(b-a)/Q := by unfold u v; ring
    have hwidth : c*ℓ≤v-u := by
      have hsmall : Q*ℓ<2*L q := hNmin j hjN
      have hquant : (b-a)/(2*L q)*ℓ < (b-a)/Q := by
        apply (lt_div_iff₀ hQ).mpr
        have h1 := mul_lt_mul_of_pos_left hsmall (div_pos (sub_pos.mpr hab) (show 0<2*L q by linarith [hL]))
        have hh : (b-a)/(2*L q)*(2*L q)=b-a := div_mul_cancel₀ _ (by positivity)
        rw [hh] at h1
        nlinarith only [h1]
      rw [huv]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le).trans hquant.le
    refine ⟨u,v,hx.2.1.trans hux,hvy.trans hy.2.2,hwidth,?_⟩
    rw [Set.disjoint_left]
    intro z hz hze
    have hzA : z∈A := ⟨hze,(hx.2.1.trans hux).trans hz.1.le,hz.2.le.trans (hvy.trans hy.2.2)⟩
    have hd : residual q a ta z j-X=Q*(z-x) := residual_diff (fun i hi=>hbefore i hi x hx z hzA)
    have h1 : (a-X)/Q<z-x := by unfold u at hz; linarith [hz.1]
    have h2 : z-x<(b-X)/Q := by unfold v at hz; linarith [hz.2]
    have h1' := (div_lt_iff₀ hQ).mp h1
    have h2' := (lt_div_iff₀ hQ).mp h2
    exact agreement_avoids hze j ⟨by linarith [hd,h1'],by linarith [hd,h2']⟩
  · have hall (j : ℕ) (hj : j<N) (x y : ℝ) (hx : x∈A) (hy : y∈A) :
        expansion q a ta x j=expansion q a ta y j := by
      by_contra hn
      exact hsplit ⟨j,hj,x,hx,y,hy,hn⟩
    apply width_small_hole (M:=L q) (min_le_left _ _) hlr
    intro x hx y hy
    have hx' := residual_in hq hqa ta hx.1.1 N
    have hy' := residual_in hq hqa ta hy.1.1 N
    have hd := residual_diff (fun j hj=>hall j hj x y hx hy)
    have hQ : 0<q^N := pow_pos hp _
    have h1 : q^N*(y-x)≤L q := by linarith [hd,hx'.1,hy'.2]
    have h2 : q^N*(ℓ/2)≥L q := by linarith [hN]
    apply le_of_mul_le_mul_left _ hQ
    exact h1.trans h2

#print axioms agreement_porous
end
end Katai
