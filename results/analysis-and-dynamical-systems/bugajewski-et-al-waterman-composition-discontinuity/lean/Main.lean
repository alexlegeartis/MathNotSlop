import PositiveCor
import PathBV
import Jump
import Index
namespace Water
open Set Filter Finset
open scoped Topology
theorem common_counterexample :
    ∃ h : ℝ ≃ₜ ℝ,
      (∀ x y : ℝ, x≤y → y-x≤h y-h x ∧ h y-h x≤2*(y-x)) ∧
      ∀ α>0, Waterman (wlog α) ∧ Acts (wlog α) h ∧
        ∃ x : ℝ→ℝ, BV (wlog α) x ∧ ContinuousOn x (Icc 0 1) ∧
          (∃ C>0,∀ s t, s∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) 1 → s<t → |x t-x s|≤C*phi α (t-s)) ∧
          ∃ δ : ℕ→ℝ, (∀ j,0<δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
            (∀ j,BV (wlog α) (fun t=>x t+δ j)) ∧
            Conv (wlog α) (fun j t=>x t+δ j) x ∧
            ¬Conv (wlog α) (fun j t=>h (x t+δ j)) (fun t=>h (x t)) := by
  classical
  obtain ⟨m,hm,hc⟩:=WaterTail.choose_start cB_bounds.1 cB_bounds.2 (by norm_num : (0:ℝ)<1/100)
  let S:=WaterSlope.oddRings (U hm)
  let h:=WaterSlope.generator (slopeMeas hm)
  refine ⟨h,?_,?_⟩
  · intro x y he
    exact WaterSlope.bounds (slopeMeas hm) he
  intro α ha
  let w:=wlog α
  let b:=branch α
  let x:=path b
  have hw:=log_water ha
  have hnon : ∀ i,0≤w i := fun i=>(hw.1 i).le
  have hact : Acts w h := acts_of_locLip hw.1 (by
    intro R hR; exact ⟨2,by norm_num,fun u v _ _=>(WaterSlope.abs_bounds (slopeMeas hm) u v).2⟩)
  have hx : BV w x := path_bv ha
  have hb : ∀ n,mark n=true → b n=true := fun n hn=>branch_forced α n ((mark_iff n).mp hn)
  have J := shift_jump hm hc b hb
  choose k hk using J
  let δ : ℕ→ℝ := fun j=>((k j:ℝ)+1)*r (stage hm j).n
  have hδ (j : ℕ) : 0<δ j := (hk j).1
  have hδ' (j : ℕ) : δ j≤1/((j:ℝ)+1) := (hk j).2.1
  have hz : Tendsto δ atTop (𝓝 0) := by
    apply squeeze_zero (fun j=>(hδ j).le) hδ'
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hy (j : ℕ) : BV w (fun t=>x t+δ j) := BV_add hnon hx (V_const w (δ j)).1
  refine ⟨hw,hact,x,hx,path_cont _,?_ ,δ,hδ,hz,hy,?_ ,?_⟩
  · obtain ⟨C,hC,H⟩:=modulus ha
    exact ⟨C,hC,fun s t hs ht hlt=>H s t hs ht hlt⟩
  · unfold Conv
    have e (j : ℕ) : (fun t=>x t+δ j-x t)=(fun _=>δ j) := by funext t; ring
    have E : (fun j=>N w (fun t=>x t+δ j-x t))=δ := by
      funext j
      rw [e,N,(V_const w (δ j)).2]
      simp [abs_of_pos (hδ j)]
    rw [E]
    exact hz
  · intro H
    obtain ⟨c,hc0,HC⟩:=crit_lower ha
    have lower (j : ℕ) : (95/100)*c≤N w (fun t=>h (x t+δ j)-h (x t)) := by
      let n:=(stage hm j).n
      let y:=fun t=>x t+δ j
      let D:=fun t=>h (y t)-h (x t)
      have hd : BV w D := BV_sub hnon (hact y (hy j)) (hact x hx)
      have HV:=le_V hd (gridFam b n)
      have HJ := (hk j).2.2
      change (95/100)*(P b n:ℝ)*r n≤∑ i∈range (P b n), |D ((gridFam b n).b i)-D ((gridFam b n).a i)| at HJ
      have HW : w (P b n)* (∑ i∈range (P b n), |D ((gridFam b n).b i)-D ((gridFam b n).a i)|) ≤ total w D (gridFam b n) := by
        unfold total; rw [mul_sum]
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hw.2.1 (mem_range.mp hi).le) (abs_nonneg _)
      calc
        _ ≤ (95/100)*((P b n:ℝ)*r n*w (P b n)) := mul_le_mul_of_nonneg_left (HC n) (by norm_num)
        _ = w (P b n)*((95/100)*(P b n:ℝ)*r n) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left HJ (hnon _)).trans (HW.trans (HV.trans (le_add_of_nonneg_left (abs_nonneg _))))
    have HH : (95/100)*c≤(0:ℝ) := ge_of_tendsto H (Eventually.of_forall lower)
    linarith
end Water

#print axioms Water.common_counterexample
#print axioms Water.point_cont
#print axioms Water.proper_positive
#print axioms Water.bounded_positive

#print axioms Water.logDouble
#print axioms Water.E_null
#print axioms Water.shift_jump
#print axioms Water.path_bv
