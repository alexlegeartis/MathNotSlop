import Schedule
import FloorShift
import Generator
import Scale
namespace Water
open Set Filter Finset MeasureTheory
open scoped ENNReal Topology
noncomputable section
open Classical
def gridFam (b : ℕ→Bool) (n : ℕ) : Fam (P b n) where
  a:=fun i=>(i:ℝ)/P b n
  b:=fun i=>((i:ℝ)+1)/P b n
  ha:=fun _ _=>by positivity
  hab:=fun i hi=>div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  hb:=fun i hi=>(div_le_one (by exact_mod_cast P_pos b n)).mpr (by exact_mod_cast (show i+1≤P b n by omega))
  apart:=by
    intro i hi j hj hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hp : 0<(P b n:ℝ) := by exact_mod_cast P_pos b n
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
      exact (not_lt_of_ge ((ht1.2.le).trans (div_le_div_of_nonneg_right h' hp.le))) ht2.1
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      exact (not_lt_of_ge ((ht2.2.le).trans (div_le_div_of_nonneg_right h' hp.le))) ht1.1
def center (b : ℕ→Bool) (n i : ℕ) := (lo b n i:ℝ)*r n
theorem grid_val (b : ℕ→Bool) (n i : ℕ) (hi : i<P b n) :
    (path b ((gridFam b n).a i)=center b n i ∧ path b ((gridFam b n).b i)=center b n i+r n) ∨
    (path b ((gridFam b n).b i)=center b n i ∧ path b ((gridFam b n).a i)=center b n i+r n) := by
  change (path b ((i:ℝ)/P b n)=center b n i ∧ path b (((i:ℝ)+1)/P b n)=center b n i+r n) ∨ _
  have E1:=path_grid b n i hi.le
  have E2:=path_grid b n (i+1) (by omega)
  push_cast at E2
  change path b ((i:ℝ)/P b n)=(node b n i:ℝ)*r n at E1
  dsimp only [gridFam]
  rw [E1,E2]
  unfold center lo
  rcases adj b n i hi with h|h
  · rw [min_eq_left (by omega),h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; exact Or.inl ⟨rfl,rfl⟩
  · rw [min_eq_right (by omega),h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; exact Or.inr ⟨rfl,rfl⟩
theorem inc_mass {S : Set ℝ} (hS : MeasurableSet S) (b : ℕ→Bool) (n i k : ℕ)
    (hi : i<P b n) :
    let δ:=((k:ℝ)+1)*r n
    let D:=fun t=>WaterSlope.h S (path b t+δ)-WaterSlope.h S (path b t)
    |D ((gridFam b n).b i)-D ((gridFam b n).a i)| =
      |volume.real (WaterSlope.cell (center b n i) (r n) k∩S)-
        volume.real (Ioc (center b n i) (center b n i+r n)∩S)| := by
  let δ:=((k:ℝ)+1)*r n
  let a:=center b n i
  have e1 : a≤a+r n := le_add_of_nonneg_right (r_pos n).le
  have e2 : a+δ≤a+r n+δ := by linarith
  have H1 := WaterSlope.diff hS e1
  have H2 := WaterSlope.diff hS e2
  have hh : WaterSlope.h S (a+r n+δ)-WaterSlope.h S (a+r n)-
      (WaterSlope.h S (a+δ)-WaterSlope.h S a) =
      volume.real (Ioc (a+δ) (a+r n+δ)∩S)-volume.real (Ioc a (a+r n)∩S) := by linarith
  rcases grid_val b n i hi with ⟨ha,hb⟩|⟨hb,ha⟩
  · dsimp only
    rw [ha,hb]
    change |WaterSlope.h S (a+r n+δ)-WaterSlope.h S (a+r n)-
      (WaterSlope.h S (a+δ)-WaterSlope.h S a)|=_
    rw [hh]; rfl
  · dsimp only
    rw [ha,hb,abs_sub_comm]
    change |WaterSlope.h S (a+r n+δ)-WaterSlope.h S (a+r n)-
      (WaterSlope.h S (a+δ)-WaterSlope.h S a)|=_
    rw [hh]; rfl
theorem shift_jump {m : ℕ} (hm : 0<m) (hc : cB^m/(1-cB)<1/100)
    (b : ℕ→Bool) (hb : ∀ n,mark n=true→b n=true) (j : ℕ) :
    ∃ k : ℕ, let n:=(stage hm j).n
      let δ:=((k:ℝ)+1)*r n
      let S:=WaterSlope.oddRings (U hm)
      let D:=fun t=>WaterSlope.h S (path b t+δ)-WaterSlope.h S (path b t)
      0<δ ∧ δ≤1/((j:ℝ)+1) ∧
        (∑ i∈range (P b n), |D ((gridFam b n).b i)-D ((gridFam b n).a i)|)≥(95/100)*(P b n:ℝ)*r n := by
  let st:=stage hm j
  let n:=st.n
  let S:=WaterSlope.oddRings (U hm)
  let a:=center b n
  have hS : MeasurableSet S := slopeMeas hm
  have hU := oddMass hm j
  have hfin : volume (U hm (2*j+1))≠∞ := ne_top_of_lt hU
  have hUreal : volume.real (U hm (2*j+1))≤st.eps.val/100 := by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (by have := st.eps.property; positivity) hU.le
  obtain ⟨k,hk,hk',hOverlap⟩:=WaterSlope.small_shift a (r_pos n) st.grid_eps (P b n) (U hm (2*j+1)) (Umeas hm _) hfin hUreal
  let δ:=((k:ℝ)+1)*r n
  let D:=fun t=>WaterSlope.h S (path b t+δ)-WaterSlope.h S (path b t)
  refine ⟨k,hk,hk'.trans st.eps_small,?_⟩
  change _≤∑ i∈range (P b n), |D ((gridFam b n).b i)-D ((gridFam b n).a i)|
  have hgood := good_frac b hb hm hc n
  unfold avg at hgood
  have hg := (le_div_iff₀ (show 0<(P b n:ℝ) by exact_mod_cast P_pos b n)).mp hgood
  have hnext:=nextMass hm j
  have hfinNext : volume (U hm (2*j+2))≠∞ := ne_top_of_lt hnext
  have hNextreal : volume.real (U hm (2*j+2))≤r n/100 := by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (by have := r_pos n; positivity) hnext.le
  have point : ∀ i∈range (P b n),
      (99/100:ℝ)*r n*(if safe m n (lo b n i) then 1 else 0) ≤
      |D ((gridFam b n).b i)-D ((gridFam b n).a i)|+
      volume.real (WaterSlope.cell (a i) (r n) k∩U hm (2*j+1)) := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hsafe : safe m n (lo b n i)
    · rw [if_pos hsafe,mul_one]
      let I:=Ioc (a i) (a i+r n)
      let J:=WaterSlope.cell (a i) (r n) k
      have hI : I⊆U hm (2*j+1) := by
        have H:=safe_in_odd hm j (lo b n i) (lo_bound b n i hi') hsafe
        simpa [I,a,center,add_mul] using H
      have hJ : J⊆U hm (2*j) := by
        have H:=safe_shift_even hm j (lo b n i) (lo_bound b n i hi') hsafe hk.le hk'
        exact H
      have hIi : volume I≠∞ := measure_Ioc_lt_top.ne
      have hJj : volume J≠∞ := measure_Ioc_lt_top.ne
      have hIlen : volume.real I=r n := by
        change volume.real (Ioc (a i) (a i+r n))=r n
        rw [Real.volume_real_Ioc_of_le (by linarith [r_pos n])]
        ring
      have hc0 := WaterSlope.contrast (U hm) (Uanti hm) j I J hI hJ hIi hJj
      rw [hIlen] at hc0
      have hIbound : volume.real (I∩U hm (2*j+2))≤r n/100 :=
        (measureReal_mono Set.inter_subset_right hfinNext).trans hNextreal
      have hM := inc_mass hS b n i k hi'
      change |D ((gridFam b n).b i)-D ((gridFam b n).a i)|=|volume.real (J∩S)-volume.real (I∩S)| at hM
      have hAbs := neg_abs_le (volume.real (J∩S)-volume.real (I∩S))
      change _≤|D ((gridFam b n).b i)-D ((gridFam b n).a i)|+volume.real (J∩U hm (2*j+1))
      linarith
    · rw [if_neg hsafe,mul_zero]
      exact add_nonneg (abs_nonneg _) measureReal_nonneg
  have Hsum := sum_le_sum (s:=range (P b n)) point
  rw [←mul_sum,sum_add_distrib] at Hsum
  have Hgood := mul_le_mul_of_nonneg_left hg (by have := r_pos n; positivity : 0≤(99/100:ℝ)*r n)
  have hpr : 0≤(P b n:ℝ)*r n := mul_nonneg (Nat.cast_nonneg _) (r_pos n).le
  nlinarith
end
end Water
