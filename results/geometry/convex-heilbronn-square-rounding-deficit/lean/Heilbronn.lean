import LiftedLower
import UpperCompleted

namespace OSP.HeilbronnRounding
open scoped BigOperators

def InUnitSquare {n : ℕ} (v : Fin n→ℝ×ℝ) : Prop :=
  ∀ i, (v i).1∈Set.Icc 0 1 ∧ (v i).2∈Set.Icc 0 1

/-- Diamond specialization of the perimeter and cyclic direction properties
in the proof of D. Trela, arXiv:2611.33233, Theorem 2.2. -/
def TrelaDiamondDirections : Prop :=
  ∀ n : ℕ, ∀ (_ : NeZero n), ∀ v : Fin n→ℝ×ℝ, 3≤n →
    StrictPosition v → CounterclockwiseEdges v → InUnitSquare v →
    ∃ t l : ℕ→ℝ, 0≤t 0 ∧ t n=t 0+4 ∧ MonotoneOn t (Set.Icc 0 n) ∧
      (∀ i<n,t (i+1)<t i+2) ∧ (∀ i<n,0<l i) ∧
      (∑ i∈Finset.range n,l i)≤4 ∧
      ∀ i : Fin n, difference (v (i+1)) (v i) =
        (l i.val*(phase (t i.val)).1,l i.val*(phase (t i.val)).2)

def admissible (n : ℕ) [NeZero n] : Set ℝ :=
  {m | ∃ v : Fin n→ℝ×ℝ, StrictPosition v ∧ CounterclockwiseEdges v ∧ InUnitSquare v ∧
    ∀ i j k, i≠j → i≠k → j≠k → m≤triangleArea (v i) (v j) (v k)}

noncomputable def optimum (n : ℕ) [NeZero n] : ℝ := sSup (admissible n)

lemma successive_distinct {n : ℕ} [NeZero n] (hn : 3≤n) (i : Fin n) :
    i≠i+1 ∧ i≠i+1+1 ∧ i+1≠i+1+1 := by
  have one_ne : (1 : Fin n) ≠ 0 := by
    intro H
    have J := congrArg Fin.val H
    simpa [Fin.val_one,Nat.mod_eq_of_lt (show 1<n by omega)] using J
  have two_ne : (1 : Fin n)+1 ≠ 0 := by
    intro H
    have J := congrArg Fin.val H
    simpa [Fin.add_def,Nat.mod_eq_of_lt (show 1<n by omega),
      Nat.mod_eq_of_lt (show 2<n by omega)] using J
  refine ⟨?_,?_,?_⟩
  · intro H
    exact one_ne (add_left_cancel (show i+1=i+0 by simpa using H.symm))
  · intro H
    rw [add_assoc] at H
    exact two_ne (add_left_cancel (show i+(1+1)=i+0 by simpa using H.symm))
  · intro H
    exact one_ne (add_left_cancel (show (i+1)+1=(i+1)+0 by simpa using H.symm))

theorem admissible_gap (Hdiamond : TrelaDiamondDirections) {n : ℕ} [NeZero n]
    (hn : 16≤n) (hnd : ¬4∣n) {m : ℝ} (had : m∈admissible n) :
    1/(1225*(n:ℝ)^2)≤1-(n:ℝ)^3*m/32 := by
  have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  by_cases hM : 0≤m
  · obtain ⟨v,hS,hC,hU,hAll⟩ := had
    obtain ⟨t,l,ht0,htn,hmono,hshort,hl,hL,hedge⟩ :=
      Hdiamond n inferInstance v (by omega) hS hC hU
    have edgeLift (i : Fin n) : difference (v ((i+1)+1)) (v (i+1))=
        (l (i+1).val*(phase (t (i.val+1))).1,l (i+1).val*(phase (t (i.val+1))).2) := by
      have E : (i+1).val=(i.val+1)%n := by
        simp [Fin.add_def,Nat.mod_eq_of_lt (show 1<n by omega)]
      by_cases hh : i.val+1<n
      · rw [hedge,E,Nat.mod_eq_of_lt hh]
      · have K : i.val+1=n := by have := i.isLt; omega
        have J : (i+1).val=0 := by rw [E,K,Nat.mod_self]
        rw [hedge,J,K,htn,phase_period ht0]
    have det (i : Fin n) :
        cross (difference (v (i+1)) (v i)) (difference (v ((i+1)+1)) (v (i+1))) =
        l i.val*l (i+1).val*cross (phase (t i.val)) (phase (t (i.val+1))) := by
      -- Express each edge once to avoid rewriting cyclic subterms.
      have a := hedge i
      have b := edgeLift i
      rw [a,b]
      unfold cross
      simp
      ring
    have qpos (i : Fin n) :
        0<l i.val*l (i+1).val*cross (phase (t i.val)) (phase (t (i.val+1))) := by
      have J := successive_distinct (by omega) i
      have P := hC i ((i+1)+1) J.2.1.symm J.2.2.symm
      have E (x y z : ℝ×ℝ) : cross (difference y x) (difference z x) =
          cross (difference y x) (difference z y) := by
        unfold cross difference; simp; ring
      rw [E,det] at P
      exact P
    have hq (i : ℕ) (hi : i<n) : 0≤cross (phase (t i)) (phase (t (i+1))) := by
      let j : Fin n := ⟨i,hi⟩
      exact (pos_of_mul_pos_right (qpos j) (mul_nonneg (hl _ j.isLt).le (hl _ (j+1).isLt).le)).le
    refine gap_from_lifted_ears t l hnd ht0 htn hmono hshort (fun i hi=>(hl i hi).le) hL hq hM ?_
    intro i
    have J := successive_distinct (by omega) i
    have A := hAll i (i+1) (i+1+1) J.1 J.2.1 J.2.2
    rw [ear_area_eq,det,abs_of_pos (qpos i)] at A
    linarith only [A]
  · have n1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have H : (1:ℝ)/(1225*(n:ℝ)^2)≤1 := (div_le_iff₀ (by positivity)).2
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr n1) (show 0≤(n:ℝ)+1 by positivity)])
    have J : (n:ℝ)^3*m/32≤0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hM)) (by norm_num)
    exact H.trans (by linarith only [J])

theorem heilbronn_rounding_deficit (Trela_lem_2_1 : TrelaEarMinimum)
    (Trela_thm_2_2_diamond : TrelaDiamondDirections)
    (n : ℕ) [NeZero n] (hn : 16≤n) (hnd : ¬4∣n) :
    let C := optimum n
    (1/(1225*(n:ℝ)^2)≤1-(n:ℝ)^3*C/32) ∧ (1-(n:ℝ)^3*C/32≤896/(n:ℝ)^2) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let A := 32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2
  obtain ⟨v,hv,hS,hC,hE⟩ := unit_square_strict_grid_with_ears n hn
  have Had : A∈admissible n := by
    obtain ⟨i,hi⟩ := Trela_lem_2_1 n inferInstance v (by omega) hS hC
    refine ⟨v,hS,hC,hv,fun j k l hjk hjl hkl => ?_⟩
    have H := hi j k l hjk hjl hkl
    rw [ear_area_eq] at H
    exact (hE i).trans ((div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)).trans H)
  have hcoef : 0<(n:ℝ)^3/32 := by positivity
  let U := (1-1/(1225*(n:ℝ)^2))/((n:ℝ)^3/32)
  have bound : ∀ m∈admissible n,m≤U := by
    intro m hm
    apply (le_div_iff₀ hcoef).2
    have H := admissible_gap Trela_thm_2_2_diamond hn hnd hm
    linarith only [H,show m*((n:ℝ)^3/32)=(n:ℝ)^3*m/32 by ring]
  have hsup : optimum n≤U := csSup_le ⟨A,Had⟩ bound
  have hA : A≤optimum n := le_csSup ⟨U,bound⟩ Had
  refine ⟨?_,construction_endpoint hn' hA⟩
  have J := (le_div_iff₀ hcoef).mp hsup
  linarith only [J,show optimum n*((n:ℝ)^3/32)=(n:ℝ)^3*optimum n/32 by ring]

#print axioms heilbronn_rounding_deficit
end OSP.HeilbronnRounding
