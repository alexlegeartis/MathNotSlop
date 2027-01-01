import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open Filter Set Finset
open scoped Topology
namespace Covariogram

noncomputable section

def rightSlope (a b : ℝ) : ℝ := if a=0 then |b| else if 0<a then b else -b

theorem rightSlope_jump (a b : ℝ) :
    rightSlope a b+rightSlope a (-b) = if a=0 then 2*|b| else 0 := by
  by_cases ha : a=0
  · simp [rightSlope,ha,abs_neg]; ring
  · by_cases hp : 0<a <;> simp [rightSlope,ha,hp]

theorem abs_right_deriv (a b : ℝ) :
    HasDerivWithinAt (fun t : ℝ => |a+t*b|) (rightSlope a b) (Ici 0) 0 := by
  by_cases ha : a=0
  · subst a
    have hh : HasDerivAt (fun t : ℝ => t*|b|) |b| 0 := by
      simpa using (hasDerivAt_id' (x:=(0:ℝ))).mul_const |b|
    rw [rightSlope,if_pos rfl]
    apply hh.hasDerivWithinAt.congr_of_mem
    · intro t ht
      rw [zero_add,abs_mul,abs_of_nonneg ht]
    · exact (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _))
  · have hh : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
      convert (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id' (x:=(0:ℝ))).mul_const b) using 1 <;> first | rfl | simp [Pi.add_def]
    have hc : Tendsto (fun t : ℝ => a+t*b) (𝓝 (0:ℝ)) (𝓝 a) := by
      simpa using (show ContinuousAt (fun t : ℝ => a+t*b) 0 from by fun_prop).tendsto
    by_cases hp : 0<a
    · rw [rightSlope,if_neg ha,if_pos hp]
      apply hh.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      · have he := hc.mono_left (show 𝓝[Ici (0:ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
        exact (he.eventually (Ioi_mem_nhds hp)).mono fun _ ht => abs_of_pos ht
      · exact (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _))
    · have hneg : a<0 := lt_of_le_of_ne (le_of_not_gt hp) ha
      rw [rightSlope,if_neg ha,if_neg hp]
      apply hh.neg.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      · have he := hc.mono_left (show 𝓝[Ici (0:ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
        exact (he.eventually (Iio_mem_nhds hneg)).mono fun _ ht => abs_of_neg ht
      · exact (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def absRow (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ) (x : V) (i : ι) :=
  ∑ j, D i j*|L j x|

def absQuad (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ) (x : V) :=
  ∑ i, ∑ j, D i j*|L i x| * |L j x|

theorem quad_deriv_zero (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ)
    (hs : ∀ i j,D i j=D j i) (hquad : ∀ x, absQuad L D x=0) (x w : V) :
    (∑ i, rightSlope (L i x) (L i w)*absRow L D x i)=0 := by
  let a := fun i => |L i x|
  let r := fun i => rightSlope (L i x) (L i w)
  let f := fun t : ℝ => ∑ i, ∑ j, D i j*(|L i x+t*L i w| * |L j x+t*L j w|)
  have hd : HasDerivWithinAt f
      (∑ i, ∑ j, D i j*(r i*a j+a i*r j)) (Ici 0) 0 := by
    unfold f
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.fun_sum
    intro j _
    have hi := abs_right_deriv (L i x) (L i w)
    have hj := abs_right_deriv (L j x) (L j w)
    convert ((hi.mul hj).const_mul (D i j)) using 1 <;> first | rfl | simp [a,r] | ring
  have hf : f=(fun _ : ℝ => (0:ℝ)) := by
    funext t
    have h := hquad (x+t•w)
    unfold f absQuad at *
    simpa [map_add,map_smul,smul_eq_mul,mul_assoc] using h
  have hd0 : HasDerivWithinAt f 0 (Ici 0) 0 := by
    rw [hf]
    exact hasDerivWithinAt_const 0 (Ici 0) 0
  have hsum : (∑ i, ∑ j, D i j*(r i*a j+a i*r j))=0 :=
    (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hd0.derivWithin (uniqueDiffWithinAt_Ici _))
  have heq : (∑ i, ∑ j, D i j*(r i*a j+a i*r j)) =
      2*(∑ i, r i*absRow L D x i) := by
    have hsplit : (∑ i, ∑ j,D i j*(r i*a j+a i*r j)) =
        (∑ i, ∑ j,D i j*(r i*a j))+(∑ i, ∑ j,D i j*(a i*r j)) := by
      simp only [mul_add,sum_add_distrib]
    have hsym : (∑ i, ∑ j,D i j*(a i*r j)) = ∑ i, ∑ j,D i j*(r i*a j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hs j i]
      ring
    have hrow : (∑ i, ∑ j,D i j*(r i*a j)) = ∑ i,r i*absRow L D x i := by
      apply sum_congr rfl
      intro i _
      rw [absRow,mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [a]
      ring
    rw [hsplit,hsym,hrow]
    ring
  rw [heq] at hsum
  change (∑ i, r i*absRow L D x i)=0
  linarith

theorem absRow_at_single_zero (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ)
    (hs : ∀ i j,D i j=D j i) (hquad : ∀ x, absQuad L D x=0)
    (i : ι) (x w : V) (hi : L i x=0) (hoth : ∀ j≠i,L j x≠0) (hw : L i w≠0) :
    absRow L D x i=0 := by
  have hp := quad_deriv_zero L D hs hquad x w
  have hm := quad_deriv_zero L D hs hquad x (-w)
  have heq : (∑ j,(rightSlope (L j x) (L j w)+rightSlope (L j x) (-L j w))*absRow L D x j)=0 := by
    simp only [add_mul,sum_add_distrib]
    rw [hp,show (∑ j,rightSlope (L j x) (-L j w)*absRow L D x j)=0 by simpa using hm,add_zero]
  simp_rw [rightSlope_jump] at heq
  have hsum : (∑ j,(if L j x=0 then 2*|L j w| else 0)*absRow L D x j) =
      (2*|L i w|)*absRow L D x i := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hh : (∑ j∈univ.erase i,(if L j x=0 then 2*|L j w| else 0)*absRow L D x j)=0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := (mem_erase.mp hj).1
      rw [if_neg (hoth j hj'),zero_mul]
    rw [hh,zero_add,hi,if_pos rfl]
  rw [hsum] at heq
  exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hw))

/-- A finite family of nonzero linear forms on a subspace can be avoided
    simultaneously. The induction perturbs within the subspace. -/
theorem avoid_finite (L : ι→V→L[ℝ] ℝ) (S : Submodule ℝ V) (I : Finset ι)
    (h : ∀ i∈I,∃ x∈S,L i x≠0) : ∃ x∈S,∀ i∈I,L i x≠0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,S.zero_mem,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨x,hx,hxI⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    by_cases hx' : L i x=0
    · obtain ⟨y,hy,hyi⟩ := h i (mem_insert_self _ _)
      have hh : ∀ j∈I, ∀ᶠ t : ℝ in 𝓝 (0:ℝ), L j (x+t•y)≠0 := by
        intro j hj
        have hc : Tendsto (fun t : ℝ => L j (x+t•y)) (𝓝 0) (𝓝 (L j x)) := by
          simpa using (show ContinuousAt (fun t : ℝ => L j (x+t•y)) 0 from by fun_prop).tendsto
        exact hc.eventually (isOpen_ne.mem_nhds (hxI j hj))
      have hev := (eventually_all_finset I).mpr hh
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
      obtain ⟨t,ht,htI⟩ := (hpos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨x+t•y,S.add_mem hx (S.smul_mem t hy),fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · rw [map_add,map_smul,smul_eq_mul,hx',zero_add]
        exact mul_ne_zero ht.ne' hyi
      · exact htI j hj
    · exact ⟨x,hx,fun j hj => by rcases mem_insert.mp hj with rfl|hj; exact hx';exact hxI j hj⟩

/-- Linear form i stays nonzero as a functional; any other form does
    not vanish identically on its kernel. -/
def PairSeparate (L : ι→V→L[ℝ] ℝ) : Prop :=
  (∀ i,∃ x,L i x≠0) ∧ ∀ i j,i≠j → ∃ x,L i x=0 ∧ L j x≠0

def TripleSeparate (L : ι→V→L[ℝ] ℝ) : Prop :=
  ∀ i j k,i≠j → i≠k → j≠k → ∃ x,L i x=0 ∧ L j x=0 ∧ L k x≠0

theorem absRow_on_kernel (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ)
    (hs : ∀ i j,D i j=D j i) (hquad : ∀ x, absQuad L D x=0)
    (hpair : PairSeparate L) (i : ι) (x : V) (hx : L i x=0) :
    absRow L D x i=0 := by
  let S := (L i).toLinearMap.ker
  have hsep : ∀ j∈(univ.erase i : Finset ι),∃ y∈S,L j y≠0 := by
    intro j hj
    obtain ⟨y,hy,hy'⟩ := hpair.2 i j (Ne.symm (mem_erase.mp hj).1)
    exact ⟨y,hy,hy'⟩
  obtain ⟨y,hy,havoid⟩ := avoid_finite L S (univ.erase i) hsep
  have hyi : L i y=0 := hy
  obtain ⟨w,hw⟩ := hpair.1 i
  have hav : ∀ j∈(univ.erase i : Finset ι), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), L j (x+t•y)≠0 := by
    intro j hj
    by_cases hjz : L j x=0
    · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin] with t ht
      rw [map_add,map_smul,smul_eq_mul,hjz,zero_add]
      exact mul_ne_zero ht.ne' (havoid j hj)
    · have hh : Tendsto (fun t : ℝ => L j (x+t•y)) (𝓝 0) (𝓝 (L j x)) := by
        simpa using (show ContinuousAt (fun t : ℝ => L j (x+t•y)) 0 from by fun_prop).tendsto
      exact (hh.mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds hjz)
  have hev := (eventually_all_finset (univ.erase i)).mpr hav
  have hzero : (fun t : ℝ => absRow L D (x+t•y) i) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [hev] with t ht
    apply absRow_at_single_zero L D hs hquad i (x+t•y) w
    · simp [hx,hyi]
    · intro j hj; exact ht j (mem_erase.mpr ⟨hj,mem_univ _⟩)
    · exact hw
  have hlim : Tendsto (fun t : ℝ => absRow L D (x+t•y) i) (𝓝[>] 0) (𝓝 (absRow L D x i)) := by
    have hh : ContinuousAt (fun t : ℝ => absRow L D (x+t•y) i) 0 := by unfold absRow; fun_prop
    have hh' : Tendsto (fun t : ℝ => absRow L D (x+t•y) i) (𝓝 0)
      (𝓝 (absRow L D x i)) := by simpa using hh.tendsto
    exact hh'.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

theorem row_deriv_zero (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ) (i : ι)
    (h : ∀ x,L i x=0 → absRow L D x i=0) (x w : V) (hx : L i x=0) (hw : L i w=0) :
    (∑ j,D i j*rightSlope (L j x) (L j w))=0 := by
  let f := fun t : ℝ => ∑ j,D i j*|L j x+t*L j w|
  have hd : HasDerivWithinAt f (∑ j,D i j*rightSlope (L j x) (L j w)) (Ici 0) 0 := by
    unfold f
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact (abs_right_deriv (L j x) (L j w)).const_mul _
  have hf : f=(fun _ : ℝ => (0:ℝ)) := by
    funext t
    have hh := h (x+t•w) (by simp [hx,hw])
    simpa [f,absRow,map_add,map_smul,smul_eq_mul] using hh
  have hd0 : HasDerivWithinAt f 0 (Ici 0) 0 := by
    rw [hf]
    exact hasDerivWithinAt_const 0 (Ici 0) 0
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hd0.derivWithin (uniqueDiffWithinAt_Ici _))

/-- The nonparallel and triple-separation hypotheses force all off-diagonal
    coefficients of the identically zero absolute quadratic form to vanish. -/
theorem recover_offdiag (L : ι→V→L[ℝ] ℝ) (D : ι→ι→ℝ)
    (hs : ∀ i j,D i j=D j i) (hquad : ∀ x, absQuad L D x=0)
    (hpair : PairSeparate L) (htriple : TripleSeparate L) {i j : ι} (hij : i≠j) :
    D i j=0 := by
  let S := (L i).toLinearMap.ker ⊓ (L j).toLinearMap.ker
  let I : Finset ι := (univ.erase i).erase j
  have hsep : ∀ k∈I,∃ x∈S,L k x≠0 := by
    intro k hk
    have hk' := mem_erase.mp hk
    have hk'' := mem_erase.mp hk'.2
    obtain ⟨x,hxi,hxj,hxk⟩ := htriple i j k hij hk''.1.symm hk'.1.symm
    exact ⟨x,⟨hxi,hxj⟩,hxk⟩
  obtain ⟨x,hx,havoid⟩ := avoid_finite L S I hsep
  have hxi : L i x=0 := hx.1
  have hxj : L j x=0 := hx.2
  obtain ⟨w,hwi,hwj⟩ := hpair.2 i j hij
  have hrow := absRow_on_kernel L D hs hquad hpair i
  have hp := row_deriv_zero L D i hrow x w hxi hwi
  have hm := row_deriv_zero L D i hrow x (-w) hxi (by simp [hwi])
  have heq : (∑ k,D i k*(rightSlope (L k x) (L k w)+rightSlope (L k x) (-L k w)))=0 := by
    simp only [mul_add,sum_add_distrib]
    rw [hp,show (∑ k,D i k*rightSlope (L k x) (-L k w))=0 by simpa using hm,add_zero]
  simp_rw [rightSlope_jump] at heq
  have hsum : (∑ k,D i k*(if L k x=0 then 2*|L k w| else 0))=D i j*(2*|L j w|) := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hjmem : j∈(univ.erase i : Finset ι) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [← sum_erase_add _ _ hjmem]
    have hh : (∑ k∈I,D i k*(if L k x=0 then 2*|L k w| else 0))=0 := by
      apply sum_eq_zero
      intro k hk
      rw [if_neg (havoid k hk),mul_zero]
    change (∑ k∈I,D i k*(if L k x=0 then 2*|L k w| else 0))+
      D i j*(if L j x=0 then 2*|L j w| else 0)+D i i*(if L i x=0 then 2*|L i w| else 0)=_
    rw [hh,hxj,hxi,hwi]
    simp
  rw [hsum] at heq
  exact (mul_eq_zero.mp heq).resolve_right (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hwj))

end
end Covariogram
