import Core
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Bases

open Set Filter Topology TopologicalSpace
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι κ : Type*}
def J (b : Module.Basis κ ℝ (ι→ℝ)) (a : E ι) (i : κ) := L (b i) a
lemma J_cont (b : Module.Basis κ ℝ (ι→ℝ)) : Continuous (J b) :=
  continuous_pi fun i => L_cont (b i)
lemma basis_repr_L (b : Module.Basis κ ℝ (ι→ℝ)) (c : ι→ℝ) (a : E ι) :
    L c a = ∑ i ∈ (b.repr c).support, b.repr c i * J b a i := by
  classical
  have H := b.linearCombination_repr c
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at H
  change B ι (raw a) c = _
  calc
    _ = B ι (raw a) (∑ i∈(b.repr c).support,b.repr c i • b i) := congrArg (B ι (raw a)) H.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_smul,smul_eq_mul,J,L]
      rfl

lemma J_inducing (b : Module.Basis κ ℝ (ι→ℝ)) : IsInducing (J b) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp (J_cont b)) ?_⟩
  let T : TopologicalSpace (E ι) := TopologicalSpace.induced (J b) Pi.topologicalSpace
  have h : @Continuous (E ι) (E ι) T (WeakBilin.instTopologicalSpace (B ι)) id := by
    refine @WeakBilin.continuous_of_continuous_eval (E ι) ℝ (ι→₀ℝ) (ι→ℝ) _ _ _ _ _ _ (B ι) T id ?_
    intro c
    change @Continuous (E ι) ℝ T inferInstance (L c)
    have hJ : @Continuous (E ι) (κ→ℝ) T inferInstance (J b) := continuous_induced_dom
    have H (i : κ) : @Continuous (E ι) ℝ T inferInstance (fun a => J b a i) :=
      (continuous_apply i).comp hJ
    have hEq : L c = fun a => ∑ i∈(b.repr c).support,b.repr c i * J b a i :=
      funext (basis_repr_L b c)
    rw [hEq]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (H i))
  have H := continuous_iff_le_induced.mp h
  change T ≤ WeakBilin.instTopologicalSpace (B ι)
  simpa only [induced_id] using H

def Tfin (b : Module.Basis κ ℝ (ι→ℝ)) (s : Finset κ) :
    (ι→₀ℝ) →ₗ[ℝ] (s→ℝ) := LinearMap.pi (fun i => (B ι).flip (b i.val))
lemma Tfin_apply (b : Module.Basis κ ℝ (ι→ℝ)) (s : Finset κ) (a : ι→₀ℝ) (i : s) :
    Tfin b s a i = J b (weak a) i.val := rfl
lemma Tfin_surj (b : Module.Basis κ ℝ (ι→ℝ)) (s : Finset κ) :
    Function.Surjective (Tfin b s) := by
  classical
  let T := Tfin b s
  by_contra hn
  have hlt : LinearMap.range T < ⊤ := lt_top_iff_ne_top.mpr (fun h => hn (LinearMap.range_eq_top.mp h))
  obtain ⟨φ,hφ,hker⟩ := (LinearMap.range T).exists_le_ker_of_lt_top hlt
  let c : s→ℝ := fun i => φ (Pi.single i 1)
  have he (x : s→ℝ) : φ x = ∑ i : s, c i*x i := by
    have H : x = ∑ i : s, x i • (Pi.single i (1:ℝ)) := by
      ext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    conv_lhs => rw [H]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [c,smul_eq_mul,mul_comm]
  have relation : ∑ i : s, c i • b i.val = (0 : ι→ℝ) := by
    ext α
    have hh : φ (T (Finsupp.single α 1)) = 0 := hker ⟨_,rfl⟩
    rw [he] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have H (i : s) : T (Finsupp.single α 1) i = b i.val α := by
      rw [Tfin_apply]
      simp [J,L_single]
    simpa only [H] using hh
  have hind := b.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective
  have hz : ∀ i : s, c i=0 := (Fintype.linearIndependent_iff.mp hind) c relation
  apply hφ
  ext x
  simp [he,hz]
lemma J_dense (b : Module.Basis κ ℝ (ι→ℝ)) : DenseRange (J b) := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  let base := isTopologicalBasis_pi (X:=fun _ : κ => ℝ) (fun _ => isTopologicalBasis_opens)
  obtain ⟨V,⟨O,s,ho,rfl⟩,hxV,hVU⟩ := base.exists_subset_of_mem_open hx hU
  obtain ⟨a,ha⟩ := Tfin_surj b s (fun i : s => x i.val)
  have hmem : J b (weak a) ∈ (s : Set κ).pi O := by
    intro i hi
    have e : J b (weak a) i = x i := congrFun ha ⟨i,hi⟩
    rw [e]
    exact hxV i hi
  exact ⟨J b (weak a),⟨hVU hmem, mem_range_self _⟩⟩

def CCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set (Set X), (∀ U∈S, IsOpen U ∧ U.Nonempty) → S.PairwiseDisjoint id → S.Countable
lemma dense_inducing_CCC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X→Y) (hi : IsInducing f) (hd : DenseRange f) (hc : CCC Y) : CCC X := by
  classical
  intro S hs hdis
  have ex (U : S) : ∃ V : Set Y, IsOpen V ∧ (U.val : Set X) = f ⁻¹' V :=
    by
      obtain ⟨V,hV,e⟩ := hi.isOpen_iff.mp (hs U.val U.property).1
      exact ⟨V,hV,e.symm⟩
  choose V hO hEq using ex
  have hNE (U : S) : (V U).Nonempty := by
    obtain ⟨x,hx⟩ := (hs U.val U.property).2
    have hx' : x∈f ⁻¹' V U := by rwa [← hEq U]
    exact ⟨f x,hx'⟩
  have hD (U U' : S) (hne : U≠U') : Disjoint (V U) (V U') := by
    by_contra hnd
    have hN : (V U ∩ V U').Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnd
    obtain ⟨y,hy,hy'⟩ := (dense_iff_inter_open.mp hd) (V U∩V U') ((hO U).inter (hO U')) hN
    obtain ⟨x,rfl⟩ := hy'
    have h1 : x∈U.val := (hEq U).symm ▸ hy.1
    have h2 : x∈U'.val := (hEq U').symm ▸ hy.2
    exact disjoint_left.mp (hdis U.property U'.property (fun h => hne (Subtype.ext h))) h1 h2
  have hcount : (range V).Countable := by
    apply hc
    · rintro _ ⟨U,rfl⟩; exact ⟨hO U,hNE U⟩
    · rintro _ ⟨U,rfl⟩ _ ⟨U',rfl⟩ h
      exact hD U U' (fun e => h (congrArg V e))
  have hinj : Function.Injective V := by
    intro U U' h
    apply Subtype.ext
    rw [hEq U,hEq U',h]
  letI : Countable (range V) := hcount.to_subtype
  exact (countable_coe_iff).mp (Function.Injective.countable (rangeFactorization_injective.mpr hinj))

/-- The only premise here is the standard product CCC theorem, not a
weak-dual CCC statement for our particular E. -/
theorem weak_CCC {ι : Type} (prior : ∀ κ : Type, CCC (κ→ℝ)) : CCC (E ι) := by
  obtain ⟨s,⟨b⟩⟩ := Module.Basis.exists_basis (K:=ℝ) (V:=ι→ℝ)
  exact dense_inducing_CCC (J b) (J_inducing b) (J_dense b) (prior s)
end
end Mykh
