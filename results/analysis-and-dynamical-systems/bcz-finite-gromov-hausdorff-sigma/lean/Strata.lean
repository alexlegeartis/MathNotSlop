import MarkerFamily
import Labels
import Operations
import Marker
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
noncomputable section
open Set Function Finset
open scoped Topology
namespace BCZ

-- Finite dimensionality is expressed by embeddability in a finite cube.
-- For compact metrizable spaces this is equivalent to finite covering
-- dimension (Menger--Nöbeling and monotonicity on closed subsets).
def FinDimCompact (X:Type) [TopologicalSpace X] : Prop :=
  ∃ d:ℕ,∃ f:X→Cube d,Continuous f∧Injective f

def ArraySet (n m:ℕ) : Set (Fin (n+1)→Fin (n+1)→ℝ) :=
  {u| (∀ i,u i i=0) ∧ (∀ i j,u i j=u j i) ∧
      (∀ i j k,u i k≤u i j+u j k) ∧
      (∀ i j,0≤u i j∧u i j≤(m+1:ℝ)) ∧
      (∀ i j,i≠j→1/(m+1:ℝ)≤u i j)}

abbrev ArrayType (n m:ℕ) := ArraySet n m

theorem array_closed (n m:ℕ) : IsClosed (ArraySet n m) := by
  let ev (i j:Fin (n+1)) := fun u:Fin (n+1)→Fin (n+1)→ℝ=>u i j
  have hev : ∀ i j,Continuous (ev i j) := fun i j=>(continuous_apply j).comp (continuous_apply i)
  have he : ArraySet n m=
      (⋂ i,{u|ev i i u=0}) ∩
      (⋂ i,⋂ j,{u|ev i j u=ev j i u}) ∩
      (⋂ i,⋂ j,⋂ k,{u|ev i k u≤ev i j u+ev j k u}) ∩
      (⋂ i,⋂ j,{u|0≤ev i j u∧ev i j u≤(m+1:ℝ)}) ∩
      (⋂ i,⋂ j,⋂ (_:i≠j),{u|1/(m+1:ℝ)≤ev i j u}) := by
    ext u
    simp only [ArraySet,mem_ofPred_eq,mem_inter_iff,mem_iInter,ev]
    tauto
  rw [he]
  refine (((isClosed_iInter (fun i=>isClosed_eq (hev i i) continuous_const)).inter
    (isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_eq (hev i j) (hev j i))).inter
    (isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun k=>isClosed_le (hev i k) ((hev i j).add (hev j k)))).inter ?_ |>.inter ?_
  · exact isClosed_iInter fun i=>isClosed_iInter fun j=>
      (isClosed_le continuous_const (hev i j)).inter (isClosed_le (hev i j) continuous_const)
  · exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun _=>isClosed_le continuous_const (hev i j)

theorem array_compact (n m:ℕ) : IsCompact (ArraySet n m) := by
  have hC : IsCompact (Set.pi univ (fun _ : Fin (n+1)=>
      Set.pi univ (fun _ : Fin (n+1)=>Set.Icc (0:ℝ) (m+1)))) :=
    isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc
  apply hC.of_isClosed_subset (array_closed n m)
  intro x hx
  exact mem_pi.mpr fun i _=>mem_pi.mpr fun j _=>(hx.2.2.2.1 i j)

instance (n m:ℕ) : CompactSpace (ArrayType n m) := isCompact_iff_compactSpace.mp (array_compact n m)

def arrayCode {n m:ℕ} (u:ArrayType n m) : Code :=
  ⟨n+1,by omega,⟨u.val,u.property.1,u.property.2.1,
    fun x y z=>u.property.2.2.1 x y z⟩⟩

theorem array_sep {n m:ℕ} (u:ArrayType n m) : (arrayCode u).D.Separating := by
  intro i j h
  by_contra hn
  have H := u.property.2.2.2.2 i j hn
  change u.val i j=0 at h
  rw [h] at H
  have hp : (0:ℝ)<1/(m+1:ℝ) := by positivity
  linarith

def arrayMap {n m:ℕ} (u:ArrayType n m) : GH := mkGH (arrayCode u)

theorem arrayMap_bound {n m:ℕ} (u v:ArrayType n m) :
    dist (arrayMap u) (arrayMap v)≤dist u v/2 := by
  unfold arrayMap; rw [mkGH_dist]
  have H := rawGH_le (X:=arrayCode u) (Y:=arrayCode v) (Corr.graph id surjective_id)
  apply H.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Corr.dis_graph_le
  intro i j
  change dist (u.val i j) (v.val i j)≤dist u v
  exact (dist_le_pi_dist (u.val i) (v.val i) j).trans (dist_le_pi_dist u.val v.val i)

theorem arrayMap_continuous (n m:ℕ) : Continuous (@arrayMap n m) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  norm_num
  linarith [arrayMap_bound u v,dist_nonneg (x:=u) (y:=v)]

def stratum (n m:ℕ) : Set GH := range (@arrayMap n m)

theorem stratum_compact (n m:ℕ) : IsCompact (stratum n m) :=
  isCompact_range (arrayMap_continuous n m)

-- Each compact domain embeds explicitly into a finite cube by rescaling
-- its entries and enumerating the finite pairs of vertices.
theorem array_fd (n m:ℕ) : FinDimCompact (ArrayType n m) := by
  let e := Fintype.equivFin (Fin (n+1)×Fin (n+1))
  have hbound (u:ArrayType n m) (i:Fin (Fintype.card (Fin (n+1)×Fin (n+1)))) :
      0≤u.val (e.symm i).1 (e.symm i).2/(m+1:ℝ)∧u.val (e.symm i).1 (e.symm i).2/(m+1:ℝ)≤1 := by
    have H := u.property.2.2.2.1 (e.symm i).1 (e.symm i).2
    exact ⟨div_nonneg H.1 (by positivity),(div_le_iff₀ (by positivity : 0<(m+1:ℝ))).mpr (by simpa using H.2)⟩
  let f := fun u:ArrayType n m=>(⟨fun i=>u.val (e.symm i).1 (e.symm i).2/(m+1:ℝ),hbound u⟩ : Cube (Fintype.card (Fin (n+1)×Fin (n+1))))
  refine ⟨_,f,?_,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have H : Continuous (fun u:ArrayType n m=>u.val (e.symm i).1 (e.symm i).2) := by
      have H1 : Continuous (fun u:ArrayType n m=>u.val (e.symm i).1) := (continuous_apply _).comp continuous_subtype_val
      exact (continuous_apply _).comp H1
    exact H.div_const _
  · intro u v h
    apply Subtype.ext
    funext i j
    have H := congrArg (fun a:Cube (Fintype.card (Fin (n+1)×Fin (n+1)))=>a.val (e (i,j))) h
    change u.val (e.symm (e (i,j))).1 (e.symm (e (i,j))).2/(m+1:ℝ)=v.val (e.symm (e (i,j))).1 (e.symm (e (i,j))).2/(m+1:ℝ) at H
    rw [e.symm_apply_apply] at H
    exact (div_left_inj' (show (m+1:ℝ)≠0 by positivity)).mp H

-- The fibre is an orbit under a finite permutation group; no assumption
-- that the quotient map is one-to-one is used.
theorem array_fiber_bound (n m:ℕ) (y:GH) :
    ∃ f : {u:ArrayType n m // arrayMap u=y}→(Fin (n+1)≃Fin (n+1)),Injective f := by
  classical
  by_cases h : Nonempty {u:ArrayType n m // arrayMap u=y}
  · let u := Classical.choice h
    have hex (v:{u:ArrayType n m // arrayMap u=y}) :
        ∃ e:Fin (n+1)≃Fin (n+1),∀ i j,v.val.val (e i) (e j)=u.val.val i j := by
      have hh : mkGH (arrayCode u.val)=mkGH (arrayCode v.val) := u.property.trans v.property.symm
      exact (mkGH_equiv_iff _ _ (array_sep u.val) (array_sep v.val)).mp hh
    let f := fun v=>Classical.choose (hex v)
    refine ⟨f,?_⟩
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    have HV := Classical.choose_spec (hex v) ((f v).symm i) ((f v).symm j)
    have HW := Classical.choose_spec (hex w) ((f v).symm i) ((f v).symm j)
    change v.val.val ((f v) ((f v).symm i)) ((f v) ((f v).symm j)) = _ at HV
    change w.val.val ((f w) ((f v).symm i)) ((f w) ((f v).symm j)) = _ at HW
    rw [← h] at HW
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at HV HW
    exact HV.trans HW.symm
  · refine ⟨fun _=>Equiv.refl _,?_⟩
    intro a b _
    exact False.elim (h ⟨a⟩)

theorem strata_exhaust (x:GH) : ∃ n m,x∈stratum n m := by
  let A := Rep x
  have hA := Rep_sep x
  let n := A.n-1
  have hn : n+1=A.n := by dsimp [n]; have := A.hn; omega
  let e : Fin (n+1)≃Fin A.n := finCongr hn
  obtain ⟨η,hη,hηspec⟩ := positive_threshold (fun p:Fin A.n×Fin A.n=>A.D.d p.1 p.2)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/η) (diamCode A))
  have hm1 : max (1/η) (diamCode A)<(m+1:ℝ) := by exact hm.trans (by exact_mod_cast (Nat.lt_succ_self m))
  let u : Fin (n+1)→Fin (n+1)→ℝ := fun i j=>A.D.d (e i) (e j)
  have hu : u ∈ ArraySet n m := by
    refine ⟨fun i=>A.D.self _,fun i j=>A.D.symm _ _,fun i j k=>A.D.tri _ _ _,?_ ,?_⟩
    · intro i j
      exact ⟨A.D.nonneg _ _,(diamCode_le A _ _).trans ((le_max_right _ _).trans hm1.le)⟩
    · intro i j h
      have hp : 0<A.D.d (e i) (e j) := lt_of_le_of_ne (A.D.nonneg _ _) (fun h'=>h (e.injective (hA _ _ h'.symm)))
      have H := hηspec (e i,e j) hp
      have H' : (1/η)<(m+1:ℝ) := (le_max_left _ _).trans_lt hm1
      have HH := (div_lt_iff₀ hη).mp H'
      have hpos : (0:ℝ)<m+1 := by positivity
      have hmin : 1/(m+1:ℝ)≤η := (div_le_iff₀ hpos).mpr (by nlinarith)
      exact hmin.trans H
  refine ⟨n,m,⟨⟨u,hu⟩,?_⟩⟩
  unfold arrayMap
  have H : mkGH (arrayCode (⟨u,hu⟩:ArrayType n m))=mkGH A := by
    apply (mkGH_equiv_iff _ _ (array_sep _) hA).mpr
    exact ⟨e,fun _ _=>rfl⟩
  exact H.trans (mkGH_Rep x)

end BCZ
