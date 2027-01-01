import FrameBase
open scoped BigOperators
namespace Winter
noncomputable section

/-- An orthonormal affine coordinate system in the plane of a 2-face,
    with its origin the orthogonal projection of the marked point. -/
def PlaneCoordinatesInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (p : V → Pt d) (F : Finset V),
    IsPoly p → TwoFace p F →
    ∃ (a u v : Pt d) (x : ↥F → P2),
      r2 u=1 ∧ r2 v=1 ∧ ip u v=0 ∧ ip a u=0 ∧ ip a v=0 ∧
      ∀ i : ↥F, p i.1=a+sm (x i).1 u+sm (x i).2 v

/-- Counterclockwise polygon boundary order in an orthonormal affine chart.
    Every edge is an edge of the original polytope, and every other vertex lies
    strictly to its left. This is the ordinary convex polygon boundary theorem. -/
def CyclicOrderInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (p : V → Pt d) (F : Finset V),
    IsPoly p → TwoFace p F →
    ∀ (a u v : Pt d) (x : ↥F → P2),
      r2 u=1 → r2 v=1 → ip u v=0 →
      (∀ i : ↥F, p i.1=a+sm (x i).1 u+sm (x i).2 v) →
      ∃ η : Fin F.card ≃ ↥F,
        (∀ i, Edge p ((η i).1) ((η (finRotate _ i)).1)) ∧
        ∀ i j, j ≠ i → j ≠ finRotate _ i →
          0 < det2 (x (η (finRotate _ i))-x (η i)) (x (η j)-x (η i))

theorem sm_sub_scalar {d : ℕ} (a b : ℝ) (u : Pt d) :
    sm a u-sm b u=sm (a-b) u := by
  funext k
  simp [sm,sub_mul]

theorem norm_chart {d : ℕ} (a u v : Pt d) (x : P2)
    (hu : r2 u=1) (hv : r2 v=1) (huv : ip u v=0)
    (hau : ip a u=0) (hav : ip a v=0) :
    r2 (a+sm x.1 u+sm x.2 v)=r2 a+sq2 x := by
  rw [r2_add,r2_add,r2_sm,r2_sm,hu,hv,ip_sm,ip_sm (a+sm x.1 u) v x.2,ip_symm (a+sm x.1 u) v,ip_add,ip_sm,
    ip_symm v a,ip_symm v u,hau,hav,huv]
  unfold sq2
  ring

theorem dist_chart {d : ℕ} (a u v : Pt d) (x y : P2)
    (hu : r2 u=1) (hv : r2 v=1) (huv : ip u v=0) :
    d2 (a+sm x.1 u+sm x.2 v) (a+sm y.1 u+sm y.2 v)=dist2 x y := by
  rw [d2_r2_sub,show (a+sm x.1 u+sm x.2 v)-(a+sm y.1 u+sm y.2 v)=
    (sm x.1 u-sm y.1 u)+(sm x.2 v-sm y.2 v) by abel,
    sm_sub_scalar,sm_sub_scalar,r2_add,r2_sm,r2_sm,hu,hv,ip_sm,
    ip_symm (sm (x.1-y.1) u) v,ip_sm,ip_symm v u,huv]
  unfold dist2
  ring

theorem poly_injective {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} (hp : IsPoly p) : Function.Injective p := by
  intro i j h
  obtain ⟨a,c,ha⟩ := hp.2 i
  have hh := (ha i).2.mp (Finset.mem_singleton_self i)
  rw [h] at hh
  exact (Finset.mem_singleton.mp ((ha j).2.mpr hh)).symm

theorem cross_expand (a b c : P2) :
    det2 (b-a) (c-a)=det2 b c-det2 a c+det2 a b := by
  unfold det2
  simp
  ring

theorem positive_polygon_area {m : ℕ} (hm : 3 ≤ m) (x : Fin m → P2)
    (hleft : ∀ i j, j ≠ i → j ≠ finRotate m i →
      0 < det2 (x (finRotate m i)-x i) (x j-x i)) :
    0 < ∑ i, det2 (x i) (x (finRotate m i)) := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+3 := ⟨m-3,by omega⟩
  let z : Fin (n+3) := 0
  let i : Fin (n+3) := 1
  have hine : z ≠ i := by
    intro h
    have hh := congrArg Fin.val h
    simp [z,i] at hh
  have hnext : finRotate (n+3) i = ⟨2,by omega⟩ := finRotate_of_lt (n:=n+2) (k:=1) (by omega)
  have hnne : z ≠ finRotate _ i := by rw [hnext]; intro h; have hh := congrArg Fin.val h; simp [z] at hh
  let C (k : Fin (n+3)) := det2 (x (finRotate _ k)-x k) (x z-x k)
  have hC (k : Fin (n+3)) : 0 ≤ C k := by
    by_cases h : z=k
    · simp [C,h,det2]
    · by_cases h' : z=finRotate _ k
      · change 0 ≤ det2 (x (finRotate _ k)-x k) (x z-x k)
        rw [h',show ∀ a : P2, det2 a a=0 by intro a; unfold det2; ring]
      · exact (hleft k z h h').le
  have hp : 0 < C i := hleft i z hine hnne
  have hs : 0 < ∑ k, C k :=
    hp.trans_le (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ _))
  have hsum : ∑ k, C k=∑ k, det2 (x k) (x (finRotate _ k)) := by
    simp only [C,cross_expand,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have hcycle : ∑ k : Fin (n+3), det2 (x (finRotate _ k)) (x z) =
        ∑ k : Fin (n+3), det2 (x k) (x z) :=
      Equiv.sum_comp (finRotate _) (fun k => det2 (x k) (x z))
    rw [hcycle,sub_self,zero_add]
  rwa [hsum] at hs

theorem polygon_chart (pc : PlaneCoordinatesInput) (co : CyclicOrderInput) :
    PolygonChartInput := by
  intro V _ _ d p F hp hf
  obtain ⟨a,u,v,x,hu,hv,huv,hau,hav,hcoord⟩ := pc p F hp hf
  obtain ⟨η,hcy,hleft⟩ := co p F hp hf a u v x hu hv huv hcoord
  refine ⟨η,fun i => x (η i),Real.sqrt (r2 a),?_,hcy,?_,?_,?_⟩
  · intro i j hh
    apply η.injective
    apply Subtype.ext
    apply poly_injective hp
    rw [hcoord,hcoord]
    change x (η i)=x (η j) at hh
    rw [hh]
  · intro i
    rw [hcoord,norm_chart a u v _ hu hv huv hau hav,Real.sq_sqrt (r2_nonneg a)]
    ring
  · intro i j
    rw [hcoord,hcoord,dist_chart a u v _ _ hu hv huv]
  · exact positive_polygon_area hf.2.1 _ hleft
end
end Winter
