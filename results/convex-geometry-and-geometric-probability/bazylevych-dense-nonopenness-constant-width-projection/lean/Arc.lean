import Chains
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ E]

/-- Geometric outcome of the local support-function perturbation. Projection
onto a two-dimensional normal plane differs by a constant offset along
a continuous arc, while the two endpoint lifts have different exterior coordinates. -/
structure ArcData {d : ℝ} (A : WB (Full E Z) d) where
  L : Submodule ℝ E
  dimL : Module.finrank ℝ L=2
  a : ℝ
  b : ℝ
  hab : a<b
  dir : ℝ→L
  continuous_dir : Continuous dir
  unit : ∀ t, ‖dir t‖=1
  offset : E
  flat : ∀ t∈Icc a b, plus (project A) (dir t:E) (unit t) =
       (↑(plus (E:=L) (planeProject L (project A)) (dir t) (unit t)) : E)+offset
  different : snd (plus A (embed (dir a:E)) (embed_unit (unit a))) ≠
       snd (plus A (embed (dir b:E)) (embed_unit (unit b)))

lemma flat_opposite {d : ℝ} (hd : 0<d) {A : WB (Full E Z) d} (D : ArcData A)
    {t : ℝ} (ht : t∈Icc D.a D.b) :
    plus (project A) (-(D.dir t:E)) (by simpa using D.unit t) =
      (↑(plus (E:=D.L) (planeProject D.L (project A)) (-D.dir t) (by simpa using D.unit t)) : E)+D.offset := by
  let C := project A
  let R := planeProject D.L C
  have he1 := antipode hd C (D.dir t:E) (D.unit t)
  have he2 := congrArg Subtype.val (antipode hd R (D.dir t) (D.unit t))
  change (↑(plus (E:=D.L) R (D.dir t) (D.unit t)):E) -
    (↑(plus (E:=D.L) R (-D.dir t) (by simpa using D.unit t)):E) = d • (D.dir t:E) at he2
  calc
    _ = plus C (D.dir t:E) (D.unit t)-d • (D.dir t:E) := by
      rw [←he1]; abel
    _ = _ := by
      rw [D.flat t ht,←he2]
      abel

def shiftPlane (L : Submodule ℝ E) (w : E) (x : L) : E := (x:E)+w

lemma shiftPlane_dist (L : Submodule ℝ E) (w : E) (x y : L) :
    dist (shiftPlane L w x) (shiftPlane L w y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  unfold shiftPlane
  rw [add_sub_add_right_eq_sub]
  rfl

/-- Approximating connected diameter-chain data (may use all diameter endpoints
on the arc, rather than a finite selection). -/
structure NearChain {d : ℝ} {A : WB (Full E Z) d} (D : ArcData A) (η : ℝ) where
  F : Set E
  p : E
  q : E
  pmem : p∈F
  qmem : q∈F
  near : ∀ x∈F, ∃ y∈(project A).K, dist x y≤η
  bound : ∀ x∈F,∀ y∈F,dist x y≤d
  neighbor : ∃ r∈F, dist p r=d
  path : Relation.ReflTransGen (Edge F d) p q
  close_p : dist p (plus (project A) (D.dir D.a:E) (D.unit D.a)) < η
  close_q : dist q (plus (project A) (D.dir D.b:E) (D.unit D.b)) < η

/-- Planar pinched approximation produces an actual target-space diameter
chain, uniformly close to the given projected body and both endpoints. -/
theorem arc_chain (P : ReuleauxPrior E) {d η : ℝ} (hd : 0<d) (hη : 0<η)
    {A : WB (Full E Z) d} (D : ArcData A) : Nonempty (NearChain D η) := by
  let C := project A
  let R := planeProject D.L C
  obtain ⟨B,hpin,hclose⟩ := P D.L D.dimL d hd R (modulus d η) (modulus_pos hd hη)
  let S := endSet B D.dir D.unit D.a D.b
  let j := shiftPlane D.L D.offset
  let p := j (posPt B D.dir D.unit D.a)
  let q := j (posPt B D.dir D.unit D.b)
  let F := j '' S
  have ha : D.a∈Icc D.a D.b := left_mem_Icc.mpr D.hab.le
  have hb : D.b∈Icc D.a D.b := right_mem_Icc.mpr D.hab.le
  have hp : p∈F := mem_image_of_mem _ (Or.inl (mem_image_of_mem _ ha))
  have hq : q∈F := mem_image_of_mem _ (Or.inl (mem_image_of_mem _ hb))
  have hpos (t : ℝ) (ht : t∈Icc D.a D.b) :
      dist (j (posPt B D.dir D.unit t)) (plus C (D.dir t:E) (D.unit t))<η := by
    rw [D.flat t ht]
    change dist (j (posPt B D.dir D.unit t)) (j (plus R (D.dir t) (D.unit t)))<η
    rw [shiftPlane_dist]
    exact support_uniform hd hη R B hclose (D.dir t) (D.unit t)
  have hneg (t : ℝ) (ht : t∈Icc D.a D.b) :
      dist (j (negPt B D.dir D.unit t)) (plus C (-(D.dir t:E)) (by simpa using D.unit t))<η := by
    rw [flat_opposite hd D ht]
    change dist (j (negPt B D.dir D.unit t)) (j (plus R (-D.dir t) (by simpa using D.unit t)))<η
    rw [shiftPlane_dist]
    exact support_uniform hd hη R B hclose (-D.dir t) (by simpa using D.unit t)
  have hnear : ∀ x∈F, ∃ y∈C.K,dist x y≤η := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact ⟨_,(plus_max hd C (D.dir t:E) (D.unit t)).1,(hpos t ht).le⟩
    · exact ⟨_,(plus_max hd C (-(D.dir t:E)) (by simpa using D.unit t)).1,(hneg t ht).le⟩
  have hbound : ∀ x∈F, ∀ y∈F, dist x y≤d := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [shiftPlane_dist]
    exact B.bound x (endSet_subset hd B D.dir D.unit D.a D.b hx)
      y (endSet_subset hd B D.dir D.unit D.a D.b hy)
  have hneigh : ∃ r∈F,dist p r=d := by
    obtain ⟨_,hy,he⟩ := antipodal_edge hd B D.dir D.unit ha
    exact ⟨j (negPt B D.dir D.unit D.a),mem_image_of_mem _ hy,by rw [show p=j (posPt B D.dir D.unit D.a) by rfl,shiftPlane_dist]; exact he⟩
  have hpath := pinch_chain hd B hpin D.dir D.continuous_dir D.unit D.hab.le
  have hmap : ∀ x y, Edge S d x y → Edge F d (j x) (j y) := fun x y h =>
    ⟨mem_image_of_mem _ h.1,mem_image_of_mem _ h.2.1,by rw [shiftPlane_dist]; exact h.2.2⟩
  exact ⟨⟨F,p,q,hp,hq,hnear,hbound,hneigh,hpath.lift j hmap,hpos _ ha,hpos _ hb⟩⟩

end Baz
