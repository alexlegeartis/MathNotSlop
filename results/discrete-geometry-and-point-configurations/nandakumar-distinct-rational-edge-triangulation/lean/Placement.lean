import BasePlane
import Padding
namespace Nandakumar
noncomputable section
open Set
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def prePoints (f : V→P) (v : V) : Finset P := (predecessors v).image f
def nearPoints (f : V→P) (v : V) : Finset P := (previousNeighbors v).image f
def oldIndices (v : V) : Finset (V×V) :=
  ((predecessors v).product (predecessors v)).filter (fun e=>before e.1 e.2 ∧ Adj e.1 e.2)
def oldLengths (f : V→P) (v : V) : Finset ℝ := (oldIndices v).image (fun e=>elen (f e.1) (f e.2))
def validAt (f : V→P) (L ε : ℝ) (v : V) : Prop :=
  ChoiceGood (base L v) ε (prePoints f v) (nearPoints f v) (oldLengths f v) (f v)
lemma in_prePoints {f : V→P} {u v : V} (h : before u v) : f u∈prePoints f v :=
  Finset.mem_image_of_mem _ ((mem_predecessors u v).2 h)
lemma in_nearPoints {f : V→P} {u v : V} (h : before u v) (ha : Adj u v) : f u∈nearPoints f v :=
  Finset.mem_image_of_mem _ ((mem_previousNeighbors u v).2 ⟨ha,h⟩)
lemma in_oldLengths {f : V→P} {a b v : V} (ha : before a b) (hb : before b v) (hadj : Adj a b) :
    elen (f a) (f b)∈oldLengths f v := by
  apply Finset.mem_image.mpr
  exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_predecessors a v).2 (before_trans ha hb),
    (mem_predecessors b v).2 hb⟩,ha,hadj⟩,rfl⟩
lemma data_congr {f g : V→P} {v : V} (h : ∀ u,before u v→ f u=g u) :
    prePoints f v=prePoints g v ∧ nearPoints f v=nearPoints g v ∧ oldLengths f v=oldLengths g v := by
  refine ⟨?_,?_,?_⟩
  · exact Finset.image_congr (fun u hu=>h u ((mem_predecessors u v).1 hu))
  · exact Finset.image_congr (fun u hu=>h u ((mem_previousNeighbors u v).1 hu).2)
  · apply Finset.image_congr
    intro e he
    have H := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    dsimp
    rw [h _ ((mem_predecessors _ _).1 H.1),h _ ((mem_predecessors _ _).1 H.2)]

lemma diff_prior {f : V→P} {L ε : ℝ} {v u w : V}
    (h : ∀ x,before x v→ validAt f L ε x) (hu : before u v) (hw : before w v) (hne : u≠w) :
    f u≠f w := by
  rcases before_total hne with hh|hh
  · exact Ne.symm ((h w hw).different _ (in_prePoints hh))
  · exact (h u hu).different _ (in_prePoints hh)
lemma noncol_prior {f : V→P} {L ε : ℝ} {v a b c : V}
    (h : ∀ x,before x v→ validAt f L ε x)
    (ha : before a v) (hb : before b v) (hc : before c v)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    noncol (f a) (f b) (f c) := by
  have H (x y z : V) (hx : before x z) (hy : before y z) (hz : before z v) (hxy : x≠y) :
      noncol (f x) (f y) (f z) :=
    (h z hz).nonline _ (in_prePoints hx) _ (in_prePoints hy)
      (diff_prior h (before_trans hx hz) (before_trans hy hz) hxy)
  rcases before_total hab with hab'|hba'
  · rcases before_total hbc with hbc'|hcb'
    · exact H a b c (before_trans hab' hbc') hbc' hc hab
    · exact noncol_last.mp (H a c b hab' hcb' hb hac)
  · rcases before_total hac with hac'|hca'
    · exact H a b c hac' (before_trans hba' hac') hc hab
    · apply noncol_swap.mpr
      exact noncol_last.mp (H b c a hba' hca' ha hbc)

lemma step_exists (ctz : CTZDensity) {f : V→P} (L : ℝ) {ε : ℝ} (hε : 0<ε) (v : V)
    (h : ∀ u,before u v→ validAt f L ε u) :
    ∃ p,ChoiceGood (base L v) ε (prePoints f v) (nearPoints f v) (oldLengths f v) p := by
  have hc : (nearPoints f v).card≤3 := Finset.card_image_le.trans (previous_card v)
  have hr : ∀ a∈nearPoints f v,ratPoint a := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    exact (h u ((mem_previousNeighbors u v).1 hu).2).rational
  have hn : ∀ a∈nearPoints f v,∀ b∈nearPoints f v,∀ c∈nearPoints f v,
    a≠b→a≠c→b≠c→ noncol a b c := by
    intro a ha b hb c hc hab hac hbc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    exact noncol_prior h ((mem_previousNeighbors u v).1 hu).2
      ((mem_previousNeighbors w v).1 hw).2 ((mem_previousNeighbors z v).1 hz).2
      (fun he=>hab (congrArg f he)) (fun he=>hac (congrArg f he)) (fun he=>hbc (congrArg f he))
  exact choose_point ctz _ _ _ hc hr hn _ hε

def oldFun (v : V) (g : ∀ u,before u v→P) (u : V) : P := if h : before u v then g u h else 0
def chooseStep (L ε : ℝ) (v : V) (g : ∀ u,before u v→P) : P :=
  let f := oldFun v g
  if h : ∃ p,ChoiceGood (base L v) ε (prePoints f v) (nearPoints f v) (oldLengths f v) p
  then Classical.choose h else 0
def placement (L ε : ℝ) : V→P := before_wf.fix (C:=fun _=>P) (chooseStep L ε)
lemma placement_eq (L ε : ℝ) (v : V) :
    placement L ε v=chooseStep L ε v (fun u _=>placement L ε u) := by
  unfold placement
  rw [WellFounded.fix_eq]

theorem placement_valid (ctz : CTZDensity) (L : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ v, validAt (placement L ε) L ε v := by
  intro v
  induction v using before_wf.induction with
  | h v ih =>
    let f := placement L ε
    let g := oldFun v (fun u _=>f u)
    have hdata := data_congr (f:=g) (g:=f) (v:=v) (fun u hu=>by simp [g,oldFun,hu])
    have hex := step_exists ctz L hε v ih
    have hX : ∃ p,ChoiceGood (base L v) ε (prePoints g v) (nearPoints g v) (oldLengths g v) p := by
      rwa [hdata.1,hdata.2.1,hdata.2.2]
    have hStep : ChoiceGood (base L v) ε (prePoints g v) (nearPoints g v) (oldLengths g v)
      (chooseStep L ε v (fun u _=>f u)) := by
      unfold chooseStep
      rw [dif_pos hX]
      exact Classical.choose_spec hX
    rw [hdata.1,hdata.2.1,hdata.2.2,←placement_eq] at hStep
    exact hStep

structure VertexAssignment (L ε : ℝ) where
  f : V→P
  rational : ∀ v,ratPoint (f v)
  close : ∀ v,dist (f v) (base L v)<ε
  injective : Function.Injective f
  noncollinear : ∀ a b c : V,a≠b→a≠c→b≠c→ noncol (f a) (f b) (f c)
  ratEdges : ∀ a b : V,Adj a b→ ratLen (f a) (f b)
  distinctEdges : ∀ a b c d : V,before a b→ before c d→ Adj a b→ Adj c d→
      elen (f a) (f b)=elen (f c) (f d)→ a=c∧b=d

theorem assignment_exists (ctz : CTZDensity) (L : ℝ) {ε : ℝ} (hε : 0<ε) :
    Nonempty (VertexAssignment L ε) := by
  let f := placement L ε
  have h := placement_valid ctz L hε
  have hinj : Function.Injective f := by
    intro a b he
    by_contra hn
    rcases before_total hn with hh|hh
    · exact (h b).different _ (in_prePoints hh) he.symm
    · exact (h a).different _ (in_prePoints hh) he
  have hncol (a b c : V) (hab : a≠b) (hac : a≠c) (hbc : b≠c) : noncol (f a) (f b) (f c) := by
    have H (x y z : V) (hx : before x z) (hy : before y z) (hxy : x≠y) :
      noncol (f x) (f y) (f z) :=
      (h z).nonline _ (in_prePoints hx) _ (in_prePoints hy) (fun he=>hxy (hinj he))
    rcases before_total hab with hab'|hba'
    · rcases before_total hbc with hbc'|hcb'
      · exact H a b c (before_trans hab' hbc') hbc' hab
      · exact noncol_last.mp (H a c b hab' hcb' hac)
    · rcases before_total hac with hac'|hca'
      · exact H a b c hac' (before_trans hba' hac') hab
      · exact noncol_swap.mpr (noncol_last.mp (H b c a hba' hca' hbc))
  refine ⟨⟨f,fun v=>(h v).rational,fun v=>(h v).close,hinj,hncol,?_,?_⟩⟩
  · intro a b ha
    rcases before_total (adj_ne ha) with hh|hh
    · exact ratLen_symm ((h b).rationalEdges _ (in_nearPoints hh ha))
    · exact (h a).rationalEdges _ (in_nearPoints hh (adj_symm ha))
  · intro a b c d hab hcd hadj hcdj he
    by_cases hbd : b=d
    · subst d
      have hac : a=c := by
        by_contra hn
        have hn' := (h b).differentEdges _ (in_nearPoints hab hadj) _ (in_nearPoints hcd hcdj)
          (fun hf=>hn (hinj hf))
        exact hn' (by rwa [elen_symm (f b) (f a),elen_symm (f b) (f c)])
      exact ⟨hac,rfl⟩
    · rcases before_total hbd with hb|hd
      · have HH := (h d).oldLengths _ (in_nearPoints hcd hcdj) _ (in_oldLengths hab hb hadj)
        exact False.elim (HH (by rw [elen_symm]; exact he.symm))
      · have HH := (h b).oldLengths _ (in_nearPoints hab hadj) _ (in_oldLengths hcd hd hcdj)
        exact False.elim (HH (by rw [elen_symm]; exact he))

lemma assigned_edge_range {L ε R : ℝ} (A : VertexAssignment L ε)
    (hL : 0<L) (h1 : 1<L-4*ε) (hR : L+4*ε<R) {a b : V} (h : Adj a b) :
    1<elen (A.f a) (A.f b) ∧ elen (A.f a) (A.f b)<R := by
  have H1 := (elen_le_sup (A.f a) (base L a)).trans_lt (by linarith [A.close a] : 2*dist (A.f a) (base L a)<2*ε)
  have H2 := (elen_le_sup (A.f b) (base L b)).trans_lt (by linarith [A.close b] : 2*dist (A.f b) (base L b)<2*ε)
  have H3 := base_edge h L hL
  have H4 := elen_triangle (A.f a) (base L a) (A.f b)
  have H5 := elen_triangle (base L a) (base L b) (A.f b)
  have H6 := elen_triangle (base L a) (A.f a) (base L b)
  have H7 := elen_triangle (A.f a) (A.f b) (base L b)
  rw [elen_symm (base L b) (A.f b)] at H5
  rw [elen_symm (base L a) (A.f a)] at H6
  constructor <;> linarith
end
end Nandakumar
#print axioms Nandakumar.assignment_exists
#print axioms Nandakumar.assigned_edge_range
