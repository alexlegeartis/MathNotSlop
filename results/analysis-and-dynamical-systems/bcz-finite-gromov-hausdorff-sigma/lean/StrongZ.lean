import Active
import PaintContinuity
import Allowance
noncomputable section
open Set Function Filter
open scoped Topology
namespace BCZ

theorem choose_sizes (d:ℕ) (C:Set GH) (hC:IsCompact C) :
    ∃ n:ℕ→ℕ, StrictMono n ∧ (∀ j,d+2≤n j) ∧
      ∀ j,∀ x∈C,∀ f:Fin (n j)→Fin (Rep x).n, ¬Packing (Rep x).D (node j/4) f := by
  choose N hN using fun j:ℕ=>compact_packing_bound C hC (node j/4) (by linarith [node_pos j])
  let n : ℕ→ℕ := Nat.rec (max (d+2) (N 0+1)) (fun j a=>max (a+1) (max (d+2) (N (j+1)+1)))
  have hn : ∀ j,d+2≤n j ∧ N j<n j := by
    intro j
    cases j with
    | zero =>
      change d+2≤max (d+2) (N 0+1) ∧ N 0<max (d+2) (N 0+1)
      exact ⟨le_max_left _ _,(Nat.lt_succ_self _).trans_le (le_max_right _ _)⟩
    | succ j =>
      change d+2≤max (n j+1) (max (d+2) (N (j+1)+1)) ∧ N (j+1)<max (n j+1) (max (d+2) (N (j+1)+1))
      exact ⟨(le_max_left _ _).trans (le_max_right _ _),(Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hm : StrictMono n := strictMono_nat_of_lt_succ fun j=> (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  refine ⟨n,hm,fun j=>(hn j).1,?_⟩
  intro j x hx f hf
  exact (not_le_of_gt (hn j).2) (hN j x hx _ _ hf)

def firstFactor {d:ℕ} (a:Cube d) (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) (t:ℝ) : Code :=
  active a (n j) (hn j) (max 0 (2*t-node j)) (le_max_left _ _)
def secondFactor {d:ℕ} (a:Cube d) (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) (t:ℝ) : Code :=
  active a (n (j+1)) (hn (j+1)) (max 0 (node j-t)) (le_max_left _ _)

abbrev Three {α β γ:Type*} (D:PD α) (E:PD β) (F:PD γ) : PD ((α×β)×γ) :=
  (D.sumProd E).sumProd F

theorem combo_realization {d:ℕ} (a:Cube d) (n:ℕ→ℕ) (hn:∀ j,0<n j)
    (j:ℕ) (Y:GH) (t:ℝ) :
    combo n hn j Y a t=
    fromFinite (Three (Rep Y).D (firstFactor a n hn j t).D (secondFactor a n hn j t).D) := by
  unfold combo firstFactor secondFactor markerGH unitMarker
  rw [← active_gh,← active_gh]
  conv_lhs =>
    rw [← mkGH_Rep Y,← fromFinite_eq_code,← fromFinite_eq_code,← fromFinite_eq_code]
  rw [ghProd_fromFinite,ghProd_fromFinite]

theorem significant_scale {t:ℝ} {j:ℕ} (_hj:node (j+1)≤t∧t≤node j) :
    node j/2≤max 0 (2*t-node j) ∨ node (j+1)/2≤max 0 (node j-t) := by
  by_cases h : node j/2≤max 0 (2*t-node j)
  · exact Or.inl h
  · right
    have H := le_max_right (0:ℝ) (2*t-node j)
    have H' := le_max_right (0:ℝ) (node j-t)
    rw [node_succ]
    linarith

theorem significant_packing {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (Y:GH) (a:Cube d)
    (t:HalfTime) (ht:0<t.val) :
    ∃ j, t.val/2≤node j ∧
      ∃ f:Fin (n j)→Fin (Rep (paint n hn Y a t)).n,
        Packing (Rep (paint n hn Y a t)).D (node j/2) f := by
  let i := band t ht
  have hi : node (i+1)≤t.val ∧ t.val≤node i := band_spec t ht
  rw [paint_band n hn Y a t i hi,combo_realization]
  let A := Rep Y
  let B := firstFactor a n hn i t.val
  let C := secondFactor a n hn i t.val
  let x : Fin A.n := ⟨0,A.hn⟩
  let y : Fin B.n := ⟨0,B.hn⟩
  let z : Fin C.n := ⟨0,C.hn⟩
  rcases significant_scale hi with H|H
  · have hs : 0<max 0 (2*t.val-node i) := (by linarith [node_pos i] : 0<node i/2).trans_le H
    obtain ⟨f,hf⟩ := active_packing a (n i) (hn i) (max 0 (2*t.val-node i)) (le_max_left _ _) hs (node i/2) H
    have hF : Packing (Three A.D B.D C.D) (node i/2) (fun u:Fin (n i)=>((x,f u),z)) := by
      intro u v huv
      have hh := hf u v huv
      change node i/2≤(A.D.d x x+B.D.d (f u) (f v))+C.D.d z z
      rw [A.D.self,C.D.self,zero_add,add_zero]
      exact hh
    exact ⟨i,by linarith [hi.2,node_pos i],fromFinite_packing _ hF⟩
  · have hs : 0<max 0 (node i-t.val) := (by linarith [node_pos (i+1)] : 0<node (i+1)/2).trans_le H
    obtain ⟨f,hf⟩ := active_packing a (n (i+1)) (hn (i+1)) (max 0 (node i-t.val)) (le_max_left _ _) hs (node (i+1)/2) H
    have hF : Packing (Three A.D B.D C.D) (node (i+1)/2) (fun u:Fin (n (i+1))=>((x,y),f u)) := by
      intro u v huv
      have hh := hf u v huv
      change node (i+1)/2≤(A.D.d x x+B.D.d y y)+C.D.d (f u) (f v)
      rw [A.D.self,B.D.self,zero_add,zero_add]
      exact hh
    refine ⟨i+1,?_,fromFinite_packing _ hF⟩
    rw [node_succ]; linarith [hi.2]

def CloseForCover {X I:Type*} (U:I→Set GH) (f g:X→GH) : Prop :=
  ∀ x,∃ i,f x∈U i∧g x∈U i

-- Strong Z property for every compact subset (stronger than the
-- finite-dimensional compacta needed in the recognition theorem).
theorem strongZ (C:Set GH) (hC:IsCompact C) {I:Type} (U:I→Set GH)
    (ho:∀ i,IsOpen (U i)) (hc:∀ x,∃ i,x∈U i) :
    ∃ g:GH→GH,Continuous g∧CloseForCover U id g∧Disjoint (closure (range g)) C := by
  obtain ⟨n,hnmono,hnlarge,hpack⟩ := choose_sizes 0 C hC
  have hn : ∀ j,0<n j := fun j=>by specialize hnlarge j; omega
  obtain ⟨t,ht,htspec⟩ := Allowance.exists_time U ho hc
  let a : Cube 0 := ⟨fun _=>0,fun _=>by norm_num⟩
  let T := fun x=> (⟨t x,(htspec x).1.le,(htspec x).2.1⟩ : HalfTime)
  let g := fun x=>paint n hn x a (T x)
  have hT : Continuous T := ht.subtype_mk _
  have hg : Continuous g := (paint_continuous n hn).comp (continuous_id.prodMk (continuous_const.prodMk hT))
  have hgclose (x:GH) : dist (g x) x≤3*t x/4 := paint_close n hn x a (T x)
  refine ⟨g,hg,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := (htspec x).2.2
    exact ⟨i,hi (Metric.mem_ball_self (by linarith [(htspec x).1])),
      hi (Metric.mem_ball.mpr (by linarith [hgclose x,(htspec x).1]))⟩
  · apply Set.disjoint_left.mpr
    intro c hc' hcC
    obtain ⟨η,hη,hηspec⟩ := Metric.continuousAt_iff.mp ht.continuousAt (t c/2) (by linarith [(htspec c).1])
    let δ := min (η/4) (t c/4)
    have hδ : 0<δ := lt_min (by linarith) (by linarith [(htspec c).1])
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hc' (δ/16) (by linarith)
    obtain ⟨y,rfl⟩ := hw
    have hd' : dist (g y) c<δ/16 := by simpa [dist_comm] using hd
    have hty : δ≤t y := by
      by_contra hn
      have hnear : dist y c<η := by
        have H := dist_triangle y (g y) c
        rw [dist_comm y (g y)] at H
        linarith [hgclose y,hd',not_le.mp hn,min_le_left (η/4) (t c/4)]
      have H := hηspec hnear
      rw [Real.dist_eq] at H
      linarith [(abs_lt.mp H).1,min_le_right (η/4) (t c/4)]
    obtain ⟨j,hj,f,hf⟩ := significant_packing n hn y a (T y) (htspec y).1
    change t y/2≤node j at hj
    have hδj : δ/2≤node j := by linarith
    have hdist : dist (g y) c≤node j/8 := by linarith
    obtain ⟨f',hf'⟩ := near_packing (g y) c hdist f hf
    apply hpack j c hcC f'
    intro i k hn
    linarith [hf' i k hn]

end BCZ
