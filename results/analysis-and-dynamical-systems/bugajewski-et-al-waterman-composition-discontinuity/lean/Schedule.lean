import NullSet
import Overlap
namespace Water
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
abbrev Pos := {a : ℝ // 0<a}
structure Stage (m j : ℕ) (a : Pos) where
  odd : Pos
  next : Pos
  eps : Pos
  n : ℕ
  odd_lt : odd.val<a.val
  next_lt : next.val<odd.val
  eps_le : eps.val≤a.val/4
  eps_small : eps.val≤1/((j:ℝ)+1)
  grid_odd : r n<odd.val
  grid_eps : r n<eps.val/2
  enough : m≤K mark n
  odd_mass : volume (cthickening odd.val (E m))<ENNReal.ofReal (eps.val/100)
  next_mass : volume (cthickening next.val (E m))<ENNReal.ofReal (r n/100)
theorem stage_exists {m : ℕ} (hm : 0<m) (j : ℕ) (a : Pos) : Nonempty (Stage m j a) := by
  let e := min (a.val/4) (1/((j:ℝ)+1))
  have he : 0<e := lt_min (by have := a.property; positivity) (by positivity)
  have hc := E_compact m
  have hz := E_null hm
  obtain ⟨b,hb,hb',hB⟩:=WaterSlope.small hc hz (show 0<e/100 by positivity) a.property
  have hr : ∀ᶠ n in atTop,r n<min b (e/2) := r_zero.eventually (gt_mem_nhds (lt_min hb (by positivity)))
  obtain ⟨n,hn,hn'⟩:=((K_diverge.eventually_ge_atTop m).and hr).exists
  obtain ⟨c,hc0,hc',hC⟩:=WaterSlope.small hc hz (show 0<r n/100 by have := r_pos n; positivity) hb
  exact ⟨⟨⟨b,hb⟩,⟨c,hc0⟩,⟨e,he⟩,n,hb',hc',min_le_left _ _,min_le_right _ _,
    hn'.trans_le (min_le_left _ _),hn'.trans_le (min_le_right _ _),hn,hB,hC⟩⟩
def pick {m : ℕ} (hm : 0<m) (j : ℕ) (a : Pos) : Stage m j a := Classical.choice (stage_exists hm j a)
def evenRad {m : ℕ} (hm : 0<m) : ℕ→Pos
  | 0=>⟨1,by norm_num⟩
  | j+1=>(pick hm j (evenRad hm j)).next
def stage {m : ℕ} (hm : 0<m) (j : ℕ) := pick hm j (evenRad hm j)
def radius {m : ℕ} (hm : 0<m) (n : ℕ) : ℝ :=
  if n%2=0 then (evenRad hm (n/2)).val else (stage hm (n/2)).odd.val
theorem rad_even {m : ℕ} (hm : 0<m) (j : ℕ) : radius hm (2*j)=(evenRad hm j).val := by
  simp [radius,show (2*j)%2=0 by omega,show (2*j)/2=j by omega]
theorem rad_odd {m : ℕ} (hm : 0<m) (j : ℕ) : radius hm (2*j+1)=(stage hm j).odd.val := by
  unfold radius
  rw [if_neg (by omega : ¬ (2*j+1)%2=0),show (2*j+1)/2=j by omega]
theorem rad_next {m : ℕ} (hm : 0<m) (j : ℕ) : radius hm (2*j+2)=(stage hm j).next.val := by
  rw [show 2*j+2=2*(j+1) by omega,rad_even,evenRad,stage]
theorem radius_anti {m : ℕ} (hm : 0<m) : Antitone (radius hm) := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : n%2=0
  · have H : n=2*(n/2) := by omega
    rw [H,rad_odd,rad_even]
    exact (stage hm (n/2)).odd_lt.le
  · have H : n=2*(n/2)+1 := by omega
    rw [H,show 2*(n/2)+1+1=2*(n/2)+2 by omega,rad_next,rad_odd]
    exact (stage hm (n/2)).next_lt.le
def U {m : ℕ} (hm : 0<m) (n : ℕ) := cthickening (radius hm n) (E m)
theorem Uanti {m : ℕ} (hm : 0<m) : Antitone (U hm) := fun _ _ h=>cthickening_mono (radius_anti hm h) _
theorem Umeas {m : ℕ} (hm : 0<m) (n : ℕ) : MeasurableSet (U hm n) := isClosed_cthickening.measurableSet
theorem oddMass {m : ℕ} (hm : 0<m) (j : ℕ) :
    volume (U hm (2*j+1))<ENNReal.ofReal ((stage hm j).eps.val/100) := by
  rw [U,rad_odd]; exact (stage hm j).odd_mass
theorem nextMass {m : ℕ} (hm : 0<m) (j : ℕ) :
    volume (U hm (2*j+2))<ENNReal.ofReal (r (stage hm j).n/100) := by
  rw [U,rad_next]; exact (stage hm j).next_mass
theorem slopeMeas {m : ℕ} (hm : 0<m) : MeasurableSet (WaterSlope.oddRings (U hm)) := by
  unfold WaterSlope.oddRings
  exact MeasurableSet.iUnion (fun j=>(Umeas hm _).diff (Umeas hm _))
theorem safe_in_odd {m : ℕ} (hm : 0<m) (j q : ℕ) (hq : q<2^(stage hm j).n)
    (hs : safe m (stage hm j).n q) :
    Ioc ((q:ℝ)*r (stage hm j).n) ((q+1:ℝ)*r (stage hm j).n) ⊆ U hm (2*j+1) := by
  let st:=stage hm j
  let y:=(q:ℝ)*r st.n
  have he : y∈E m := safe_left hm st.enough hs hq
  intro z hz
  change z∈cthickening (radius hm (2*j+1)) (E m)
  rw [rad_odd]
  apply mem_cthickening_of_dist_le z y _ _ he
  rw [Real.dist_eq,abs_of_nonneg (by dsimp [y]; linarith [hz.1])]
  dsimp [y]
  nlinarith [hz.2,st.grid_odd]
theorem safe_shift_even {m : ℕ} (hm : 0<m) (j q : ℕ) (hq : q<2^(stage hm j).n)
    (hs : safe m (stage hm j).n q) {δ : ℝ} (hd : 0≤δ) (hd' : δ≤(stage hm j).eps.val) :
    Ioc ((q:ℝ)*r (stage hm j).n+δ) ((q:ℝ)*r (stage hm j).n+r (stage hm j).n+δ) ⊆ U hm (2*j) := by
  let st:=stage hm j
  let y:=(q:ℝ)*r st.n
  have he : y∈E m := safe_left hm st.enough hs hq
  intro z hz
  change z∈cthickening (radius hm (2*j)) (E m)
  rw [rad_even]
  apply mem_cthickening_of_dist_le z y _ _ he
  rw [Real.dist_eq,abs_of_nonneg (by dsimp [y]; linarith [hz.1])]
  dsimp [y]
  linarith [hz.2,st.grid_eps,st.eps_le]
end
end Water
