import Arc
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ E]

/-- Metric neighborhood definition of openness at a point of the fixed-width
Hausdorff hyperspaces. Equality is equality of actual projected carriers. -/
def OpenAt {d : ℝ} (A : WB (Full E Z) d) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ C : WB E d, hausdorffDist C.K (project A).K<δ →
    ∃ B : WB (Full E Z) d, (project B).K=C.K ∧ hausdorffDist B.K A.K<ε

/-- The entire chain/completion/obstruction portion of the source theorem. -/
theorem arc_nonopen (PC : CompletionPrior E) (PR : ReuleauxPrior E)
    {d : ℝ} (hd : 0<d) {A : WB (Full E Z) d} (D : ArcData A) : ¬OpenAt A := by
  intro hop
  let u : E := D.dir D.a
  let v : E := D.dir D.b
  have hu : ‖u‖=1 := D.unit D.a
  have hv : ‖v‖=1 := D.unit D.b
  let x0 := plus A (embed u) (embed_unit hu)
  let y0 := plus A (embed v) (embed_unit hv)
  have hdiff : snd x0≠snd y0 := D.different
  let r := dist (snd x0) (snd y0)/3
  have hr : 0<r := div_pos (dist_pos.mpr hdiff) (by norm_num)
  let ε := modulus d r
  have hε : 0<ε := modulus_pos hd hr
  obtain ⟨δC,hδC,hopen⟩ := hop ε hε
  let δ := min (1/2:ℝ) (δC/(2*d))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hδC (by positivity))
  have hδ1 : δ≤1 := (min_le_left _ _).trans (by norm_num)
  have hδC' : δ*d<δC := by
    have hh := min_le_right (1/2:ℝ) (δC/(2*d))
    change δ≤δC/(2*d) at hh
    have hm := (le_div_iff₀ (show 0<2*d by positivity)).mp hh
    nlinarith
  let η := min (ε/2) (δ*d/20)
  have hη : 0<η := lt_min (by positivity) (by positivity)
  have hηε : η≤ε := (min_le_left _ _).trans (by linarith)
  have hηd : η≤δ*d/10 := (min_le_right _ _).trans (by nlinarith [mul_pos hδ hd])
  obtain ⟨N⟩ := arc_chain PR hd hη D
  obtain ⟨s,hs,hsp⟩ := N.neighbor
  obtain ⟨C,hF,hC⟩ := complete_near PC hd hδ.le hδ1 hηd (project A) u hu N.F
    N.near N.bound ⟨N.p,N.pmem,s,hs,hsp⟩
  obtain ⟨B,hproj,hB⟩ := hopen C (hC.trans_lt hδC')
  have hF' : N.F⊆fst '' B.K := by
    rw [←show (project B).K = fst '' B.K by rfl,hproj]
    exact hF
  obtain ⟨x,hx,hpx⟩ := hF' N.pmem
  obtain ⟨y,hy,hpy⟩ := hF' N.qmem
  have hsame := common_exterior B fst snd pyth N.F hF' N.neighbor N.path hx hpx y hy hpy
  have hpxclose : dist (fst x) (plus (project A) u hu) < ε := by
    rw [hpx]
    exact N.close_p.trans_le hηε
  have hpyclose : dist (fst y) (plus (project A) v hv) < ε := by
    rw [hpy]
    exact N.close_q.trans_le hηε
  have hxclose : dist x x0 < r := lift_near_support hd hr A B hB u hu hx hpxclose
  have hyclose : dist y y0 < r := lift_near_support hd hr A B hB v hv hy hpyclose
  have hx' : dist (snd x0) (snd x)<r := by
    rw [dist_comm]; exact (snd_dist_le x x0).trans_lt hxclose
  have hy' : dist (snd x) (snd y0)<r := by
    rw [hsame]; exact (snd_dist_le y y0).trans_lt hyclose
  have hh := dist_triangle (snd x0) (snd x) (snd y0)
  have hrdef : dist (snd x0) (snd y0)=3*r := by dsimp [r]; ring
  rw [hrdef] at hh
  linarith

/-- Dense geometric witnesses suffice for the exact stated metric openness
question. The support-perturbation density is addressed separately. -/
theorem dense_of_arc_density (PC : CompletionPrior E) (PR : ReuleauxPrior E)
    {d : ℝ} (hd : 0<d)
    (H : ∀ A0 : WB (Full E Z) d, ∀ ε>0, ∃ A : WB (Full E Z) d,
      hausdorffDist A.K A0.K<ε ∧ Nonempty (ArcData A)) :
    ∀ A0 : WB (Full E Z) d, ∀ ε>0, ∃ A : WB (Full E Z) d,
      hausdorffDist A.K A0.K<ε ∧ ¬OpenAt A := by
  intro A0 ε hε
  obtain ⟨A,hA,⟨D⟩⟩ := H A0 ε hε
  exact ⟨A,hA,arc_nonopen PC PR hd D⟩

end Baz
