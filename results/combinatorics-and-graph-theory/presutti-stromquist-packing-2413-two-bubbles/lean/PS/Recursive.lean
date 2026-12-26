import PS.Grid

/-! Compute the recursive contribution by repeated substitution.
A layer is a weighted permutation, with the two linear orders recorded
separately so no choices of ranks intervene. -/
noncomputable section
namespace PS
open Filter Topology Finset Cloud Sig Classical

structure Plot where
  I : Type
  fin : Fintype I
  X : Type
  Y : Type
  ox : LinearOrder X
  oy : LinearOrder Y
  x : I → X
  y : I → Y
  w : I → ℝ
  mass : ∑ i, w i = 1
  nn : ∀ i, 0 ≤ w i
  hx : Function.Injective x
  hy : Function.Injective y

attribute [instance] Plot.fin Plot.ox Plot.oy

namespace Plot

def leaf : Plot where
  I := Unit
  fin := inferInstance
  X := ℕ
  Y := ℕ
  ox := inferInstance
  oy := inferInstance
  x := fun _ => 0
  y := fun _ => 0
  w := fun _ => 1
  mass := by simp
  nn := by simp
  hx := fun _ _ _ => Subsingleton.elim _ _
  hy := fun _ _ _ => Subsingleton.elim _ _

lemma pair_inj {I J X Y : Type} {x : I → X} {y : J → Y} (hx : Function.Injective x)
    (hy : Function.Injective y) : Function.Injective (inside x y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have e : (x a,y b) = (x c,y d) := congrArg ofLex h
  exact Prod.ext (hx (congrArg Prod.fst e)) (hy (congrArg Prod.snd e))

def point (P : Plot) : P.I := Classical.choice (by
  by_contra! h
  have hm := P.mass
  simp at hm)

def fill (P Q : Plot) (m : P.I → Prop) (i : P.I) (j : Q.I) : ℝ :=
  if m i then Q.w j else if j = Q.point then 1 else 0

lemma fill_mass (P Q : Plot) (m : P.I → Prop) (i) : ∑ j, P.fill Q m i j = 1 := by
  by_cases h : m i <;> simp [fill,h,Q.mass]

def subst (P Q : Plot) (m : P.I → Prop) : Plot where
  I := P.I × Q.I
  fin := inferInstance
  X := P.X ×ₗ Q.X
  Y := P.Y ×ₗ Q.Y
  ox := inferInstance
  oy := inferInstance
  x := inside P.x Q.x
  y := inside P.y Q.y
  w := fun i => P.w i.1 * P.fill Q m i.1 i.2
  mass := by simp only [Fintype.sum_prod_type, ← mul_sum, fill_mass, mul_one, P.mass]
  nn := by
    intro i
    apply mul_nonneg (P.nn _)
    unfold fill
    split
    · exact Q.nn _
    · split <;> simp
  hx := pair_inj P.hx Q.hx
  hy := pair_inj P.hy Q.hy

def repeatIn (P : Plot) (m : P.I → Prop) : ℕ → Plot
  | 0 => leaf
  | n+1 => P.subst (repeatIn P m n) m

def density (P : Plot) := 24 * score P.w P.x P.y
def coeff (P : Plot) (m : P.I → Prop) := ∑ i, P.w i ^ 4 * if m i then (1:ℝ) else 0

lemma recurrence (P Q : Plot) (m : P.I → Prop) :
    (P.subst Q m).density = P.density + P.coeff m * Q.density := by
  have hs (i) : score (P.fill Q m i) Q.x Q.y =
      (if m i then (1:ℝ) else 0) * score Q.w Q.x Q.y := by
    by_cases h : m i
    · unfold fill; simp [h]
    · simp [fill,h,score,ite_mul,mul_ite]
      simp [hit]
  change 24 * score (fun i : P.I × Q.I => P.w i.1 * P.fill Q m i.1 i.2)
    (inside P.x Q.x) (inside P.y Q.y) = _
  rw [inflate_by P.w (P.fill Q m) _ _ _ _ (fill_mass P Q m) P.hx P.hy]
  unfold density coeff
  simp only [hs, ← mul_assoc, ← sum_mul]
  ring

theorem depth_limit (P : Plot) (m : P.I → Prop) (h : P.coeff m < 1) :
    Tendsto (fun k => (P.repeatIn m k).density) atTop (𝓝 (P.density / (1-P.coeff m))) := by
  let r := P.density / (1-P.coeff m)
  have eq : r*(1-P.coeff m) = P.density := div_mul_cancel₀ _ (by linarith)
  have hl : 0 ≤ P.coeff m := sum_nonneg (fun _ _ => mul_nonneg (by positivity)
    (by split <;> simp))
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one hl h
  have limit := (f.mul_const (leaf.density-r)).const_add r
  simp only [zero_mul,add_zero] at limit
  apply limit.congr
  intro k
  induction k with
  | zero => simp [repeatIn]
  | succ k ih =>
    simp only [repeatIn, recurrence, pow_succ] at *
    rw [← ih]
    linarith

end Plot

def normalize (L : Cloud Pt) (m : L.mass = 4)
    (hx : Function.Injective (Prod.fst ∘ L.pos)) (hy : Function.Injective (Prod.snd ∘ L.pos)) :
    Plot where
  I := L.I
  fin := L.fin
  X := Axis
  Y := Axis
  ox := inferInstance
  oy := inferInstance
  x := Prod.fst ∘ L.pos
  y := Prod.snd ∘ L.pos
  w := fun i => L.w i * (1/4)
  mass := by rw [← sum_mul]; change L.mass * _ = _; rw [m]; norm_num
  nn := fun i => mul_nonneg (L.nonneg i) (by norm_num)
  hx := hx
  hy := hy

def masked (L : Cloud Pt) (i : L.I) := mark (L.pos i)

theorem grid_depth {u : ℝ → ℝ} {a b c d : ℝ} {r : Rows} (p : Profile u)
    (h : Bands u a b c) (g : Grid u a b c d 1 r) (hd : 0 < d) :
    ∃ m hx hy, Tendsto (fun k =>
      ((normalize r.plot m hx hy).repeatIn (masked r.plot) k).density) atTop
      (𝓝 (24 * count r.plot / 4^4 / (1 - bonus a b c/64))) := by
  obtain ⟨s,scan,j,k⟩ := g.read
  obtain ⟨f,b₀⟩ := h.fit p
  have hs := (scan.valid p h.c0 le_rfl (f.weaken h.c0 hd.le) b₀).2.1
  have dr : Draw s r.plot := ⟨_,_,_,j,k,rfl⟩
  obtain ⟨hx,hy,m,_⟩ := dr.plot hs.width
  let L := r.plot
  let P := normalize L m hx hy
  have eq : P.coeff (masked L) = bonus a b c/64 := by
    calc
      _ = tagged L (fun y => mask (ofLex y.1).2) * (1/4)^4 := by
        change (∑ i : L.I, (L.w i * (1/4))^4 *
          (if masked L i then (1:ℝ) else 0)) = _
        unfold tagged
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        simp only [masked,mark,mask]
        ring_nf
      _ = _ := by rw [g.tagged_plot]; ring
  have hv : P.density = 24 * count L / 4^4 := by
    change 24 * score (fun i => L.w i*(1/4)) (Prod.fst ∘ L.pos) (Prod.snd ∘ L.pos) = _
    rw [count_score, mul_div_assoc]
    congr 1
    simp only [score, div_eq_mul_inv, sum_mul]
    iterate 4 apply sum_congr rfl; intro _ _
    ring
  refine ⟨m,hx,hy,?_⟩
  rw [← hv,← eq]
  exact P.depth_limit _ (by rw [eq]; linarith [h.small])

/-- Independent sampling in the recursive order model. First increase
the depth in the designated boxes only, then shrink the mesh. -/
def OrderRate (u : ℝ → ℝ) (a b c r : ℝ) :=
  ∃ d L z, Grids u a b c d L ∧
    (∀ n, ∃ m hx hy, Tendsto (fun k =>
      ((normalize (L n) m hx hy).repeatIn (masked (L n)) k).density) atTop (𝓝 (z n))) ∧
    Tendsto z atTop (𝓝 r)

theorem orderRate_iff {u : ℝ → ℝ} {a b c : ℝ} (p : Profile u) (h : Bands u a b c)
    (r : ℝ) : OrderRate u a b c r ↔ r = rate u (bonus a b c) := by
  have depths {d L} (t : Grids u a b c d L) (n) : ∃ m hx hy,
      Tendsto (fun k => ((normalize (L n) m hx hy).repeatIn (masked (L n)) k).density)
        atTop (𝓝 (24 * count (L n) / 4^4 / (1 - bonus a b c/64))) := by
    obtain ⟨r,gr,e⟩ := t.2.2 n
    rw [e]
    exact grid_depth p h gr (t.1 n)
  have limit {d L} (t : Grids u a b c d L) :
      Tendsto (fun n => 24 * count (L n) / 4^4 / (1 - bonus a b c/64))
        atTop (𝓝 (rate u (bonus a b c))) := by
    obtain ⟨f,hb⟩ := h.fit p
    choose s ht dr using t.tracks.2.2
    have lim := (scan_limit p h.c0 f hb d t.1 t.2.1 s ht).1
    refine (lim.div_const (1-bonus a b c/64)).congr (fun n => ?_)
    have hs := ((ht n).valid p h.c0 le_rfl (f.weaken h.c0 (t.1 n).le) hb).2.1
    rw [(dr n).plot hs.width |>.2.2.2.2]
    ring
  constructor
  · rintro ⟨d,L,z,t,dep,lim⟩
    refine tendsto_nhds_unique lim ((limit t).congr (fun n => ?_))
    obtain ⟨m,x,y,k⟩ := depths t n
    obtain ⟨m',x',y',k'⟩ := dep n
    exact tendsto_nhds_unique k k'
  · rintro rfl
    obtain ⟨d,L,t⟩ := grids_exist p h
    exact ⟨d,L,_,t,depths t,limit t⟩

theorem OrderRate.le {u : ℝ → ℝ} {a b c r : ℝ} (o : OrderRate u a b c r) :
    r ≤ packing := by
  obtain ⟨_,_,_,_,d,z⟩ := o
  refine le_of_tendsto z (Eventually.of_forall fun n => ?_)
  obtain ⟨_,_,_,lim⟩ := d n
  have h (P : Plot) : P.density ≤ packing :=
    mul_le_mul_of_nonneg_left (score_le _ _ _ P.nn P.mass.le) (by norm_num)
  exact le_of_tendsto lim (Eventually.of_forall fun k => h _)

theorem Bands.exact_rate {u : ℝ → ℝ} {a b c : ℝ} (h : Bands u a b c) (p : Profile u) :
    OrderRate u a b c (rate u (bonus a b c)) := (orderRate_iff p h _).mpr rfl

theorem Bands.lower {u : ℝ → ℝ} {a b c : ℝ} (h : Bands u a b c) (p : Profile u) :
    rate u (bonus a b c) ≤ packing := (h.exact_rate p).le

end PS
