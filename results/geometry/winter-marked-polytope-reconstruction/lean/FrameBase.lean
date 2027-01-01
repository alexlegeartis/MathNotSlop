import ApexAlgebra
open scoped BigOperators
namespace Winter
noncomputable section

/-- Ordinary orthogonal projection onto the span of a finite family. -/
def OrthogonalProjectionInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V) (x : Pt d),
    ∃ w : V → ℝ, supported F w ∧
      ∀ j ∈ F, ip (x-combo p w) (p j)=0

/-- A facet's affine span has codimension one in its containing face.
    Since zero lies in the smaller face, a single exterior vertex of
    the larger face completes its linear span. -/
def FacetSpanInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F H : Finset V),
    IsPoly p → FacetWithin p H F → RelIntZero p F →
    ∀ i ∈ H, i ∉ F → ∀ j ∈ H,
      ∃ (w : V → ℝ) (a : ℝ), supported F w ∧
        p j=combo p w+sm a (p i)

/-- The two facets on a ridge are distinct hyperplanes in the intrinsic affine
    hull. Their sum spans that hull. A nonridge vertex in each completes the
    span of the ridge. This is the ordinary codimension-two dimension formula. -/
def RidgeSpanInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V) (G : Bool → Finset V),
    IsPoly p → Ridge p F → RidgePair p F G → RelIntZero p F →
    ∀ i ∈ G false, i ∉ F → ∀ j ∈ G true, j ∉ F →
      ∀ k, ∃ (w : V → ℝ) (a b : ℝ), supported F w ∧
        p k=combo p w+sm a (p i)+sm b (p j)

/-- Every ridge belongs to exactly two facets; their intersection is the ridge. -/
def RidgePairInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V), IsPoly p → Ridge p F →
    ∃ G : Bool → Finset V, RidgePair p F G

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {p : V → Pt d} {F H : Finset V}

theorem sm_add {d : ℕ} (a : ℝ) (v w : Pt d) :
    sm a (v+w)=sm a v+sm a w := by
  funext k
  simp [sm,mul_add]

theorem sm_sm {d : ℕ} (a b : ℝ) (v : Pt d) :
    sm a (sm b v)=sm (a*b) v := by
  funext k
  simp [sm,mul_assoc]

theorem ip_supported_zero {a : Pt d} (h : ∀ i ∈ F, ip a (p i)=0)
    {w : V → ℝ} (hw : supported F w) : ip a (combo p w)=0 := by
  rw [ip_combo]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ F
  · simp [h i hi]
  · simp [hw i hi]

structure RayData (p : V → Pt d) (F H : Finset V) where
  u : Pt d
  unit : r2 u=1
  orth : ∀ i ∈ F, ip u (p i)=0
  w : V → V → ℝ
  lam : V → ℝ
  supp : ∀ i ∈ H, supported F (w i)
  nonneg : ∀ i ∈ H, 0 ≤ lam i
  positive : ∀ i ∈ H, i ∉ F → 0 < lam i
  decomp : ∀ i ∈ H, p i=combo p (w i)+sm (lam i) u

/-- Construct the inward ray using only orthogonal projection and the
    elementary affine-span completion theorem. The sign of every residual
    is proved from a supporting functional, not assumed. -/
theorem ray_data (op : OrthogonalProjectionInput) (fs : FacetSpanInput)
    (hp : IsPoly p) (hflag : FacetWithin p H F) (hr : RelIntZero p F)
    (i : V) (hi : i ∈ H) (hnot : i ∉ F) : Nonempty (RayData p F H) := by
  classical
  obtain ⟨n,c,hc⟩ := hflag.2.1
  have hc0 := (support_slack hr hc).2.mpr (Finset.Subset.refl F)
  subst c
  have hbase : ip n (p i)<0 := lt_of_le_of_ne (hc i).1
    (fun h => hnot ((hc i).2.mpr h))
  have hz : ∀ j ∈ F, ip n (p j)=0 := fun j hj => (hc j).2.mp hj
  obtain ⟨w0,hw0,ho⟩ := op p F (p i)
  let r := p i-combo p w0
  have hnr : ip n r = ip n (p i) := by
    rw [show r=p i-combo p w0 from rfl,ip_sub,ip_supported_zero hz hw0,sub_zero]
  have hrne : r ≠ 0 := by
    intro h
    rw [h] at hnr
    simp [ip] at hnr hbase
    linarith
  have hrr : 0 < r2 r := lt_of_le_of_ne (r2_nonneg r)
    (Ne.symm (fun h => hrne (r2_eq_zero.mp h)))
  let ρ := Real.sqrt (r2 r)
  have hρ : 0 < ρ := Real.sqrt_pos.2 hrr
  have hρ2 : ρ^2=r2 r := Real.sq_sqrt hrr.le
  let u := sm (1/ρ) r
  have hunit : r2 u=1 := by
    rw [show u=sm (1/ρ) r from rfl,r2_sm,← hρ2]
    field_simp [hρ.ne']
  have huorth (j : V) (hj : j ∈ F) : ip u (p j)=0 := by
    rw [ip_symm,show u=sm (1/ρ) r from rfl,ip_sm,ip_symm (p j) r,ho j hj,mul_zero]
  have hri : r=sm ρ u := by
    funext k
    simp [u,sm]
    field_simp [hρ.ne']
  have hpi : p i=combo p w0+sm ρ u := by
    rw [← hri]
    change p i=combo p w0+(p i-combo p w0)
    abel
  have hde (j : V) (hj : j ∈ H) :
      ∃ (w : V → ℝ) (a : ℝ), supported F w ∧ 0 ≤ a ∧
        (j ∉ F → 0 < a) ∧ p j=combo p w+sm a u := by
    obtain ⟨w,a,hw,hde⟩ := fs p F H hp hflag hr i hi hnot j hj
    have hline : ip n (p j)=a*ip n (p i) := by
      conv_lhs => rw [hde,ip_add,ip_supported_zero hz hw,ip_sm,zero_add]
    have ha : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      have hh := mul_pos_of_neg_of_neg hneg hbase
      linarith [(hc j).1]
    have hpos (hnF : j ∉ F) : 0 < a := by
      have hh : ip n (p j)<0 := lt_of_le_of_ne (hc j).1
        (fun h => hnF ((hc j).2.mpr h))
      by_contra hn
      push Not at hn
      have hz : a=0 := le_antisymm hn ha
      rw [hz,zero_mul] at hline
      linarith
    let W := w+fun k => a*w0 k
    refine ⟨W,a*ρ,?_,mul_nonneg ha hρ.le,fun h => mul_pos (hpos h) hρ,?_⟩
    · intro k hk
      simp [W,hw k hk,hw0 k hk]
    · rw [hde,hpi,sm_add,sm_sm,show W=w+(fun k => a*w0 k) from rfl,combo_add,
        combo_sm p w0 a]
      abel
  let w (j : V) := if hj : j ∈ H then Classical.choose (hde j hj) else 0
  let a (j : V) := if hj : j ∈ H then Classical.choose (Classical.choose_spec (hde j hj)) else 0
  have hW (j : V) (hj : j ∈ H) : supported F (w j) ∧ 0 ≤ a j ∧
      (j ∉ F → 0 < a j) ∧ p j=combo p (w j)+sm (a j) u := by
    simp only [w,a,dif_pos hj]
    exact Classical.choose_spec (Classical.choose_spec (hde j hj))
  exact ⟨⟨u,hunit,huorth,w,a,fun j hj => (hW j hj).1,
    fun j hj => (hW j hj).2.1,fun j hj => (hW j hj).2.2.1,
    fun j hj => (hW j hj).2.2.2⟩⟩

end
end Winter
