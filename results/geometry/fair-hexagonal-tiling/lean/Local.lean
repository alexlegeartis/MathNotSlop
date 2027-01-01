import Cluster
namespace Honey
noncomputable section
abbrev Move := Fin 24 → Raw
abbrev LocalEdge := Fin 19 × Fin 6
def lookup (v : Cell) (w : Move) : Raw :=
  if h : ∃ m, movable m=v then w (Classical.choose h) else 0
theorem lookup_value (w : Move) (m : Fin 24) : lookup (movable m) w=w m := by
  unfold lookup
  rw [dif_pos ⟨m,rfl⟩]
  congr 1
  exact movable_inj (Classical.choose_spec (show ∃ j, movable j=movable m from ⟨m,rfl⟩))
theorem lookup_zero (w : Move) (v : Cell) (h : ¬∃ m, movable m=v) : lookup v w=0 := by
  simp [lookup,h]
theorem lookup_zeroMove (v : Cell) : lookup v (0:Move)=0 := by
  unfold lookup; split <;> rfl
def locRaw (t : ℝ) (w : Move) (i : Fin 19) (k : Fin 6) : Raw :=
  base t (vertex (cluster i) k) + lookup (vertex (cluster i) k) w
def locPoly (t : ℝ) (w : Move) (i : Fin 19) : Polygon :=
  fun k => physical (locRaw t w i k)
theorem locRaw_zero (t : ℝ) (i : Fin 19) (k : Fin 6) :
    locRaw t 0 i k=base t (vertex (cluster i) k) := by simp [locRaw,lookup_zeroMove]
theorem locPoly_zero (t : ℝ) (i : Fin 19) : locPoly t 0 i=basePoly t (cluster i) := by
  funext k; simp [locPoly,locRaw_zero,basePoly]
def area2 (q : Polygon) : ℝ := ∑ k, det (q k) (q (k+1))
def Hlen (v : Raw) : ℝ := Real.sqrt (v.1^2+3*v.2^2)
def edgeLen (t : ℝ) (w : Move) (i : Fin 19) (k : Fin 6) : ℝ :=
  Hlen (locRaw t w i (k+1)-locRaw t w i k)
def Hperim (t : ℝ) (w : Move) (i : Fin 19) : ℝ := ∑ k, edgeLen t w i k
theorem physical_det (a b : Raw) : det (physical a) (physical b)=s/2*det a b := by
  simp [physical,det]; ring
theorem area_phys (q : Polygon) :
    area (fun k => physical (q k)) = s/4*area2 q := by
  simp only [area,physical_det,← Finset.mul_sum,area2]
  ring
theorem len_phys (v : Raw) : len (physical v)=Hlen v/2 := by
  have h : 0 ≤ v.1^2+3*v.2^2 := by positivity
  have E : lensq (physical v)=(v.1^2+3*v.2^2)*(1/4) := by
    unfold lensq dot physical
    have H := s_sq
    ring_nf at H ⊢
    rw [H]
    ring
  unfold len Hlen
  rw [E,Real.sqrt_mul h]
  norm_num [show Real.sqrt (1/4:ℝ)=1/2 by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]; norm_num]
  ring
theorem perimeter_phys (t : ℝ) (w : Move) (i : Fin 19) :
    perimeter (locPoly t w i)=Hperim t w i/2 := by
  unfold perimeter side Hperim edgeLen locPoly
  simp only [← physical_sub,len_phys,Finset.sum_div]
def constraint (t : ℝ) (w : Move) : (Fin 18 → ℝ) × (Fin 19 → ℝ) :=
  (fun i => area2 (locRaw t w i.castSucc), fun i => Hperim t w i)
def fixedArea (t : ℝ) (w : Move) (i : Fin 19) : Prop :=
  area2 (locRaw t w i)=area2 (locRaw t 0 i)
def fixedPerim (t : ℝ) (w : Move) (i : Fin 19) : Prop :=
  Hperim t w i=Hperim t 0 i
theorem constraint_area (t : ℝ) (w : Move) (h : constraint t w=constraint t 0) (i : Fin 18) :
    fixedArea t w i.castSucc := by
  exact congrFun (congrArg Prod.fst h) i
theorem constraint_perim (t : ℝ) (w : Move) (h : constraint t w=constraint t 0) (i : Fin 19) :
    fixedPerim t w i := by
  exact congrFun (congrArg Prod.snd h) i
theorem fixed_area_phys (t : ℝ) (w : Move) (i : Fin 19) (h : fixedArea t w i) :
    area (locPoly t w i)=3*s := by
  rw [show locPoly t w i = fun k => physical (locRaw t w i k) by rfl, area_phys,h]
  rw [← area_phys,← show locPoly t 0 i = fun k => physical (locRaw t 0 i k) by rfl,locPoly_zero,base_area]
theorem fixed_perim_phys (t : ℝ) (w : Move) (i : Fin 19) (h : fixedPerim t w i) :
    perimeter (locPoly t w i)=perimeter (basePoly t 0) := by
  rw [perimeter_phys,h,← perimeter_phys,locPoly_zero,base_perimeter]
def vtx₀ (e : LocalEdge) : Cell := vertex (cluster e.1) e.2
def vtx₁ (e : LocalEdge) : Cell := vertex (cluster e.1) (e.2+1)
def active (e : LocalEdge) : Prop := (∃ m, movable m=vtx₀ e) ∨ ∃ m, movable m=vtx₁ e
instance (e : LocalEdge) : Decidable (active e) := inferInstanceAs (Decidable ((∃ m : Fin 24, movable m=vtx₀ e) ∨ ∃ m : Fin 24, movable m=vtx₁ e))
end
end Honey
