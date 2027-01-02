import Geo
namespace GreedyCut
open Set
noncomputable section
variable {n : ℕ} {v : Fin n → Pt}
def cyclicCCW (v : Fin n → Pt) : Prop := 3 ≤ n ∧ Function.Injective v ∧
  ∀ i j k, i < j → j < k → 0 < det (v j - v i) (v k - v i)
def arcHull (v : Fin n → Pt) (i j : Fin n) (s t : ℝ) :=
  convexHull ℝ (insert (edge v i s) (insert (edge v j t) (v '' Set.Ioc i j)))
def otherHull (v : Fin n → Pt) (i j : Fin n) (s t : ℝ) :=
  convexHull ℝ (insert (edge v i s) (insert (edge v j t) (v '' (Set.Ioc i j)ᶜ)))
/-- External polygon facts, no fixed area, optimization or witness. -/
structure PolygonFacts (v : Fin n → Pt) : Prop where
  area : 2 * areaR (region v) = polygon2 v
  boundary : ∀ x ∈ frontier (region v), ∃ i s, s ∈ Icc (0:ℝ) 1 ∧ x = edge v i s
  chord : ∀ {A B x y}, SplitR (region v) A B x y →
    x ∈ frontier (region v) ∧ y ∈ frontier (region v) ∧
    ∀ i s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → x = edge v i s → y ≠ edge v i t
  shoelace : ∀ i j s t, i < j → s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    2 * areaR (arcHull v i j s t) = cap2 v i j s t ∧
    2 * areaR (otherHull v i j s t) = polygon2 v - cap2 v i j s t
  clip : ∀ i j s t, i < j → s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    0 < areaR (arcHull v i j s t) → 0 < areaR (otherHull v i j s t) →
    SplitR (region v) (arcHull v i j s t) (otherHull v i j s t) (edge v i s) (edge v j t)
  unique : ∀ {A B} i j s t, i < j → s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    SplitR (region v) A B (edge v i s) (edge v j t) →
    (A = arcHull v i j s t ∧ B = otherHull v i j s t) ∨
    (B = arcHull v i j s t ∧ A = otherHull v i j s t)
def PolygonInput := ∀ {m : ℕ} (p : Fin m → Pt), cyclicCCW p → PolygonFacts p
variable {K A B : Set Pt} {x y : Pt}
lemma SplitR.revXY (h : SplitR K A B x y) : SplitR K A B y x :=
  ⟨h.parent,h.left,h.right,h.cover,h.seam.trans (segment_symm _ _ _),h.apart,h.area,
   by rw [dist_comm]; exact h.per⟩
lemma SplitR.revAB (h : SplitR K A B x y) : SplitR K B A x y :=
  ⟨h.parent,h.right,h.left,(union_comm _ _).trans h.cover,(inter_comm _ _).trans h.seam,
    h.apart.symm,by rw [add_comm]; exact h.area,by rw [add_comm]; exact h.per⟩
lemma extractR (f : PolygonFacts v) (h : SplitR (region v) A B x y) :
    ∃ i j s t, admissible v (2 * areaR A) i j s t ∧
    ((x = edge v i s ∧ y = edge v j t) ∨ (y = edge v i s ∧ x = edge v j t)) := by
  obtain ⟨hx,hy,hn⟩ := f.chord h
  obtain ⟨i,s,hs,rfl⟩ := f.boundary x hx
  obtain ⟨j,t,ht,rfl⟩ := f.boundary y hy
  have aux (k l : Fin n) (u w : ℝ) (kl : k < l) (hu : u ∈ Icc (0:ℝ) 1)
      (hw : w ∈ Icc (0:ℝ) 1) (r : SplitR (region v) A B (edge v k u) (edge v l w)) :
      admissible v (2 * areaR A) k l u w := by
    refine ⟨kl,hu,hw,?_⟩
    obtain ⟨ha,hb⟩ := f.shoelace k l u w kl hu hw
    rcases f.unique k l u w kl hu hw r with ⟨e,_⟩ | ⟨_,e⟩
    · left; rw [e,ha]
    · right; rw [e,hb]; ring
  rcases lt_trichotomy i j with hij|e|hji
  · exact ⟨i,j,s,t,aux i j s t hij hs ht h,Or.inl ⟨rfl,rfl⟩⟩
  · subst j; exact (hn i s t hs ht rfl rfl).elim
  · exact ⟨j,i,t,s,aux j i t s hji ht hs h.revXY,Or.inr ⟨rfl,rfl⟩⟩
lemma realizeR (f : PolygonFacts v) {a : ℝ} (ha : 0 < a) (hb : a < areaR (region v))
    {i j : Fin n} {s t : ℝ} (h : admissible v (2*a) i j s t) :
    admissibleR (region v) a (edge v i s) (edge v j t) := by
  obtain ⟨ij,hs,ht,e⟩ := h
  obtain ⟨p,q⟩ := f.shoelace i j s t ij hs ht
  have r := f.area
  rcases e with e|e
  · exact ⟨_,_,f.clip i j s t ij hs ht (by linarith) (by linarith),by linarith⟩
  · exact ⟨_,_,(f.clip i j s t ij hs ht (by linarith) (by linarith)).revAB,by linarith⟩
end
end GreedyCut
