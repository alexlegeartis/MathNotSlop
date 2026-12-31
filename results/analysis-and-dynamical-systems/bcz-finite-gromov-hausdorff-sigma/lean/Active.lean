import Operations
import Marker
import Packing
noncomputable section
open Set Function
namespace BCZ

theorem ghProd_fromFinite {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) : ghProd (fromFinite D) (fromFinite E)=fromFinite (D.sumProd E) := by
  unfold fromFinite
  rw [ghProd_mk]
  change fromFinite ((Code.ofFinite D).D.sumProd (Code.ofFinite E).D)=fromFinite _
  apply fromFinite_equiv _ _ ((Code.equivOfFinite D).symm.prodCongr (Code.equivOfFinite E).symm)
  intro x y
  rfl

theorem fromFinite_isometry {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) (hD:D.Separating) (hE:E.Separating)
    (he:fromFinite D=fromFinite E) :
    ∃ e:α≃β,∀ x y,E.d (e x) (e y)=D.d x y := by
  have hd : (Code.ofFinite D).D.Separating := by
    intro x y h
    apply (Code.equivOfFinite D).symm.injective
    exact hD _ _ h
  have hh : (Code.ofFinite E).D.Separating := by
    intro x y h
    apply (Code.equivOfFinite E).symm.injective
    exact hE _ _ h
  obtain ⟨e,h⟩ := (mkGH_equiv_iff _ _ hd hh).mp he
  let f := (Code.equivOfFinite D).trans (e.trans (Code.equivOfFinite E).symm)
  refine ⟨f,?_⟩
  intro x y
  have H := h (Code.equivOfFinite D x) (Code.equivOfFinite D y)
  rw [Code.ofFinite_d] at H
  exact H

-- The zero-scale factor is represented by one point, never by a
-- nonseparating metric when recovering a marker from a clique.
def active {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s) : Code :=
  if _h:0<s then ⟨n,hn,(markerPD a).scale s hs⟩ else point

theorem active_pos {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0<s) :
    active a n hn s hs.le=⟨n,hn,(markerPD a).scale s hs.le⟩ := by
  unfold active; rw [dif_pos hs]
theorem active_zero {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) :
    active a n hn 0 (by norm_num)=point := by
  unfold active; rw [dif_neg (by norm_num)]
theorem active_sep {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s) :
    (active a n hn s hs).D.Separating := by
  by_cases hp : 0<s
  · rw [active_pos a n hn s hp]
    exact PD.scale_sep (marker_sep a) hp
  · have he:s=0 := by linarith
    subst s; rw [active_zero]
    intro x y _; exact Subsingleton.elim _ _

theorem active_gh {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s) :
    mkGH (active a n hn s hs)=ghScale s hs (mkGH ⟨n,hn,markerPD a⟩) := by
  by_cases hp : 0<s
  · rw [active_pos a n hn s hp,ghScale_mk]
  · have he:s=0 := by linarith
    subst s; rw [active_zero,ghScale_zero]; rfl

theorem active_packing {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s)
    (hp:0<s) (r:ℝ) (hr:r≤s) :
    ∃ f:Fin n→Fin (active a n hn s hs).n,Packing (active a n hn s hs).D r f := by
  rw [active_pos a n hn s hp]
  refine ⟨id,?_⟩
  intro i j h
  change r≤s*markLen a i j
  have H := mul_le_mul_of_nonneg_left (markLen_bounds a h).1 hs
  linarith

end BCZ
