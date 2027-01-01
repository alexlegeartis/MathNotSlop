import FirstPaths
import CutDisconnect
import Mathlib.Tactic.Ring
namespace Graffiti247
noncomputable section

abbrev firstGraph (k:ℕ) (hk:4≤k) : SimpleGraph (V k (2*k+1) 1) :=
  (firstModel (by omega:2≤2*k+1)).graph k

/-- The first graph has exactly the order, degree and both parameters of
Theorem 1 of Note 407, for every k≥4. -/
theorem first_family (k:ℕ) (hk:4≤k) :
  (firstGraph k hk).Connected ∧ Regular (firstGraph k hk) (2*k) ∧
  Fintype.card (V k (2*k+1) 1)=2*k^2+k+1 ∧
  gamma (firstGraph k hk)=k+1 ∧ pnum (firstGraph k hk)=k-1 := by
  refine ⟨first_connected (by omega) (by omega),?_,?_,first_gamma (by omega) (by omega),first_pnum (by omega) (by omega)⟩
  · have H := Model.regular (b:=k) (firstModel (by omega:2≤2*k+1)) (by omega)
      (fun j=>by rw [first_fiber_card]; omega)
    simpa [firstGraph] using H
  · rw [card_vertices]; ring

/-- Literal violation of the conjecture for every member of the first family. -/
theorem first_strict (k:ℕ) (hk:4≤k) : gamma (firstGraph k hk)<2*pnum (firstGraph k hk) := by
  obtain ⟨_,_,_,ha,hp⟩:=first_family k hk
  rw [ha,hp]; omega

/-- In particular the 37-vertex 8-regular counterexample. -/
theorem example37 :
  (firstGraph 4 (by decide)).Connected ∧ Regular (firstGraph 4 (by decide)) 8 ∧
  Fintype.card (V 4 9 1)=37 ∧ gamma (firstGraph 4 (by decide))=5 ∧ pnum (firstGraph 4 (by decide))=3 ∧
  gamma (firstGraph 4 (by decide)) < 2*pnum (firstGraph 4 (by decide)) := by
  obtain ⟨hconn,hreg,hcard,hg,hp⟩:=first_family 4 (by decide)
  exact ⟨hconn,hreg,hcard,hg,hp,first_strict 4 (by decide)⟩

abbrev secondGraph (r s:ℕ) (hs:2≤s) (hr:3*s<r) (he:Even s) : SimpleGraph (V r (r+1) s) :=
  (highModel (by omega:s≤r+1) he).graph r

/-- The proposition in Note 407, with actual induced graph connectivity and
exact separating cut, for every even s≥2 and every r>3s. -/
theorem second_family (r s:ℕ) (hs:2≤s) (hr:3*s<r) (he:Even s) :
  (secondGraph r s hs hr he).Connected ∧
  Regular (secondGraph r s hs hr he) r ∧
  VertexConnected (secondGraph r s hs hr he) s ∧
  (hubSet r (r+1) s).card=s ∧ ¬(remaining (secondGraph r s hs hr he) (hubSet r (r+1) s)).Connected ∧
  gamma (secondGraph r s hs hr he)≤r+s ∧ r+s<2*(r-s) ∧ 2*(r-s)≤2*pnum (secondGraph r s hs hr he) := by
  let hsn:s≤r+1:=by omega
  let M:=highModel hsn he
  have hconn:=high_vertex_connected hs hr he
  refine ⟨vertexConnected_connected hconn (by omega),?_,hconn,hub_card,hubs_disconnect M (by omega) (by omega),?_,by omega,?_⟩
  · have H:=Model.regular (b:=r) M (by omega) (fun j=>by dsimp [M]; rw [high_fiber_card]; omega)
    simpa [M,secondGraph] using H
  · exact high_gamma_upper (by omega) (by omega) hsn he
  · exact Nat.mul_le_mul_left _ (cut_pnum_lower M (by omega))

theorem second_strict (r s:ℕ) (hs:2≤s) (hr:3*s<r) (he:Even s) :
  gamma (secondGraph r s hs hr he)<2*pnum (secondGraph r s hs hr he) := by
  obtain ⟨_,_,_,_,_,h1,h2,h3⟩:=second_family r s hs hr he
  exact h1.trans_lt (h2.trans_le h3)

/-- Arbitrarily large actual vertex connectivity, with no bound on the
positive regular degree, and strict failure of the source inequality. -/
theorem arbitrarily_connected (m:ℕ) : ∃ (r s:ℕ) (G:SimpleGraph (V r (r+1) s))
    (d:DecidableRel G.Adj), m≤s ∧ @Regular _ _ G d r ∧ VertexConnected G s ∧ G.Connected ∧ gamma G<2*pnum G := by
  let s:=2*(m+1)
  let r:=3*s+1
  have hs:2≤s:=by dsimp [s]; omega
  have hr:3*s<r:=by dsimp [r]; omega
  have he:Even s:=⟨m+1,by dsimp [s]; omega⟩
  obtain ⟨hc,hd,hconn,_,_,_,_,_⟩:=second_family r s hs hr he
  exact ⟨r,s,secondGraph r s hs hr he,inferInstance,by dsimp [s]; omega,hd,hconn,hc,second_strict r s hs hr he⟩

/-- The original conjecture on finite simple connected regular graphs of
positive degree is false. Every parameter is its actual minimum. -/
theorem conjecture247_false : ¬∀ (A:Type) [Fintype A] [DecidableEq A] (G:SimpleGraph A) [DecidableRel G.Adj]
    (r:ℕ), 0<r→G.Connected→Regular G r→2*pnum G≤gamma G := by
  intro H
  obtain ⟨hc,hr,_,_,_,hbad⟩:=example37
  exact (not_le_of_gt hbad) (H (V 4 9 1) (firstGraph 4 (by decide)) 8 (by decide) hc hr)
end
end Graffiti247
