import Boundary
import Jet
import Series
open MvPolynomial Finset Set
open scoped BigOperators Classical
namespace GS
noncomputable section
namespace Expr
variable {σ : Type*}

theorem obstruction (e : Expr σ) (he : e.Proper) (w : σ→ℝ)
    (hw : ∀ i,0<w i) (R:ℝ) (hR:0<R)
    (hB:e.InteriorBound w R) {q : MvPolynomial σ ℝ} (hq:Prime q)
    (hd:q∣e.den) (hdouble : (Polynomial.X-Polynomial.C R)^2 ∣ radial w q) : False := by
  obtain ⟨z,hz,h0,hqz,H⟩:=find_star e he hq hd
  have hGood:=good_before e he w hw R hB
  have hS (t:ℝ) (ht:t∈Ioo 0 R):(star z).Good w t:=H w t (hGood t ht)
  let a:=R/2
  have ha:0<a:=half_pos hR
  have has:a<R:=half_lt_self hR
  have hZ t (ht:t∈Ico a R):z.Good w t:=
    ((good_star_iff _ _ _).mp (hS t ⟨ha.trans_le ht.1,ht.2⟩)).1
  have hzR:= (bounded_boundary z w hw ha has hZ
    (B:=1) (fun t ht=>(star_child_lt_one (hS t ⟨ha.trans_le ht.1,ht.2⟩)).le)).1
  have hDiv : (Polynomial.X-Polynomial.C R)^2 ∣ radial w (z.den-z.num) :=
    hdouble.trans (map_dvd (radial w) hqz)
  have ⟨hroot,hderiv⟩:=zero_jet_of_square w R hDiv
  have hEq : z.N w R=z.D w R := by
    change MvPolynomial.eval (fun i=>R*w i) (z.den-z.num)=0 at hroot
    rw [map_sub] at hroot
    exact (sub_eq_zero.mp hroot).symm
  exact (ne_of_lt (simple_star z hz h0 w hw R hR hzR hEq)) hderiv

/-- Rational-function denominator version with explicit interior boundedness. -/
theorem reduced_factor_obstruction (e : Expr σ) (he:e.Proper) (w:σ→ℝ)
    (hw:∀ i,0<w i) (R:ℝ) (hR:0<R) (P D q : MvPolynomial σ ℝ)
    (hId:D*e.num=P*e.den) (hprime:Prime q) (hq:q∣D)
    (hno:¬q∣P) (hB:e.InteriorBound w R)
    (hdouble:(Polynomial.X-Polynomial.C R)^2∣radial w q) : False := by
  have hD : q∣D*e.num := dvd_mul_of_dvd_left hq _
  rw [hId] at hD
  have hd := (hprime.dvd_mul.mp hD).resolve_left hno
  exact obstruction e he w hw R hR hB hprime hd hdouble

end Expr

/-- An irreducible reciprocal denominator, positive before a multiple
    positive radial zero, cannot admit the real rational grammar. -/
theorem reciprocal_obstruction {σ : Type*} (q : MvPolynomial σ ℝ)
    (w:σ→ℝ) (hw:∀ i,0<w i) (R:ℝ) (hR:0<R)
    (hirr:Irreducible q) (hpos:∀ t∈Ioo 0 R,0<Expr.atRad w t q)
    (hdouble:(Polynomial.X-Polynomial.C R)^2∣radial w q)
    (f:PS σ) (hId:lift q*f=1) : ¬RealRat f := by
  intro hf
  rcases hf.rep with hz|⟨e,he,rfl⟩
  · rw [hz,mul_zero] at hId
    exact zero_ne_one hId
  have hden:=Expr.series_den e he
  have hPoly : q*e.num=e.den := by
    apply MvPolynomial.coe_injective σ ℝ
    change lift (q*e.num)=lift e.den
    rw [map_mul,←hden,←mul_assoc,hId,one_mul]
  have hD : q∣e.den := ⟨e.num,hPoly.symm⟩
  have hB := Expr.bound_of_fraction e w R 1 q (by simpa using hPoly) hpos
  exact Expr.obstruction e he w hw R hR hB hirr.prime hD hdouble

#print axioms Expr.obstruction
#print axioms Expr.reduced_factor_obstruction
#print axioms reciprocal_obstruction
end
end GS
