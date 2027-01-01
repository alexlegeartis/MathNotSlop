import Base
import Mathlib.Tactic.Ring

namespace HardyDev
noncomputable section
open Set
open scoped BigOperators

lemma positive_combo {a b x y:ℝ}(ha:0≤a)(hb:0≤b)(hab:a+b=1)(hx:0<x)(hy:0<y):
    0<a*x+b*y:=by
  by_cases A:0<a
  · exact add_pos_of_pos_of_nonneg (mul_pos A hx) (mul_nonneg hb hy.le)
  · have B:0<b:=by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos B hy)

lemma positive_vectors_convex (n:ℕ):Convex ℝ {x:Fin (n+1)→ℝ | Positive x}:=by
  intro x hx y hy a b ha hb hab i
  exact positive_combo ha hb hab (hx i) (hy i)

/-- Concavity is proved for the actual root by the perspective argument,
not assumed from the external Hardy-constant theorem. -/
theorem mean_concave (g:Generator)(C:ConcaveOn ℝ (Ioi 0) g.f)(n:ℕ):
    ConcaveOn ℝ {x:Fin (n+1)→ℝ | Positive x} (mean g n):=by
  refine ⟨positive_vectors_convex n,?_⟩
  intro x hx y hy a b ha hb hab
  let m:=mean g n x
  let v:=mean g n y
  let w:=a*m+b*v
  have P:=mean_spec g x hx
  have Q:=mean_spec g y hy
  have mp:0<m:=P.1
  have vp:0<v:=Q.1
  have wpos:0<w:=positive_combo ha hb hab P.1 Q.1
  let A:=a*m/w
  let B:=b*v/w
  have A0:0≤A:=div_nonneg (mul_nonneg ha P.1.le) wpos.le
  have B0:0≤B:=div_nonneg (mul_nonneg hb Q.1.le) wpos.le
  have AB:A+B=1:=by dsimp [A,B];rw [←add_div,show a*m+b*v=w from rfl,div_self wpos.ne']
  let z:Fin (n+1)→ℝ:=a•x+b•y
  have hz:Positive z:=(positive_vectors_convex n) hx hy ha hb hab
  have H:∀i:Fin (n+1),A*g.f (x i/m)+B*g.f (y i/v)≤g.f (z i/w):=by
    intro i
    have H:=C.2 (show x i/m∈Ioi 0 from div_pos (hx i) P.1)
      (show y i/v∈Ioi 0 from div_pos (hy i) Q.1) A0 B0 AB
    have E:A*(x i/m)+B*(y i/v)=z i/w:=by
      dsimp [A,B,z]
      field_simp [mp.ne',vp.ne',wpos.ne']
      <;> ring
    change A*g.f (x i/m)+B*g.f (y i/v)≤g.f (A*(x i/m)+B*(y i/v)) at H
    simpa only [E] using H
  have Z:0≤F g z w:=by
    unfold F
    have S:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>H i)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at S
    change A*F g x m+B*F g y v≤∑i,g.f (z i/w) at S
    rw [P.2,Q.2,mul_zero,mul_zero,add_zero] at S
    exact S
  exact le_mean_of_nonneg g z hz wpos Z

/-- Deviation function in the definition of the original question,
continuous and strictly decreasing in its second variable, with zero
on the diagonal. -/
def deviation (g:Generator)(x y:ℝ):ℝ:=g.f (x/y)

theorem deviation_properties (g:Generator):
    (∀x:ℝ,0<x→deviation g x x=0) ∧
    (∀x:ℝ,0<x→ContinuousOn (deviation g x) (Ioi 0)) ∧
    (∀x:ℝ,0<x→StrictAntiOn (deviation g x) (Ioi 0)):=by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    dsimp [deviation]
    rw [div_self hx.ne',g.zero]
  · intro x hx
    exact g.cont.comp (continuousOn_const.div continuousOn_id (fun _ hy=>ne_of_gt hy))
      (fun y hy=>div_pos hx hy)
  · intro x hx y hy z hz h
    exact g.inc (div_pos hx hz) (div_pos hx hy) (div_lt_div_of_pos_left hx hy h)

end
end HardyDev
