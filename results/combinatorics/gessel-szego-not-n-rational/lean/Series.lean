import Expr
import Mathlib.RingTheory.MvPowerSeries.Inverse
open MvPolynomial Finset
open scoped BigOperators Classical
namespace GS
noncomputable section
variable {σ : Type*}
abbrev PS (σ : Type*) := MvPowerSeries σ ℝ
abbrev lift {σ : Type*} : MvPolynomial σ ℝ→+* PS σ := MvPolynomial.coeToMvPowerSeries.ringHom
def cc {σ : Type*} : PS σ→+* ℝ := MvPowerSeries.constantCoeff
lemma cc_lift (p : MvPolynomial σ ℝ) : cc (lift p)=MvPolynomial.eval (fun _=>0) p := by
  rw [MvPolynomial.eval_zero']
  exact rfl

namespace Expr
def series : Expr σ→PS σ
  | const c _ => MvPowerSeries.C c
  | var i => MvPowerSeries.X i
  | add e f => series e+series f
  | mul e f => series e*series f
  | star e => (1-series e)⁻¹

lemma cc_eq_origin (e : Expr σ) (h : e.series*lift e.den=lift e.num) :
    cc e.series*e.D (fun _=>0) 0=e.origin := by
  have H:=congrArg cc h
  simp only [map_mul,cc_lift] at H
  simpa [D,atRad,origin] using H

lemma cc_zero_iff (e : Expr σ) (he:e.Proper) (h : e.series*lift e.den=lift e.num) :
    cc e.series=0 ↔ e.origin=0 := by
  have H:=cc_eq_origin e h
  have Hpos:0<e.D (fun _=>0) 0:=(origin_good e he _).1.dpos
  constructor
  · intro hz; rw [hz,zero_mul] at H; exact H.symm
  · intro hz; rw [hz] at H
    exact (mul_eq_zero.mp H).resolve_right Hpos.ne'

theorem series_den (e : Expr σ) (h:e.Proper) : e.series*lift e.den=lift e.num := by
  induction e with
  | const c hc=>simp [series,lift]
  | var i=>simp [series,lift]
  | add e f he hf=>
    have H:=he h.1
    have J:=hf h.2
    simp only [series,num_add,den_add,map_add,map_mul]
    calc
      _ = (e.series*lift e.den)*lift f.den+(f.series*lift f.den)*lift e.den := by ring
      _ = _ := by rw [H,J]
  | mul e f he hf=>
    have H:=he h.1
    have J:=hf h.2
    simp only [series,num_mul,den_mul,map_mul]
    calc
      _ = (e.series*lift e.den)*(f.series*lift f.den) := by ring
      _ = _ := by rw [H,J]
  | star e he=>
    have H:=he h.1
    have hcc:cc e.series=0 := (cc_zero_iff e h.1 H).mpr h.2
    have hcc' : MvPowerSeries.constantCoeff (1-e.series)≠0 := by
      change cc (1-e.series)≠0
      rw [map_sub,map_one,hcc,sub_zero]
      exact one_ne_zero
    have I:=MvPowerSeries.inv_mul_cancel (1-e.series) hcc'
    simp only [series,den_star,num_star,map_sub]
    rw [←H]
    calc
      _ = ((1-e.series)⁻¹*(1-e.series))*lift e.den := by ring
      _ = _ := by rw [I,one_mul]

end Expr

/-- Closure grammar over nonnegative real weights. -/
inductive RealRat : PS σ→Prop
  | const (a : ℝ) (ha : 0≤a) : RealRat (MvPowerSeries.C a)
  | var (i : σ) : RealRat (MvPowerSeries.X i)
  | add {f g} : RealRat f → RealRat g → RealRat (f+g)
  | mul {f g} : RealRat f → RealRat g → RealRat (f*g)
  | star {f} : RealRat f → cc f=0 → RealRat ((1-f)⁻¹)

/-- Original N-rational grammar, interpreted in real formal series (the natural
    generators and operations are the original ones). -/
inductive NRat : PS σ→Prop
  | zero : NRat 0
  | one : NRat 1
  | var (i : σ) : NRat (MvPowerSeries.X i)
  | add {f g} : NRat f → NRat g → NRat (f+g)
  | mul {f g} : NRat f → NRat g → NRat (f*g)
  | star {f} : NRat f → cc f=0 → NRat ((1-f)⁻¹)

lemma RealRat.zero : RealRat (0:PS σ) := by simpa using RealRat.const (σ:=σ) 0 le_rfl
lemma RealRat.one : RealRat (1:PS σ) := by simpa using RealRat.const (σ:=σ) 1 zero_le_one
lemma NRat.real {f:PS σ} (h:NRat f) : RealRat f := by
  induction h with
  | zero=>exact RealRat.zero
  | one=>exact RealRat.one
  | var i=>exact RealRat.var i
  | add _ _ h j=>exact RealRat.add h j
  | mul _ _ h j=>exact RealRat.mul h j
  | star _ hz h=>exact RealRat.star h hz

lemma RealRat.rep {f : PS σ} (h : RealRat f) :
    f=0 ∨ ∃ e : Expr σ,e.Proper ∧ f=e.series := by
  induction h with
  | const a ha=>
    rcases ha.eq_or_lt with hz|hp
    · left; simp [←hz]
    · exact Or.inr ⟨Expr.const a hp,trivial,rfl⟩
  | var i=>exact Or.inr ⟨Expr.var i,trivial,rfl⟩
  | add h j H J=>
    rcases H with h0|⟨e,he,rfl⟩ <;> rcases J with j0|⟨g,hg,rfl⟩
    · left; simp [h0,j0]
    · right; exact ⟨g,hg,by simp [h0]⟩
    · right; exact ⟨e,he,by simp [j0]⟩
    · right; exact ⟨Expr.add e g,⟨he,hg⟩,rfl⟩
  | mul h j H J=>
    rcases H with h0|⟨e,he,rfl⟩ <;> rcases J with j0|⟨g,hg,rfl⟩
    · left; simp [h0,j0]
    · left; simp [h0]
    · left; simp [j0]
    · right; exact ⟨Expr.mul e g,⟨he,hg⟩,rfl⟩
  | star h hz H=>
    rcases H with h0|⟨e,he,rfl⟩
    · right
      refine ⟨Expr.const 1 zero_lt_one,trivial,?_⟩
      have K: (1:PS σ)⁻¹*1=1 := MvPowerSeries.inv_mul_cancel _ (by simp)
      simpa [h0,Expr.series] using K
    · right
      exact ⟨Expr.star e,⟨he,(Expr.cc_zero_iff e he (Expr.series_den e he)).mp hz⟩,rfl⟩

lemma RealRat.sum {ι : Type*} (s : Finset ι) (f : ι→PS σ) (H : ∀ i∈s,RealRat (f i)) :
    RealRat (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty=>simpa using RealRat.zero (σ:=σ)
  | @insert i s hi ih=>
    rw [sum_insert hi]
    exact RealRat.add (H i (mem_insert_self _ _)) (ih fun j hj=>H j (mem_insert_of_mem hj))

lemma NRat.from_sum_vars (i j : σ) :
    NRat ((1-(MvPowerSeries.X i+MvPowerSeries.X j):PS σ)⁻¹) :=
  NRat.star (NRat.add (NRat.var i) (NRat.var j)) (by simp [cc])

#print axioms Expr.series_den
#print axioms RealRat.rep
end
end GS
