import Series
open Finset
open scoped BigOperators Classical
namespace GS
noncomputable section
variable {σ : Type*}

lemma cc_sum_zero {ι : Type*} (s : Finset ι) (f : ι→PS σ) (h:∀ i∈s,cc (f i)=0) :
    cc (∑ i∈s,f i)=0 := by
  rw [map_sum]; exact sum_eq_zero h

lemma star_solve (m b z : PS σ) (hm:cc m=0) (h : z=b+m*z) :
    z=(1-m)⁻¹*b := by
  have H : (1-m)*z=b := by linear_combination h
  have I : (1-m)⁻¹*(1-m)=1 :=
    MvPowerSeries.inv_mul_cancel _ (by change cc (1-m)≠0; simp [hm])
  rw [←H,←mul_assoc,I,one_mul]

/-- State elimination over the actual formal series equations. The proper
    transition entries have zero constant coefficient. Unlike the named
    recognizability theorem, this elimination is proved here. -/
theorem solve_rat (n : ℕ) (b : Fin n→PS σ) (M : Fin n→Fin n→PS σ)
    (z : Fin n→PS σ) (hb : ∀ i,RealRat (b i)) (hM : ∀ i j,RealRat (M i j))
    (hcc : ∀ i j,cc (M i j)=0)
    (eqs : ∀ i,z i=b i+∑ j,M i j*z j) :
    ∀ i,RealRat (z i) := by
  induction n with
  | zero=>intro i; exact Fin.elim0 i
  | succ n ih=>
    let e := (1-M 0 0)⁻¹
    have hE : RealRat e := RealRat.star (hM 0 0) (hcc 0 0)
    have h0 : z 0=e*(b 0+∑ j:Fin n,M 0 j.succ*z j.succ) := by
      apply star_solve _ _ _ (hcc 0 0)
      have H := eqs 0
      rw [Fin.sum_univ_succ] at H
      linear_combination H
    let B (i:Fin n) := b i.succ+M i.succ 0*e*b 0
    let A (i j:Fin n) := M i.succ j.succ+M i.succ 0*e*M 0 j.succ
    have hB (i:Fin n):RealRat (B i) :=
      RealRat.add (hb _) (RealRat.mul (RealRat.mul (hM _ _) hE) (hb _))
    have hA (i j:Fin n):RealRat (A i j) :=
      RealRat.add (hM _ _) (RealRat.mul (RealRat.mul (hM _ _) hE) (hM _ _))
    have hAc (i j:Fin n):cc (A i j)=0 := by simp [A,hcc]
    have hEq (i:Fin n):z i.succ=B i+∑ j:Fin n,A i j*z j.succ := by
      rw [eqs i.succ,Fin.sum_univ_succ,h0]
      simp only [B,A,add_mul,sum_add_distrib,←mul_assoc]
      rw [mul_add,Finset.mul_sum]
      ring
    have hz := ih B A (fun i=>z i.succ) hB hA hAc hEq
    intro i
    refine Fin.cases ?_ (fun j=>hz j) i
    rw [h0]
    exact RealRat.mul hE (RealRat.add (hb _) (RealRat.sum _ _ fun j hj=>RealRat.mul (hM _ _) (hz j)))

/-- Polynomial-labelled weighted arrows: a coefficient and a nonempty
    word encode the weight on a transition. Multiple parallel arrows are
    represented by a list. -/
structure Arrow (σ : Type*) where
  weight : ℝ
  nonneg : 0≤weight
  word : List σ
  nonempty : word≠[]

def wordSeries : List σ→PS σ
  | []=>1
  | i::s=>MvPowerSeries.X i*wordSeries s
lemma word_rat (s : List σ) : RealRat (wordSeries s) := by
  induction s with
  | nil=>exact RealRat.one
  | cons i s ih=>exact RealRat.mul (RealRat.var i) ih
lemma word_cc (s : List σ) (hs:s≠[]) : cc (wordSeries s)=0 := by
  cases s with
  | nil=>exact (hs rfl).elim
  | cons i s=>simp [wordSeries,cc]
def arrows : List (Arrow σ)→PS σ
  | []=>0
  | a::s=>MvPowerSeries.C a.weight*wordSeries a.word+arrows s
lemma arrows_rat (s:List (Arrow σ)) : RealRat (arrows s) := by
  induction s with
  | nil=>exact RealRat.zero
  | cons a s ih=>exact RealRat.add (RealRat.mul (RealRat.const _ a.nonneg) (word_rat _)) ih
lemma arrows_cc (s:List (Arrow σ)) : cc (arrows s)=0 := by
  induction s with
  | nil=>simp [arrows]
  | cons a s ih=>simp [arrows,word_cc _ a.nonempty,ih]

/-- Actual finite nonnegative walk realization via the walk equations. Every
    nonnegative polynomial-labelled walk generating series satisfies these
    equations by its first step; conversely the proper equations determine
    the coefficients by degree. -/
structure Walk (f : PS σ) where
  n : ℕ
  start : Fin n→ℝ
  finish : Fin n→ℝ
  start_nonneg : ∀ i,0≤start i
  finish_nonneg : ∀ i,0≤finish i
  transition : Fin n→Fin n→List (Arrow σ)
  tails : Fin n→PS σ
  equations : ∀ i,tails i=MvPowerSeries.C (finish i)+∑ j,arrows (transition i j)*tails j
  output : f=∑ i,MvPowerSeries.C (start i)*tails i

theorem Walk.realRat {f : PS σ} (W:Walk f) : RealRat f := by
  have H:=solve_rat W.n (fun i=>MvPowerSeries.C (W.finish i)) (fun i j=>arrows (W.transition i j))
    W.tails (fun i=>RealRat.const _ (W.finish_nonneg i)) (fun i j=>arrows_rat _) (fun i j=>arrows_cc _) W.equations
  rw [W.output]
  exact RealRat.sum _ _ (fun i _=>RealRat.mul (RealRat.const _ (W.start_nonneg i)) (H i))

#print axioms solve_rat
#print axioms Walk.realRat
end
end GS
