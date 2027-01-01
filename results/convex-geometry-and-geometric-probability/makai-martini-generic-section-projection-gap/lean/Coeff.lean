import Polys
import Samples
open scoped BigOperators
open MvPolynomial
namespace MM
noncomputable section
abbrev Ind (d D : ℕ) := Fin d → Fin (D+1)
abbrev Coeff (d D : ℕ) := Ind d D → ℝ
def code {d D} (e : Ind d D) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
lemma code_apply {d D} (e : Ind d D) (i : Fin d) : code e i = (e i).val := rfl
lemma code_inj {d D} : Function.Injective (@code d D) := by
  intro e f hef
  funext i
  apply Fin.ext
  exact congrArg (fun s : Fin d →₀ ℕ => s i) hef
def basis {d D} (e : Ind d D) : Poly d := monomial (code e) 1
def poly {d D} (c : Coeff d D) : Poly d := ∑ e, monomial (code e) (c e)
lemma poly_rep {d D} {p : Poly d} (hp : p.totalDegree ≤ D) :
    ∃ c : Coeff d D, poly c = p := by
  classical
  refine ⟨fun e => coeff (code e) p,?_⟩
  ext s
  rw [poly,coeff_sum]
  simp only [coeff_monomial]
  by_cases hs : ∀ i, s i ≤ D
  · let e : Ind d D := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
    have hc : code e = s := by ext i; rfl
    rw [Finset.sum_eq_single e]
    · simp [hc]
    · intro f _ hfe
      have hh : code f ≠ s := fun he => hfe (code_inj (he.trans hc.symm))
      simp [hh]
    · simp
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    have hn : s ∉ p.support := by
      intro hm
      have h' := (le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree p i).trans hp)
      omega
    rw [notMem_support_iff.mp hn]
    apply Finset.sum_eq_zero
    intro e he
    have hc : code e ≠ s := by
      intro h
      have heq : (e i).val = s i := congrArg (fun s : Fin d →₀ ℕ => s i) h
      omega
    simp [hc]
lemma poly_eq_sum {d D} (c : Coeff d D) :
    poly c = ∑ e, c e • basis e := by
  unfold poly basis
  congr 1
  funext e
  simp [smul_monomial]
lemma ev_smul {d} (a : ℝ) (p : Poly d) (u : V d) : ev (a • p) u = a * ev p u := by
  simp [ev,MvPolynomial.smul_eq_C_mul]
lemma gr_smul {d} (a : ℝ) (p : Poly d) (u : V d) : gr (a • p) u = a • gr p u := by
  ext l
  simp [gr,ev_smul]
def symval {d} (p : Poly d) (u : V d) : ℝ := ev p u + ev p (-u)
def symgrad {d} (p : Poly d) (u : V d) : V d := gr p u - gr p (-u)
def displacement {d} (p : Poly d) (u : V d) : V d :=
  symval p u • u + (symgrad p u - dot u (symgrad p u) • u)
lemma symval_sum {d} {ι : Type} (s : Finset ι) (p : ι → Poly d) (u : V d) :
    symval (∑ i ∈ s, p i) u = ∑ i ∈ s, symval (p i) u := by
  simp [symval,ev_sum,Finset.sum_add_distrib]
lemma symgrad_sum {d} {ι : Type} (s : Finset ι) (p : ι → Poly d) (u : V d) :
    symgrad (∑ i ∈ s, p i) u = ∑ i ∈ s, symgrad (p i) u := by
  simp [symgrad,gr_sum,Finset.sum_sub_distrib]
lemma dot_sum_right {d} {ι : Type} (s : Finset ι) (p : ι → V d) (u : V d) :
    dot u (∑ i ∈ s, p i) = ∑ i ∈ s, dot u (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => simp [hi,dot_add_right,ih]
lemma disp_sum {d} {ι : Type} (s : Finset ι) (p : ι → Poly d) (u : V d) :
    displacement (∑ i ∈ s, p i) u = ∑ i ∈ s, displacement (p i) u := by
  simp [displacement,symval_sum,symgrad_sum,dot_sum_right,Finset.sum_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
lemma disp_smul {d} (a : ℝ) (p : Poly d) (u : V d) :
    displacement (a • p) u = a • displacement p u := by
  have hv : symval (a • p) u = a * symval p u := by simp [symval,ev_smul,mul_add]
  have hg : symgrad (a • p) u = a • symgrad p u := by simp [symgrad,gr_smul,smul_sub]
  rw [displacement,hv,hg,dot_smul_right,displacement,smul_add,smul_sub,mul_smul,mul_smul]
lemma disp_coeff {d D} (c : Coeff d D) (u : V d) :
    displacement (poly c) u = ∑ e, c e • displacement (basis e) u := by
  rw [poly_eq_sum,disp_sum]
  simp [disp_smul]
lemma displacement_at {d} {p : Poly d} {u x : V d}
    (_hu : unit u) (hv : ev p u = dot u x) (hg : gr p u = x)
    (hz : ZeroJet p (-u)) : displacement p u = x := by
  simp [displacement,symval,symgrad,hv,hg,hz.1,hz.2]
lemma even_interpolate {d m} {v w : V d} (h : orthoPair v w) (x : Fin m → V d) :
    ∃ c : Coeff d (4*m+1), ∀ i, displacement (poly c) (sample v w i) = x i := by
  classical
  let a : Fin m ⊕ Fin m → ℝ := Sum.elim (fun i => dot (sample v w i) (x i)) 0
  let b : Fin m ⊕ Fin m → V d := Sum.elim x 0
  obtain ⟨p,hp,hi⟩ := interpolate (twoSided_inj (m:=m) h) a b
  have hp' : p.totalDegree ≤ 4*m+1 := by
    simp only [Fintype.card_sum,Fintype.card_fin] at hp
    omega
  obtain ⟨c,hc⟩ := poly_rep hp'
  refine ⟨c,fun i => ?_⟩
  rw [hc]
  exact displacement_at (sample_unit h i) (hi (Sum.inl i)).1 (hi (Sum.inl i)).2
    ⟨(hi (Sum.inr i)).1,(hi (Sum.inr i)).2⟩
end
end MM
