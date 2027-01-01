import Five
import PutnamTruncate
import Genericity
open Filter Set Topology MeasureTheory Finset
noncomputable section
namespace Stevic

def initPair (r a b : ℝ) : ℕ→ℝ×ℝ
  | 0 => (a,b)
  | n+1 => let (x,y) := initPair r a b n; (y,1+y^(1+r)/x^r)

def initSol (r a b : ℝ) (n : ℕ) := (initPair r a b n).1

theorem initPair_pos (r : ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (n : ℕ) :
    0<(initPair r a b n).1 ∧ 0<(initPair r a b n).2 := by
  induction n with
  | zero => exact ⟨ha,hb⟩
  | succ n ih =>
    rw [initPair]
    exact ⟨ih.2,add_pos zero_lt_one (div_pos (Real.rpow_pos_of_pos ih.2 _) (Real.rpow_pos_of_pos ih.1 _))⟩

theorem initSol_correct {r a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Sol r (initSol r a b) ∧ initSol r a b 0=a ∧ initSol r a b 1=b := by
  refine ⟨⟨fun n=>(initPair_pos r ha hb n).1,fun n=>?_⟩,rfl,rfl⟩
  simp only [initSol,initPair]

theorem problem7_exist {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ (x : ℕ→ℝ) (a b c d e : ℝ), Sol r x ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧
      Tendsto x atTop atTop ∧ Big 2 2 (fun n=>x n-model5 a b c d e n) := by
  have H := (initSol_correct (r:=r) (a:=1) (b:=1) (by norm_num) (by norm_num)).1
  obtain ⟨m,a,b,c,d,e,ha,hb,hc,hd,he,hsol,hbig⟩ := positive_shift H hr hr1
  refine ⟨_,a,b,c,d,e,hsol,ha,hb,hc,hd,he,?_,hbig⟩
  have Hn := lower_linear hsol hr.le
  exact tendsto_atTop_mono' atTop Hn (by
    have H := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
    exact H.atTop_mul_const (by norm_num : (0:ℝ)<1/2) |>.congr (fun n=>by ring))

namespace Putnam

def sourceSol {k : ℕ} (A : ℝ) (b : Bool) (p q r s : Fin (k+2))
    (u : Fin (k+2)→ℝ) (x : ℕ→ℝ) : Prop :=
  (∀ i : Fin (k+2), x (k+1-i.val)=u i) ∧
  (∀ n : ℕ, x (k+1+n+1) =
    (A+(∑ i∈((finBase (k+1) b).erase p).erase q,x (k+1+n-i.val))+
      x (k+1+n-p.val)*x (k+1+n-q.val))/
    (A+(∑ i∈((finBase (k+1) b).erase r).erase s,x (k+1+n-i.val))+
      x (k+1+n-r.val)*x (k+1+n-s.val))) ∧
  (∀ m, 0<x m ∧ x m≠1)

theorem series_source {K : Type*} [Field K] [Algebra K ℝ] {k : ℕ}
    (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Fin (k+2)} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Fin (k+2)))≠{r,s})
    {u : Fin (k+2)→ℝ} (hpos : ∀ i,0<u i) (hAI : AlgebraicIndependent K u) :
    sourceSol (algebraMap K ℝ A) b p q r s u (series (algebraMap K ℝ A) b p q r s u) := by
  refine ⟨?_,?_,series_all hA b p q r s hpos (states_ne_one_all A hA b hpq hrs hne hpos hAI)⟩
  · intro i
    simpa [states] using (states_coord (algebraMap K ℝ A) b p q r s u 0 i).symm
  · intro n
    have H := series_rec (algebraMap K ℝ A) b p q r s u n
    rwa [rawFin_source,rawFin_source] at H

def positiveOrthant (σ : Type*) : Set (σ→ℝ) := {u | ∀ i,0<u i}

theorem orthant_open {σ : Type*} [Fintype σ] : IsOpen (positiveOrthant σ) := by
  have E : positiveOrthant σ = ⋂ i : σ, {u : σ→ℝ | 0<u i} := by ext u; simp [positiveOrthant]
  rw [E]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_apply i))

theorem generic_nontrivial (H : PolyNull) {k : ℕ} (A : ℝ) (hA : 0≤A) (b : Bool)
    {p q r s : Fin (k+2)} (hpq : p<q) (hrs : r<s) (hord : r.val+s.val<p.val+q.val) :
    ∃ G : Set (Fin (k+2)→ℝ), Dense G ∧ IsGδ G ∧ volume Gᶜ=0 ∧
      (∀ u∈G, (∀ i,0<u i) → ∃ x, sourceSol A b p q r s u x) ∧
      (∃ u∈G, ∀ i,0<u i) := by
  let K := countField A
  letI : Countable K := countField_count A
  let G : Set (Fin (k+2)→ℝ) := {u | AlgebraicIndependent K u}
  have hD : Dense G := good_dense H
  have hG : IsGδ G := good_gdelta
  have hM : volume Gᶜ=0 := ae_iff.mp (good_ae (K:=K) (σ:=Fin (k+2)) H)
  refine ⟨G,hD,hG,hM,?_,?_⟩
  · intro u hu hpos
    have HS := series_source (param A) (by simpa using hA) b hpq.ne hrs.ne
      (ordered_pairs_distinct hpq hrs hord) hpos (show AlgebraicIndependent K u from hu)
    exact ⟨_,by simpa using HS⟩
  · have hn : (positiveOrthant (Fin (k+2))).Nonempty := ⟨fun _=>1,fun i=>zero_lt_one⟩
    obtain ⟨u,hu⟩ := hD.inter_open_nonempty _ orthant_open hn
    exact ⟨u,hu.2,hu.1⟩

end Putnam
end Stevic
