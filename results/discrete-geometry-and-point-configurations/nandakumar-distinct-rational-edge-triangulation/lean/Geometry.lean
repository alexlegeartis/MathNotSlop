import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace Nandakumar
noncomputable section
open Set Metric
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
abbrev P := ℝ×ℝ
def sqDist (p q : P) := (p.1-q.1)^2+(p.2-q.2)^2
def elen (p q : P) : ℝ := dist (WithLp.toLp 2 p) (WithLp.toLp 2 q)
lemma elen_sqrt (p q : P) : elen p q = Real.sqrt (sqDist p q) := by
  rw [elen,WithLp.prod_dist_eq_of_L2]
  simp [sqDist,Real.dist_eq,sq_abs]
lemma elen_nonneg (p q : P) : 0≤elen p q := dist_nonneg
lemma elen_sq (p q : P) : elen p q^2=sqDist p q := by
  rw [elen_sqrt,Real.sq_sqrt]; unfold sqDist; positivity
lemma elen_symm (p q : P) : elen p q=elen q p := dist_comm _ _
lemma elen_triangle (p q r : P) : elen p r≤elen p q+elen q r := dist_triangle _ _ _
lemma elen_le_sup (p q : P) : elen p q≤2*dist p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  let M := max |p.1-q.1| |p.2-q.2|
  have H1 : |p.1-q.1|≤M := le_max_left _ _
  have H2 : |p.2-q.2|≤M := le_max_right _ _
  have hm : 0≤M := (abs_nonneg _).trans H1
  have H1' := pow_le_pow_left₀ (abs_nonneg (p.1-q.1)) H1 2
  have H2' := pow_le_pow_left₀ (abs_nonneg (p.2-q.2)) H2 2
  rw [sq_abs] at H1' H2'
  have H := elen_sq p q
  unfold sqDist at H
  nlinarith [elen_nonneg p q,sq_nonneg M]
lemma sup_le_elen (p q : P) : dist p q≤elen p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · have H := elen_sq p q
    unfold sqDist at H
    nlinarith [sq_abs (p.1-q.1),abs_nonneg (p.1-q.1),elen_nonneg p q,sq_nonneg (p.2-q.2)]
  · have H := elen_sq p q
    unfold sqDist at H
    nlinarith [sq_abs (p.2-q.2),abs_nonneg (p.2-q.2),elen_nonneg p q,sq_nonneg (p.1-q.1)]
def ratPoint (p : P) : Prop := ∃ x y : ℚ,p=((x:ℝ),(y:ℝ))
def ratLen (p q : P) : Prop := ∃ r : ℚ,elen p q=(r:ℝ)
def determinant (a b : P) : ℝ := a.1*b.2-a.2*b.1
def noncol (a b c : P) : Prop := determinant (b-a) (c-a)≠0
lemma noncol_ne_ab {a b c : P} (h : noncol a b c) : a≠b := by
  intro he; subst b; exact h (by simp [determinant])
lemma noncol_ne_ac {a b c : P} (h : noncol a b c) : a≠c := by
  intro he; subst c; exact h (by simp [determinant])
lemma ratLen_symm {p q : P} (h : ratLen p q) : ratLen q p := by
  obtain ⟨r,hr⟩ := h; exact ⟨r,(elen_symm q p).trans hr⟩

/-- Precisely the published CTZ Theorem 1.1 corollary for three rational, noncollinear anchors.
    This is the single external mathematical premise for the full result. -/
def CTZDensity : Prop := ∀ a b c : P, ratPoint a → ratPoint b → ratPoint c → noncol a b c →
    Dense {p : P | ratLen p a ∧ ratLen p b ∧ ratLen p c}

lemma rational_from_three {a b c p : P} (ha : ratPoint a) (hb : ratPoint b) (hc : ratPoint c)
    (hn : noncol a b c) (hpa : ratLen p a) (hpb : ratLen p b) (hpc : ratLen p c) :
    ratPoint p := by
  obtain ⟨a1,a2,rfl⟩ := ha
  obtain ⟨b1,b2,rfl⟩ := hb
  obtain ⟨c1,c2,rfl⟩ := hc
  obtain ⟨u,hu⟩ := hpa
  obtain ⟨v,hv⟩ := hpb
  obtain ⟨w,hw⟩ := hpc
  let A : ℚ := (u^2-v^2+b1^2+b2^2-a1^2-a2^2)/2
  let B : ℚ := (u^2-w^2+c1^2+c2^2-a1^2-a2^2)/2
  let D : ℚ := (b1-a1)*(c2-a2)-(b2-a2)*(c1-a1)
  have Dreal : (D:ℝ)≠0 := by
    simpa [D,noncol,determinant] using hn
  have Dne : D≠0 := by exact_mod_cast Dreal
  have H1 := elen_sq p ((a1:ℝ),(a2:ℝ))
  have H2 := elen_sq p ((b1:ℝ),(b2:ℝ))
  have H3 := elen_sq p ((c1:ℝ),(c2:ℝ))
  rw [hu] at H1; rw [hv] at H2; rw [hw] at H3
  simp [sqDist] at H1 H2 H3
  have e1 : ((b1:ℝ)-a1)*p.1+((b2:ℝ)-a2)*p.2=(A:ℝ) := by dsimp [A]; push_cast; nlinarith
  have e2 : ((c1:ℝ)-a1)*p.1+((c2:ℝ)-a2)*p.2=(B:ℝ) := by dsimp [B]; push_cast; nlinarith
  refine ⟨(A*(c2-a2)-B*(b2-a2))/D,((b1-a1)*B-(c1-a1)*A)/D,?_⟩
  apply Prod.ext
  · push_cast
    apply (eq_div_iff Dreal).2
    dsimp [D]; push_cast
    have H := congrArg (fun t : ℝ=>t*((c2:ℝ)-a2)) e1
    have K := congrArg (fun t : ℝ=>t*((b2:ℝ)-a2)) e2
    nlinarith
  · push_cast
    apply (eq_div_iff Dreal).2
    dsimp [D]; push_cast
    have H := congrArg (fun t : ℝ=>t*((b1:ℝ)-a1)) e2
    have K := congrArg (fun t : ℝ=>t*((c1:ℝ)-a1)) e1
    nlinarith
lemma dense_three_rat (h : CTZDensity) {a b c : P} (ha : ratPoint a) (hb : ratPoint b)
    (hc : ratPoint c) (hn : noncol a b c) :
    Dense {p : P | ratPoint p ∧ ratLen p a ∧ ratLen p b ∧ ratLen p c} := by
  apply (h a b c ha hb hc hn).mono
  intro p hp
  exact ⟨rational_from_three ha hb hc hn hp.1 hp.2.1 hp.2.2,hp⟩

def goodOpen (U : Set P) : Prop := IsOpen U ∧ Dense U
lemma good_univ : goodOpen (univ : Set P) := ⟨isOpen_univ,dense_univ⟩
lemma good_inter {A B : Set P} (ha : goodOpen A) (hb : goodOpen B) : goodOpen (A∩B) := by
  refine ⟨ha.1.inter hb.1,?_⟩
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨x,hx⟩ := ha.2.inter_open_nonempty U hU hUn
  have H : (A∩U).Nonempty := ⟨x,hx.2,hx.1⟩
  obtain ⟨y,hy⟩ := hb.2.inter_open_nonempty (A∩U) (ha.1.inter hU) H
  exact ⟨y,hy.1.2,hy.1.1,hy.2⟩
lemma good_finset {ι : Type*} (A : Finset ι) (G : ι→Set P)
    (h : ∀ i∈A, goodOpen (G i)) : goodOpen {x | ∀ i∈A,x∈G i} := by
  induction A using Finset.induction_on with
  | empty => simpa using good_univ
  | @insert a A ha ih =>
    have H := good_inter (h a (Finset.mem_insert_self _ _)) (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))
    convert H using 1
    ext x; simp [ha]
lemma affine_good {a b c : ℝ} (h : a≠0∨b≠0) :
    goodOpen {p : P | a*p.1+b*p.2+c≠0} := by
  refine ⟨(isClosed_eq (f:=fun p:P=>a*p.1+b*p.2+c) (g:=fun _=>0) (by fun_prop) continuous_const).isOpen_compl,?_⟩
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨p,hp⟩ := hUn
  by_cases H : a*p.1+b*p.2+c=0
  · obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hU p hp
    rcases h with ha|hb
    · let q : P := (p.1+ε/2,p.2)
      have hq : q∈U := hball (by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
        dsimp [q]; rw [show p.1+ε/2-p.1=ε/2 by ring,abs_of_nonneg (by positivity),sub_self,abs_zero,max_eq_left (by positivity)]
        linarith)
      refine ⟨q,hq,?_⟩
      intro he; dsimp [q] at he
      have hh : a*(ε/2)=0 := by nlinarith
      exact ha ((mul_eq_zero.mp hh).resolve_right (by positivity))
    · let q : P := (p.1,p.2+ε/2)
      have hq : q∈U := hball (by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
        dsimp [q]; rw [show p.2+ε/2-p.2=ε/2 by ring,abs_of_nonneg (show 0≤ε/2 by linarith)]
        simp; linarith)
      refine ⟨q,hq,?_⟩
      intro he; dsimp [q] at he
      have hh : b*(ε/2)=0 := by nlinarith
      exact hb ((mul_eq_zero.mp hh).resolve_right (by positivity))
  · exact ⟨p,hp,H⟩
lemma line_good {a b : P} (h : a≠b) : goodOpen {p:P | noncol a b p} := by
  have hc : -(b.2-a.2)≠0 ∨ b.1-a.1≠0 := by
    by_contra hn
    push_neg at hn
    exact h (Prod.ext (by linarith) (by linarith))
  have H := affine_good (c:=(b.2-a.2)*a.1-(b.1-a.1)*a.2) hc
  convert H using 1
  ext p
  unfold noncol determinant
  simp only [mem_setOf_eq,Prod.fst_sub,Prod.snd_sub]
  congr 1 <;> ring
lemma bisector_good {a b : P} (h : a≠b) : goodOpen {p:P | sqDist p a≠sqDist p b} := by
  have hc : 2*(b.1-a.1)≠0∨2*(b.2-a.2)≠0 := by
    by_contra hn; push_neg at hn
    exact h (Prod.ext (by linarith) (by linarith))
  have H := affine_good (c:=a.1^2+a.2^2-b.1^2-b.2^2) hc
  convert H using 1
  ext p
  change sqDist p a≠sqDist p b ↔ 2*(b.1-a.1)*p.1+2*(b.2-a.2)*p.2+(a.1^2+a.2^2-b.1^2-b.2^2)≠0
  rw [←sub_ne_zero, show sqDist p a-sqDist p b=2*(b.1-a.1)*p.1+2*(b.2-a.2)*p.2+(a.1^2+a.2^2-b.1^2-b.2^2) by unfold sqDist; ring]
lemma circle_good (a : P) (r : ℝ) : goodOpen {p:P | sqDist p a≠r^2} := by
  refine ⟨(isClosed_eq (f:=fun p:P=>sqDist p a) (g:=fun _=>r^2) (by unfold sqDist; fun_prop) continuous_const).isOpen_compl,?_⟩
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨p,hp⟩ := hUn
  by_cases H : sqDist p a=r^2
  · obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hU p hp
    let q : P := (p.1+ε/2,p.2)
    let q' : P := (p.1-ε/2,p.2)
    have hq : q∈U := hball (by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      dsimp [q]; rw [show p.1+ε/2-p.1=ε/2 by ring,abs_of_nonneg (by positivity),sub_self,abs_zero,max_eq_left (by positivity)]
      linarith)
    have hq' : q'∈U := hball (by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      dsimp [q']; rw [show p.1-ε/2-p.1= -(ε/2) by ring,abs_neg,abs_of_nonneg (by positivity),sub_self,abs_zero,max_eq_left (by positivity)]
      linarith)
    by_cases Hq : sqDist q a=r^2
    · refine ⟨q',hq',?_⟩
      intro he
      simp [sqDist,q,q'] at H Hq he
      nlinarith
    · exact ⟨q,hq,Hq⟩
  · exact ⟨p,hp,H⟩
lemma point_good (a : P) : goodOpen {p:P | p≠a} := by
  have H := circle_good a 0
  convert H using 1
  ext p; simp [sqDist]
  constructor
  · intro hn he
    apply hn
    apply Prod.ext <;> nlinarith [sq_nonneg (p.1-a.1),sq_nonneg (p.2-a.2)]
  · intro hn he
    subst p
    simp at hn
lemma elen_cont (a : P) : Continuous (fun p:P=>elen p a) := by
  simp_rw [elen_sqrt]; unfold sqDist; fun_prop
lemma length_good (a : P) (r : ℝ) : goodOpen {p:P | elen p a≠r} := by
  refine ⟨(isClosed_eq (elen_cont a) continuous_const).isOpen_compl,?_⟩
  apply (circle_good a r).2.mono
  intro p hp he
  exact hp (by rw [←elen_sq,he])
lemma distinct_lengths_good {a b : P} (h : a≠b) : goodOpen {p:P | elen p a≠elen p b} := by
  refine ⟨(isClosed_eq (elen_cont a) (elen_cont b)).isOpen_compl,?_⟩
  apply (bisector_good h).2.mono
  intro p hp he
  exact hp (by rw [←elen_sq p a,←elen_sq p b,he])
end
end Nandakumar
#print axioms Nandakumar.rational_from_three
#print axioms Nandakumar.circle_good
