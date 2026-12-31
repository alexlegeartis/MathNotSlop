import Geometry
import Mathlib.Data.Finset.Card
namespace Nandakumar
noncomputable section
open Set Metric
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma noncol_swap {a b c : P} : noncol a b c ↔ noncol b a c := by
  unfold noncol determinant
  simp only [Prod.fst_sub,Prod.snd_sub]
  rw [show (a.1-b.1)*(c.2-b.2)-(a.2-b.2)*(c.1-b.1) = -((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) by ring,neg_ne_zero]
lemma noncol_last {a b c : P} : noncol a b c ↔ noncol a c b := by
  unfold noncol determinant
  simp only [Prod.fst_sub,Prod.snd_sub]
  rw [show (c.1-a.1)*(b.2-a.2)-(c.2-a.2)*(b.1-a.1) = -((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) by ring,neg_ne_zero]

lemma pad_three (A : Finset P) (hcard : A.card≤3)
    (hra : ∀ a∈A,ratPoint a)
    (htri : ∀ a∈A,∀ b∈A,∀ c∈A,a≠b→a≠c→b≠c→noncol a b c) :
    ∃ a b c : P, ratPoint a ∧ ratPoint b ∧ ratPoint c ∧ noncol a b c ∧ ∀ x∈A,x=a∨x=b∨x=c := by
  have H : A.card=0∨A.card=1∨A.card=2∨A.card=3 := by omega
  rcases H with h|h|h|h
  · have he := Finset.card_eq_zero.mp h
    refine ⟨(0,0),(1,0),(0,1),⟨0,0,by norm_num⟩,⟨1,0,by norm_num⟩,⟨0,1,by norm_num⟩,by norm_num [noncol,determinant],?_⟩
    simp [he]
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨x,y,rfl⟩ := hra a (by simp)
    refine ⟨((x:ℝ),(y:ℝ)),((x:ℝ)+1,(y:ℝ)),((x:ℝ),(y:ℝ)+1),⟨x,y,rfl⟩,⟨x+1,y,by push_cast; rfl⟩,
      ⟨x,y+1,by push_cast; rfl⟩,?_,?_⟩
    · simp [noncol,determinant]
    · simp
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨x,y,rfl⟩ := hra a (by simp)
    obtain ⟨u,v,rfl⟩ := hra b (by simp)
    let c : P := ((x:ℝ)-((v:ℝ)-y),(y:ℝ)+((u:ℝ)-x))
    refine ⟨((x:ℝ),(y:ℝ)),((u:ℝ),(v:ℝ)),c,⟨x,y,rfl⟩,⟨u,v,rfl⟩,
      ⟨x-(v-y),y+(u-x),by dsimp [c]; push_cast; rfl⟩,?_,?_⟩
    · unfold noncol determinant
      dsimp [c]
      intro he
      have h1 : (u:ℝ)=x := by nlinarith [sq_nonneg ((v:ℝ)-y)]
      have h2 : (v:ℝ)=y := by nlinarith [sq_nonneg ((u:ℝ)-x)]
      exact hab (Prod.ext h1.symm h2.symm)
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      exact hp.imp_right Or.inl
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨a,b,c,hra _ (by simp),hra _ (by simp),hra _ (by simp),
      htri a (by simp) b (by simp) c (by simp) hab hac hbc,fun x hx=>by simpa using hx⟩

lemma dense_anchor_set (h : CTZDensity) (A : Finset P) (hcard : A.card≤3)
    (hra : ∀ a∈A,ratPoint a)
    (htri : ∀ a∈A,∀ b∈A,∀ c∈A,a≠b→a≠c→b≠c→noncol a b c) :
    Dense {p : P | ratPoint p ∧ ∀ a∈A,ratLen p a} := by
  obtain ⟨a,b,c,ha,hb,hc,hn,hcover⟩ := pad_three A hcard hra htri
  apply (dense_three_rat h ha hb hc hn).mono
  intro p hp
  refine ⟨hp.1,?_⟩
  intro x hx
  rcases hcover x hx with rfl|rfl|rfl
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

structure ChoiceGood (center : P) (ε : ℝ) (A B : Finset P) (C : Finset ℝ) (p : P) : Prop where
  rational : ratPoint p
  close : dist p center<ε
  different : ∀ a∈A,p≠a
  nonline : ∀ a∈A,∀ b∈A,a≠b→noncol a b p
  rationalEdges : ∀ b∈B,ratLen p b
  differentEdges : ∀ a∈B,∀ b∈B,a≠b→elen p a≠elen p b
  oldLengths : ∀ a∈B,∀ r∈C,elen p a≠r

lemma choose_point (h : CTZDensity) (A B : Finset P) (C : Finset ℝ)
    (hcard : B.card≤3) (hra : ∀ a∈B,ratPoint a)
    (htri : ∀ a∈B,∀ b∈B,∀ c∈B,a≠b→a≠c→b≠c→noncol a b c)
    (center : P) {ε : ℝ} (hε : 0<ε) : ∃ p,ChoiceGood center ε A B C p := by
  let G1 : Set P := {p | ∀ a∈A,p≠a}
  let G2 : Set P := {p | ∀ a∈A,∀ b∈A,a≠b→noncol a b p}
  let G3 : Set P := {p | ∀ a∈B,∀ b∈B,a≠b→elen p a≠elen p b}
  let G4 : Set P := {p | ∀ a∈B,∀ r∈C,elen p a≠r}
  have H1 : goodOpen G1 := good_finset A (fun a=>{p | p≠a}) (fun a _=>point_good a)
  have H2 : goodOpen G2 := by
    refine good_finset A (fun a=>{p | ∀ b∈A,a≠b→noncol a b p}) ?_
    intro a _
    refine good_finset A (fun b=>{p | a≠b→noncol a b p}) ?_
    intro b _
    by_cases hab : a=b
    · simp [hab,good_univ]
    · simpa [hab] using line_good hab
  have H3 : goodOpen G3 := by
    refine good_finset B (fun a=>{p | ∀ b∈B,a≠b→elen p a≠elen p b}) ?_
    intro a _
    refine good_finset B (fun b=>{p | a≠b→elen p a≠elen p b}) ?_
    intro b _
    by_cases hab : a=b
    · simp [hab,good_univ]
    · simpa [hab] using distinct_lengths_good hab
  have H4 : goodOpen G4 :=
    good_finset B (fun a=>{p | ∀ r∈C,elen p a≠r}) (fun a _=>good_finset C (fun r=>{p|elen p a≠r}) (fun r _=>length_good a r))
  let G := ((G1∩G2)∩G3)∩G4
  have HG : goodOpen G := good_inter (good_inter (good_inter H1 H2) H3) H4
  have ball_nonempty : (ball center ε).Nonempty := ⟨center,mem_ball_self hε⟩
  have Hball : (G∩ball center ε).Nonempty := by
    obtain ⟨p,hp⟩ := HG.2.inter_open_nonempty _ isOpen_ball ball_nonempty
    exact ⟨p,hp.2,hp.1⟩
  have Hden := dense_anchor_set h B hcard hra htri
  obtain ⟨p,hp⟩ := Hden.inter_open_nonempty (G∩ball center ε) (HG.1.inter isOpen_ball) Hball
  exact ⟨p,⟨hp.2.1,hp.1.2,hp.1.1.1.1.1,hp.1.1.1.1.2,hp.2.2,hp.1.1.1.2,hp.1.1.2⟩⟩
end
end Nandakumar
#print axioms Nandakumar.pad_three
#print axioms Nandakumar.choose_point
