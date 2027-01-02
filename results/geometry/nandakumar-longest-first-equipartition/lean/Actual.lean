import Numeric
import Arc
namespace GreedyCut
open Set
noncomputable section
lemma quad_ccw : cyclicCCW quad := by
  refine ⟨by decide,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [quad,A,B,C,D,Prod.mk.injEq] at h <;> rfl
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk <;> norm_num [quad,A,B,C,D,det]
lemma rem_ccw : cyclicCCW rem := by
  refine ⟨by decide,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [rem,A,B,E,D,Prod.mk.injEq] at h <;> rfl
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk <;> norm_num [rem,A,B,E,D,det]
lemma alt_ccw : cyclicCCW altRem := by
  refine ⟨by decide,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [altRem,A,B,C,X,Prod.mk.injEq] at h <;> rfl
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk <;> norm_num [altRem,A,B,C,X,det]
lemma greedy_remaining : otherHull quad 1 3 (1/3) 0 = region rem := by
  unfold otherHull region
  rw [greedy_first_pts.1,greedy_first_pts.2]
  congr 1
  ext z
  constructor
  · rintro (rfl|rfl|⟨k,hk,rfl⟩)
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · fin_cases k <;> norm_num [Set.mem_compl_iff,Set.mem_Ioc,Fin.lt_def] at hk
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact Or.inr (Or.inr ⟨0,by decide,rfl⟩)
    · exact Or.inr (Or.inr ⟨1,by decide,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
lemma alt_remaining : otherHull quad 1 3 1 (10/21) = region altRem := by
  unfold otherHull region
  rw [alt_first_pts.1,alt_first_pts.2]
  congr 1
  ext z
  constructor
  · rintro (rfl|rfl|⟨k,hk,rfl⟩)
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · fin_cases k <;> norm_num [Set.mem_compl_iff,Set.mem_Ioc,Fin.lt_def] at hk
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact Or.inr (Or.inr ⟨0,by decide,rfl⟩)
    · exact Or.inr (Or.inr ⟨1,by decide,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
structure ExampleFacts : Prop where
  quad : PolygonFacts GreedyCut.quad
  rem : PolygonFacts GreedyCut.rem
  alt : PolygonFacts GreedyCut.altRem
lemma quad_area (P : ExampleFacts) : areaR (region quad)=10 := by
  linarith [(P.quad).area,quad_area2]
lemma rem_area (P : ExampleFacts) : areaR (region rem)=20/3 := by
  linarith [(P.rem).area,rem_area2]
lemma alt_area (P : ExampleFacts) : areaR (region altRem)=20/3 := by
  linarith [(P.alt).area,alt_area2]
lemma realize_thirds (P : ExampleFacts) :
    ∃ L L' A' B' C', SplitR (region quad) L (region rem) E D ∧
      areaR L=10/3 ∧ SplitR (region rem) L' A' B F ∧ areaR L'=10/3 ∧
      SplitR (region quad) B' (region altRem) C X ∧ areaR B'=10/3 ∧
      SplitR (region altRem) C' (arcHull altRem 1 3 1 (10/11)) C Y ∧
      areaR C'=10/3 := by
  let fq := P.quad
  let fr := P.rem
  let fa := P.alt
  have Hq := fq.shoelace 1 3 (1/3) 0 (by decide) (by norm_num) (by norm_num)
  have hc : cap2 quad 1 3 (1/3) 0=20/3 := by rw [quad_cap13]; norm_num
  rw [hc,quad_area2] at Hq
  have G := fq.clip 1 3 (1/3) 0 (by decide) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [greedy_remaining,greedy_first_pts.1,greedy_first_pts.2] at G
  have Hr := fr.shoelace 1 3 0 (1/3) (by decide) (by norm_num) (by norm_num)
  have hcr : cap2 rem 1 3 0 (1/3)=20/3 := by rw [rem_cap13]; norm_num
  rw [hcr,rem_area2] at Hr
  have R := fr.clip 1 3 0 (1/3) (by decide) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [greedy_second_pts.1,greedy_second_pts.2] at R
  have Hqa := fq.shoelace 1 3 1 (10/21) (by decide) (by norm_num) (by norm_num)
  have hca : cap2 quad 1 3 1 (10/21)=20/3 := by rw [quad_cap13]; norm_num
  rw [hca,quad_area2] at Hqa
  have Q := fq.clip 1 3 1 (10/21) (by decide) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [alt_remaining,alt_first_pts.1,alt_first_pts.2] at Q
  have Ha := fa.shoelace 1 3 1 (10/11) (by decide) (by norm_num) (by norm_num)
  have hca' : cap2 altRem 1 3 1 (10/11)=20/3 := by
    norm_num [cap2,edge,det,mix,next,altRem,A,B,C,X,Finset.sum_filter,Fin.sum_univ_four,Fin.lt_def]
  rw [hca',alt_area2] at Ha
  have S := fa.clip 1 3 1 (10/11) (by decide) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [alt_second_pts.1,alt_second_pts.2] at S
  exact ⟨_,_,_,_,_,G,by linarith,R,by linarith,Q,by linarith,S.revAB,by linarith⟩
lemma any_quad_bound (P : ExampleFacts) {x y : Pt} (g : admissibleR (region quad) (10/3) x y) :
    lenSq x y≤229/9 := by
  obtain ⟨U,V,S,e⟩:=g
  obtain ⟨i,j,s,t,hp,Hxy⟩:=extractR (P.quad) S
  rw [e,show 2*(10/3:ℝ)=20/3 by ring] at hp
  rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact quad_bound hp
  · rw [len_symm]; exact quad_bound hp
lemma any_rem_bound (P : ExampleFacts) {x y : Pt} (g : admissibleR (region rem) (10/3) x y) :
    lenSq x y≤173/9 := by
  obtain ⟨U,V,S,e⟩:=g
  obtain ⟨i,j,s,t,hp,Hxy⟩:=extractR (P.rem) S
  rw [e,show 2*(10/3:ℝ)=20/3 by ring] at hp
  rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rem_bound hp
  · rw [len_symm]; exact rem_bound hp
lemma actual_longest (P : ExampleFacts) :
    longestR (region quad) (10/3) E D ∧ longestR (region rem) (10/3) B F := by
  obtain ⟨L,L',A',B',C',S,hL,T,hL',_⟩:=realize_thirds P
  constructor
  · refine ⟨⟨L,region rem,S,hL⟩,?_⟩
    intro x y g
    rw [metric_eq,metric_eq,greedy_first_length]
    exact Real.sqrt_le_sqrt (any_quad_bound P g)
  · refine ⟨⟨L',A',T,hL'⟩,?_⟩
    intro x y g
    rw [metric_eq,metric_eq,greedy_second_length]
    exact Real.sqrt_le_sqrt (any_rem_bound P g)
lemma actual_first_unique (P : ExampleFacts) {x y : Pt} (g : longestR (region quad) (10/3) x y) :
    lenSq x y=229/9 ∧ ((x=E ∧ y=D) ∨ (x=D ∧ y=E)) := by
  have H := g.2 E D (actual_longest P).1.1
  rw [metric_eq,metric_eq,greedy_first_length,Real.sqrt_le_sqrt_iff (length_nonneg x y)] at H
  have eq := le_antisymm (any_quad_bound P g.1) H
  obtain ⟨U,V,S,e⟩:=g.1
  obtain ⟨i,j,s,t,hp,Hxy⟩:=extractR (P.quad) S
  rw [e,show 2*(10/3:ℝ)=20/3 by ring] at hp
  have ex (hxy : lenSq (edge quad i s) (edge quad j t)=229/9) :
      (edge quad i s=E ∧ edge quad j t=D) ∨ (edge quad i s=D ∧ edge quad j t=E) :=
    quad_table_unique (quad_pin_table hp (bound_eq_pinned quad_proper
      (fun _ _ _ _ h hp=>quad_table_bound (quad_pin_table h hp)) hp hxy)) hxy
  refine ⟨eq,?_⟩
  rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ex eq
  · rw [len_symm] at eq
    rcases ex eq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
lemma actual_first_rem (P : ExampleFacts) {U V : Set Pt} {x y : Pt}
    (S : SplitR (region quad) U V x y) (a : areaR U=10/3)
    (g : longestR (region quad) (10/3) x y) : V=region rem := by
  have g' := (actual_first_unique P g).2
  have T : SplitR (region quad) U V E D := by
    rcases g' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact S
    · exact S.revXY
  rw [←greedy_first_pts.1,←greedy_first_pts.2] at T
  have H := (P.quad).unique 1 3 (1/3) 0 (by decide) (by norm_num) (by norm_num) T
  rw [greedy_remaining] at H
  rcases H with ⟨_,e⟩|⟨e,f⟩
  · exact e
  · rw [f,rem_area P] at a
    norm_num at a
/-- Given standard polygon geometry, the exact convex bodies and actual H¹ perimeters
provide a counterexample to the greedy rule, against every greedy second cut. -/
theorem conditional_counterexample (P : ExampleFacts) :
    ∃ U' V' W', ThirdsR (region quad) U' V' W' ∧
      (∃ U V W R x y z w, SplitR (region quad) U R x y ∧
        SplitR R V W z w ∧ areaR U=areaR (region quad)/3 ∧ areaR V=areaR R/2 ∧
        longestR (region quad) (areaR (region quad)/3) x y ∧ longestR R (areaR R/2) z w) ∧
      ∀ U V W R x y z w, SplitR (region quad) U R x y → SplitR R V W z w →
        areaR U=areaR (region quad)/3 → areaR V=areaR R/2 →
        longestR (region quad) (areaR (region quad)/3) x y →
        perR U + perR V + perR W < perR U' + perR V' + perR W' := by
  obtain ⟨L,L',A',B',C',S,hL,T,hL',Q,hB',Z,hC'⟩:=realize_thirds P
  have Eqa := quad_area P
  have Era := rem_area P
  have Eba := alt_area P
  refine ⟨B',C',_,thirdsR Q Z (by linarith) (by linarith),?_,?_⟩
  · exact ⟨L,L',A',region rem,E,D,B,F,S,T,by linarith,by linarith,
      by rw [Eqa,show (10:ℝ)/3=10/3 by rfl]; exact (actual_longest P).1,
      by rw [Era,show (20/3:ℝ)/2=10/3 by ring]; exact (actual_longest P).2⟩
  · intro U V W R x y z w p q a b g
    rw [Eqa] at a g
    have rr := actual_first_rem P p a g
    subst R
    rw [Era,show (20/3:ℝ)/2=10/3 by ring] at b
    have H := any_rem_bound P ⟨V,W,q,b⟩
    apply improveR p q Q Z
    rw [(actual_first_unique P g).1,alt_first_length,alt_second_length]
    have K : Real.sqrt (229/9:ℝ)+Real.sqrt (lenSq z w) ≤
        Real.sqrt (229/9:ℝ)+Real.sqrt (173/9:ℝ) := by
      linarith [Real.sqrt_le_sqrt H]
    exact K.trans_lt strict_gain
end
end GreedyCut
