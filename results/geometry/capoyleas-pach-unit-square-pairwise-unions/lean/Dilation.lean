import Local

noncomputable section
namespace Squares
open Config Filter
open scoped Topology

def dilate (C : Config) (v : ℝ) : Config :=
  ⟨(1+v)*C.a,(1+v)*C.b,(1+v)*C.c,(1+v)*C.d⟩

theorem dilate_zero (C : Config) : dilate C 0 = C := by
  cases C; simp [dilate]

theorem dilate_continuity (C : Config) :
    ContinuousAt (fun v => (dilate C v).a) 0 ∧
    ContinuousAt (fun v => (dilate C v).b) 0 ∧
    ContinuousAt (fun v => (dilate C v).c) 0 ∧
    ContinuousAt (fun v => (dilate C v).d) 0 := by
  unfold dilate
  dsimp
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

def polyU (C : Config) : ℝ := 3-C.r1-C.r2-C.r3+C.t

theorem polyU_continuity (C : Config) : ContinuousAt (fun v => polyU (dilate C v)) 0 := by
  unfold polyU dilate Config.r1 Config.r2 Config.r3 Config.t
  dsimp
  fun_prop

theorem dilate_reverses (C : Config) {v : ℝ} (hv : 0<v)
    (hC : C.good) (hD : (dilate C v).good) :
    C.R1 < (dilate C v).R1 ∧ C.R2 < (dilate C v).R2 ∧ C.R3 < (dilate C v).R3 := by
  obtain ⟨ha,hb,hc,hd,hab,hcd⟩ := hC
  obtain ⟨ja,jb,jc,jd,jab,jcd⟩ := hD
  have ea : C.a < (dilate C v).a := by
    dsimp [dilate]; nlinarith [mul_pos hv ha]
  have eb : C.b < (dilate C v).b := by
    dsimp [dilate]; nlinarith [mul_pos hv hb]
  have ec : C.c < (dilate C v).c := by
    dsimp [dilate]; nlinarith [mul_pos hv hc]
  have ed : C.d < (dilate C v).d := by
    dsimp [dilate]; nlinarith [mul_pos hv hd]
  have er1 : (dilate C v).r1 < C.r1 := by
    unfold r1
    apply mul_lt_mul
    · linarith
    · linarith
    · linarith
    · linarith
  have er2 : (dilate C v).r2 < C.r2 := by
    unfold r2
    apply mul_lt_mul
    · linarith
    · linarith
    · linarith
    · linarith
  have er3 : (dilate C v).r3 < C.r3 := by
    unfold r3
    apply mul_lt_mul
    · linarith
    · linarith
    · linarith
    · linarith
  rw [C.formula1 ⟨ha,hb,hc,hd,hab,hcd⟩,C.formula2 ⟨ha,hb,hc,hd,hab,hcd⟩,
    C.formula3 ⟨ha,hb,hc,hd,hab,hcd⟩,
    (dilate C v).formula1 ⟨ja,jb,jc,jd,jab,jcd⟩,
    (dilate C v).formula2 ⟨ja,jb,jc,jd,jab,jcd⟩,
    (dilate C v).formula3 ⟨ja,jb,jc,jd,jab,jcd⟩]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem small_dilation {C B : Config} {ε : ℝ} (hC : C.good) (hn : C.near ε)
    (hgap : C.U<B.U) :
    ∃ v, 0<v ∧ (dilate C v).good ∧ (dilate C v).near ε ∧ (dilate C v).U<B.U := by
  rcases dilate_continuity C with ⟨ha,hb,hc,hd⟩
  have hgood := good_near_eventually (dilate C) ε ha hb hc hd
    (by rw [dilate_zero]; exact hC) (by rw [dilate_zero]; exact hn)
  have hc : ContinuousAt (fun _ : ℝ => B.U) 0 := continuousAt_const
  have hlt : polyU (dilate C 0) < B.U := by
    rw [dilate_zero,polyU,← C.formulaU hC]; exact hgap
  have hclose := (polyU_continuity C).eventually_lt hc hlt
  apply positive_nearby
  filter_upwards [hgood,hclose] with v hg hv
  obtain ⟨j1,j2⟩ := hg
  refine ⟨j1,j2,?_⟩
  rw [(dilate C v).formulaU j1]
  exact hv

theorem local_config_reversal (ε : ℝ) (he : 0<ε) :
    ∃ A B : Config, A.good ∧ B.good ∧ A.near ε ∧ B.near ε ∧
      A.R1<B.R1 ∧ A.R2<B.R2 ∧ A.R3<B.R3 ∧ B.U<A.U := by
  obtain ⟨C,A,hC,hA,nC,nA,h1,h2,h3,h4⟩ := local_config_nonidentification ε he
  obtain ⟨v,hv,hB,nB,hgap⟩ := small_dilation hC nC h4
  rcases dilate_reverses C hv hC hB with ⟨j1,j2,j3⟩
  exact ⟨A,dilate C v,hA,hB,nA,nB,h1 ▸ j1,h2 ▸ j2,h3 ▸ j3,hgap⟩

theorem local_strict_reversal (ε : ℝ) (he : 0<ε) :
    ∃ A B : Fin 3 → Point,
      (∀ i, |(A i).1|<ε ∧ |(A i).2|<ε) ∧
      (∀ i, |(B i).1|<ε ∧ |(B i).2|<ε) ∧
      (∀ i j, i ≠ j → pair (A i) (A j) < pair (B i) (B j)) ∧
      unionArea B < unionArea A := by
  obtain ⟨A,B,hA,hB,nA,nB,h1,h2,h3,h4⟩ := local_config_reversal ε he
  refine ⟨A.point,B.point,points_near A he hA nA,points_near B he hB nB,
    A.area_order B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

end Squares
