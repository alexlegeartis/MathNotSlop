import Bellman
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

lemma capital_terminal_constant {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool}
    (hr:m.allowed r) (α:ℝ) (y:Scenario m r→ℝ) (c:ℝ)
    (hy:∀ i,∑ j,overlapMatrix π α i j*y j=c)
    (w:History m) (hl:¬m.live w.val) : capital π α y w.val=c := by
  obtain ⟨E,hE,hgood,H⟩:=terminal_row hp α hr w.property hl
  let i:Scenario m r:=⟨m.template r E,⟨E,hE,hgood,rfl⟩⟩
  have he:=hy i
  unfold capital
  rw [←he]
  apply Finset.sum_congr rfl
  intro j hj
  unfold overlapMatrix
  rw [←rep_template j,H (representative j) (rep_motif j)]

/-- The waiting-time identity is the already established Theorem 4.1 of
Pozdnyakov. Here the exact finite iid model needs no assumed solution,
by Main's invertibility result; this lemma proves the formula for that
solution in the finite-horizon supremum formulation of expectation. -/
theorem expected_wait_formula {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) (y:Scenario m r→ℝ) (hy:∀ i,∑ j,overlapMatrix π 1 i j*y j=1) :
    0<∑ j,y j ∧ expectedWait π (emptyHistory m)=(∑ j,y j)⁻¹ := by
  let C:History m→ℝ:=fun w=>capital π 1 y w.val
  let D:ℝ:=∑ j,y j
  have ct:∀ w,¬m.live w.val→C w=1 :=capital_terminal_constant hp hr 1 y 1 hy
  have cl:∀ w,m.live w.val→∑ a,π a*C (next w a)=C w+D:=by
    intro w h
    simpa [C,D] using capital_average hp hone 1 y w h
  have cz:C (emptyHistory m)=0:=capital_nil π 1 y
  have ctr:∀ w,C w=C (trimHistory w):=fun w=>capital_truncate π 1 y w.val
  obtain ⟨z,hz⟩:=history_terminal_exists m
  have reach:∀ P:History m→Prop,(∀ s,¬m.live s.val→P s)→
      (∀ s,¬¬m.live s.val→(∃ a,P (next s a))→P s)→∀ s,P s := by
    intro P h1 h2
    exact history_reach m P h1 (fun s hs h=>h2 s (not_not_intro hs) h)
  let U:=fun w:History m=>1-C w
  let V:=fun w:History m=>C w-1
  have Uf:(Set.range U).Finite:=finite_of_trim U (fun w=>by dsimp [U]; rw [←ctr w])
  have Vf:(Set.range V).Finite:=finite_of_trim V (fun w=>by dsimp [V]; rw [←ctr w])
  have Ut:∀ w,¬m.live w.val→U w=0:=by intro w h; simp [U,ct w h]
  have Vt:∀ w,¬m.live w.val→V w=0:=by intro w h; simp [V,ct w h]
  have Ul:∀ w,m.live w.val→∑ a,π a*U (next w a)=U w-D:=by
    intro w hw
    simp only [U,mul_sub,mul_one,Finset.sum_sub_distrib,hone,cl w hw]; ring
  have Vl:∀ w,m.live w.val→∑ a,π a*V (next w a)=V w+D:=by
    intro w hw
    simp only [V,mul_sub,mul_one,Finset.sum_sub_distrib,hone,cl w hw]; ring
  have hD:0<D:=by
    by_contra! hbad
    have H:=maxPrinciple π hp hone U Uf ⟨z,Ut z hz⟩ next (fun w=>¬m.live w.val) Ut reach
      (fun w h hw=>by rw [Ul w (not_not.mp h)]; linarith)
    have he:=H (emptyHistory m)
    dsimp [U] at he
    rw [cz] at he
    linarith
  have ub:∀ w,C w≤1:=by
    intro w
    have H:=maxPrinciple π hp hone V Vf ⟨z,Vt z hz⟩ next (fun w=>¬m.live w.val) Vt reach
      (fun s h hs=>by rw [Vl s (not_not.mp h)]; linarith)
    have he:=H w
    dsimp [V] at he
    linarith
  let H:=fun w:History m=>U w/D
  have Hnon:∀ w,0≤H w:=fun w=>div_nonneg (sub_nonneg.mpr (ub w)) hD.le
  have Ht:∀ w,¬m.live w.val→H w=0:=fun w h=>by dsimp [H]; rw [Ut w h,zero_div]
  have Hl:∀ w,m.live w.val→H w=1+∑ a,π a*H (next w a):=by
    intro w hw
    dsimp [H]
    have eq: ∑ a,π a*(U (next w a)/D)=(U w-D)/D:=by
      simp only [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul,Ul w hw]
    rw [eq]; field_simp [hD.ne']; ring
  have Htrim:∀ w,H w=H (trimHistory w):=fun w=>by dsimp [H,U]; rw [←ctr w]
  refine ⟨hD,?_⟩
  rw [expectedWait_eq_of_bellman hp hone H Hnon Ht Hl Htrim]
  dsimp [H,U,D]
  rw [cz,sub_zero,one_div]
end
end Poz
