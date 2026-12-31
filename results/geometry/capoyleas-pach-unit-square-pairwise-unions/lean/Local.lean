import Continuity
import Witness

noncomputable section
namespace Squares
open Config

theorem equal_pairs (A B : Config) (h1 : A.R1 = B.R1)
    (h2 : A.R2 = B.R2) (h3 : A.R3 = B.R3) :
    ∀ i j : Fin 3, pair (A.point i) (A.point j) = pair (B.point i) (B.point j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [point,pair_self]
  · exact h1
  · exact h2
  · rw [pair_symm A.p orig, pair_symm B.p orig]; exact h1
  · exact h3
  · rw [pair_symm A.q orig, pair_symm B.q orig]; exact h2
  · rw [pair_symm A.q A.p, pair_symm B.q B.p]; exact h3

theorem points_near (C : Config) {ε : ℝ} (he : 0<ε) (hg : C.good) (hn : C.near ε) :
    ∀ i : Fin 3, |(C.point i).1|<ε ∧ |(C.point i).2|<ε := by
  rcases hg with ⟨ha,hb,hc,hd,_,_⟩
  rcases hn with ⟨hn1,hn2⟩
  intro i
  fin_cases i
  · simp [Config.point,Config.orig,he]
  · change |C.a|<ε ∧ |C.c+C.d|<ε
    rw [abs_of_pos ha,abs_of_pos (by linarith : 0<C.c+C.d)]
    exact ⟨by linarith,hn2⟩
  · change |C.a+C.b|<ε ∧ |C.c|<ε
    rw [abs_of_pos (by linarith : 0<C.a+C.b),abs_of_pos hc]
    exact ⟨hn1,by linarith⟩

theorem perturb_comparison {s v : ℝ} (hs : 0<s) (ht : 2*s<1) (hv : 0<v)
    (hg : (perturb s v).good) :
    (base s).R1 = (perturb s v).R1 ∧
    (base s).R2 = (perturb s v).R2 ∧
    (base s).R3 = (perturb s v).R3 ∧
    (base s).U < (perturb s v).U := by
  have hbg := base_good hs ht
  have hb : 0<pb s v := hg.2.1
  have hd : 0<pd s v := hg.2.2.2.1
  have hp : 0<prodBD s v := mul_pos hb hd
  have hB : 0<pertB s v := by unfold pertB; linarith
  have hR := target_pos hs ht
  have hl : 1<K s v ∧ prodBD s v*K s v*(K s v-1)=target s :=
    rootK_spec hp hR
  have hk : 1<(1-s)/s := (lt_div_iff₀ hs).2 (by linarith)
  rcases base_root_relation hs with ⟨e0,t0⟩
  have hdif := product_drop hs ht hv
  have htinc := (triple_growth hp hdif hk hl.1 (e0.trans hl.2.symm)).2
  rcases base_r s with ⟨br1,br2,br3,bt⟩
  rcases pert_r s v with ⟨pr1,pr2,pr3,pt⟩
  rw [hl.2] at pr1 pr2
  rw [product_fixed hB] at pr3
  rw [t0,← bt,← pt] at htinc
  rw [(base s).formula1 hbg,(base s).formula2 hbg,(base s).formula3 hbg,
    (base s).formulaU hbg,(perturb s v).formula1 hg,(perturb s v).formula2 hg,
    (perturb s v).formula3 hg,(perturb s v).formulaU hg, br1,br2,br3,pr1,pr2,pr3]
  exact ⟨rfl,rfl,rfl,by linarith⟩

theorem local_config_nonidentification (ε : ℝ) (he : 0<ε) :
    ∃ A B : Config, A.good ∧ B.good ∧ A.near ε ∧ B.near ε ∧
      A.R1=B.R1 ∧ A.R2=B.R2 ∧ A.R3=B.R3 ∧ A.U<B.U := by
  let s := min ε 1 / 4
  have hs : 0<s := div_pos (lt_min he (by norm_num)) (by norm_num)
  have ht : 2*s<1 := by
    have := min_le_right ε (1:ℝ)
    dsimp [s]; linarith
  have hε : 2*s<ε := by
    have := min_le_left ε (1:ℝ)
    dsimp [s]; linarith
  obtain ⟨v,hv,hg,hn⟩ := perturb_near hs ht hε
  rcases perturb_comparison hs ht hv hg with ⟨h1,h2,h3,h4⟩
  exact ⟨base s,perturb s v,base_good hs ht,hg,base_near hε,hn,h1,h2,h3,h4⟩

-- The local theorem is stated directly for actual Lebesgue areas and square families.
theorem local_nonidentification (ε : ℝ) (he : 0<ε) :
    ∃ A B : Fin 3 → Point,
      (∀ i, |(A i).1|<ε ∧ |(A i).2|<ε) ∧
      (∀ i, |(B i).1|<ε ∧ |(B i).2|<ε) ∧
      (∀ i j, pair (A i) (A j) = pair (B i) (B j)) ∧
      unionArea A < unionArea B := by
  obtain ⟨A,B,hA,hB,nA,nB,h1,h2,h3,h4⟩ := local_config_nonidentification ε he
  refine ⟨A.point,B.point,points_near A he hA nA,points_near B he hB nB,
    equal_pairs A B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

end Squares
