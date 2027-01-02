import Strict
import Lift
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {U : Ultrafilter ℕ} (T : HilbertUltra U H K)
variable {e : ℕ→H} (he : Orthonormal ℝ e)
lemma BSeq.fst {p : ℕ → H × ℝ} (hp : BSeq p) : BSeq (fun n => (p n).1) := by
  obtain ⟨M,hM⟩ := hp
  exact ⟨M,fun n => (le_max_left _ _).trans (hM n)⟩
lemma BSeq.snd {p : ℕ → H × ℝ} (hp : BSeq p) : BSeq (fun n => (p n).2) := by
  obtain ⟨M,hM⟩ := hp
  exact ⟨M,fun n => (le_max_right _ _).trans (hM n)⟩
lemma BSeq.prod {x : ℕ→H} {t : ℕ→ℝ} (hx : BSeq x) (ht : BSeq t) :
    BSeq (fun n => (x n,t n)) := by
  obtain ⟨M,hM⟩ := hx
  obtain ⟨N,hN⟩ := ht
  exact ⟨max M N,fun n => max_le_max (hM n) (hN n)⟩
def pointPair (p : ℕ→H × ℝ) : K × ℝ :=
  (T.point (fun n => (p n).1),uLim U (fun n => (p n).2))
lemma pointPair_surj (c : K × ℝ) : ∃ p : ℕ→H × ℝ, BSeq p ∧ pointPair T p=c := by
  obtain ⟨x,hx,hxc⟩ := T.onto c.1
  refine ⟨fun n => (x n,c.2), BSeq.prod hx ⟨‖c.2‖,fun _ => le_rfl⟩,?_⟩
  simp [pointPair,hxc,uLim_const]
lemma pointPair_sub {p q : ℕ→H × ℝ} (hp : BSeq p) (hq : BSeq q) :
    pointPair T (fun n => p n-q n) = pointPair T p-pointPair T q := by
  change (T.point (fun n=>(p n).1-(q n).1),uLim U (fun n=>(p n).2-(q n).2)) =
    (T.point (fun n=>(p n).1)-T.point (fun n=>(q n).1),uLim U (fun n=>(p n).2)-uLim U (fun n=>(q n).2))
  rw [T.sub _ _ hp.fst hq.fst,uLim_sub U hp.snd hq.snd]
include he
lemma N_lim {p : ℕ→H × ℝ} (hp : BSeq p) :
    Tendsto (fun n => N e (p n)) U (𝓝 (N (eUltra T (e:=e)) (pointPair T p))) := by
  have H := T.norm_lim _ hp.fst
  have hs := uLim_tendsto U hp.snd
  have hpW := W_lim T he _ hp.fst
  have hnW := W_lim T he _ hp.fst.neg
  rw [T.neg _ hp.fst] at hnW
  have B := ((H.div_const 2).max hs.abs).max ((hpW.sub hs).max (hnW.add hs))
  exact B
lemma N_diff_lim {p q : ℕ→H × ℝ} (hp : BSeq p) (hq : BSeq q) :
    Tendsto (fun n => N e (p n-q n)) U
      (𝓝 (N (eUltra T (e:=e)) (pointPair T p-pointPair T q))) := by
  rw [← pointPair_sub T hp hq]
  exact N_lim T he (hp.sub hq)
omit he in
def UniformStrict (e : ℕ → H) : Prop :=
  ∃ r : ℝ, r < 1 ∧ ∀ A : Set (H × ℝ), A.Nonempty →
    (∀ a∈A,∀ b∈A,N e (a-b) ≤ 1) → ∃ c : H × ℝ,∀ a∈A,N e (a-c) ≤ r
include T in
lemma uniform_strict (wc : WeakCompactness K) (hU : (U : Filter ℕ) ≤ atTop) :
    UniformStrict e := by
  classical
  by_contra! h
  unfold UniformStrict at h
  push_neg at h
  have B (n : ℕ) : ∃ A : Set (H × ℝ), A.Nonempty ∧
      (∀ a∈A,∀ b∈A,N e (a-b) ≤ 1) ∧
      ∀ c : H × ℝ, ∃ a∈A,1-1/((n:ℝ)+1) < N e (a-c) := by
    exact h (1-1/((n:ℝ)+1)) (sub_lt_self _ (by positivity))
  choose A hne hd hb using B
  let o (n : ℕ) : H × ℝ := Classical.choose (hne n)
  have ho : ∀ n,o n ∈ A n := fun n => Classical.choose_spec (hne n)
  let Astar : Set (K × ℝ) := {z | ∃ a : ℕ→H × ℝ, (∀ n,a n∈A n) ∧
    z = pointPair T (fun n => a n-o n)}
  have hbdd (a : ℕ→H × ℝ) (ha : ∀ n,a n∈A n) : BSeq (fun n => a n-o n) := by
    refine ⟨2,?_⟩
    intro n; linarith [N_lower (e:=e) (a n-o n),hd n (a n) (ha n) (o n) (ho n)]
  have hs : Astar.Nonempty := ⟨pointPair T (fun n => o n-o n),o,ho,rfl⟩
  have hdstar : ∀ a∈Astar,∀ b∈Astar,N (eUltra T (e:=e)) (a-b) ≤ 1 := by
    rintro a ⟨aa,haa,rfl⟩ b ⟨bb,hbb,rfl⟩
    apply le_of_tendsto (N_diff_lim T he (hbdd aa haa) (hbdd bb hbb))
    apply Eventually.of_forall
    intro n
    rw [show aa n-o n-(bb n-o n) = aa n-bb n by abel]
    exact hd n _ (haa n) _ (hbb n)
  letI : Infinite (UI T (e:=e)) := ultra_infinite T he
  obtain ⟨c,r,hr,hc⟩ := strict_center (ultra_orthonormal T he) wc (by norm_num : (0:ℝ)<1) hs hdstar
  obtain ⟨p,hp,rfl⟩ := pointPair_surj T c
  have E (n : ℕ) : ∃ a∈A n, 1-1/((n:ℝ)+1) < N e (a-(p n+o n)) :=
    hb n (p n+o n)
  choose a ha hfar using E
  let z := pointPair T (fun n => a n-o n)
  have hz : z ∈ Astar := ⟨a,ha,rfl⟩
  have hlim0 : Tendsto (fun n : ℕ => 1-1/((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1
  have hlim := N_diff_lim T he (hbdd a ha) hp
  have hge : 1 ≤ N (eUltra T (e:=e)) (z-pointPair T p) := by
    apply le_of_tendsto_of_tendsto (hlim0.mono_left hU) hlim
    apply Eventually.of_forall
    intro n
    change 1-1/((n:ℝ)+1) ≤ N e (a n-o n-p n)
    rw [show a n-o n-p n = a n-(p n+o n) by abel]
    exact (hfar n).le
  exact (not_le_of_gt hr) (hge.trans (hc z hz))
end MP
