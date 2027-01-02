import Tail
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Instances.Real.Lemmas
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
def BSeq {E : Type*} [Norm E] (x : ℕ → E) : Prop := ∃ M:ℝ,∀ n,‖x n‖≤M
lemma BSeq.neg {E : Type*} [SeminormedAddGroup E] {x : ℕ→E} (hx : BSeq x) :
    BSeq (fun n => -x n) := by
  obtain ⟨M,hM⟩ := hx
  exact ⟨M,by simpa using hM⟩
lemma BSeq.sub {E : Type*} [SeminormedAddGroup E] {x y : ℕ→E} (hx : BSeq x) (hy : BSeq y) :
    BSeq (fun n => x n-y n) := by
  obtain ⟨M,hM⟩ := hx
  obtain ⟨N,hN⟩ := hy
  exact ⟨M+N,fun n => (norm_sub_le _ _).trans (add_le_add (hM n) (hN n))⟩
/-- Standard real Hilbert ultrapower of bounded sequences along U.
The quotient map is arbitrarily extended to all functions, with laws asserted only on bounded ones.
Druţu--Kapovich, Geometric Group Theory, Ch.10 ultralimits and Cor.19.3, p.614.
The norm and operations are those of the quotient; scalar inner product follows by polarization. -/
structure HilbertUltra (U : Ultrafilter ℕ) (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  point : (ℕ→H) → K
  onto : ∀ z : K, ∃ x : ℕ→H, BSeq x ∧ point x=z
  sub : ∀ x y, BSeq x → BSeq y → point (fun n => x n-y n)=point x-point y
  neg : ∀ x, BSeq x → point (fun n => -x n) = -point x
  norm_lim : ∀ x, BSeq x → Tendsto (fun n => ‖x n‖) U (𝓝 ‖point x‖)
  inner_lim : ∀ x y, BSeq x → BSeq y →
    Tendsto (fun n => inner ℝ (x n) (y n)) U (𝓝 (inner ℝ (point x) (point y)))
variable {U : Ultrafilter ℕ} (T : HilbertUltra U H K)
lemma real_limit_exists (U : Ultrafilter ℕ) {x : ℕ→ℝ} (hx : BSeq x) :
    ∃ c : ℝ, Tendsto x U (𝓝 c) := by
  obtain ⟨M,hM⟩ := hx
  have H : Set.Icc (-M) M ∈ U.map x := by
    change x ⁻¹' Set.Icc (-M) M ∈ U
    apply Filter.Eventually.of_forall
    intro n
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM n)
  obtain ⟨c,hc,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map x) H
  exact ⟨c,ht⟩
def uLim (U : Ultrafilter ℕ) (x : ℕ→ℝ) : ℝ := by
  classical
  exact if h : BSeq x then Classical.choose (real_limit_exists U h) else 0
lemma uLim_tendsto (U : Ultrafilter ℕ) {x : ℕ→ℝ} (h : BSeq x) :
    Tendsto x U (𝓝 (uLim U x)) := by
  unfold uLim; rw [dif_pos h]
  exact Classical.choose_spec (real_limit_exists U h)
lemma uLim_sub (U : Ultrafilter ℕ) {x y : ℕ→ℝ} (hx : BSeq x) (hy : BSeq y) :
    uLim U (fun n => x n-y n) = uLim U x-uLim U y :=
  tendsto_nhds_unique (uLim_tendsto U (hx.sub hy)) ((uLim_tendsto U hx).sub (uLim_tendsto U hy))
lemma uLim_const (U : Ultrafilter ℕ) (c : ℝ) :
    uLim U (fun _ => c) = c :=
  tendsto_nhds_unique (uLim_tendsto U ⟨‖c‖,fun _ => le_rfl⟩) tendsto_const_nhds
variable {e : ℕ → H} (he : Orthonormal ℝ e)
def UE (i : ℕ→ℕ) : K := T.point (fun n => e (i n))
abbrev UI := ↥(range (UE T (e:=e)))
def eUltra : UI T (e:=e) → K := Subtype.val
include he
lemma seq_e_bdd (i : ℕ→ℕ) : BSeq (fun n => e (i n)) :=
  ⟨1,fun n => (he.norm_eq_one (i n)).le⟩
lemma UE_norm (i : ℕ→ℕ) : ‖UE T (e:=e) i‖=1 :=
  tendsto_nhds_unique (T.norm_lim _ (seq_e_bdd he i))
    (by simpa [he.norm_eq_one] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) U (𝓝 1)))
lemma UE_inner_eq {i j : ℕ→ℕ} (h : ∀ᶠ n in U, i n=j n) :
    inner ℝ (UE T (e:=e) i) (UE T (e:=e) j) = 1 := by
  have H := T.inner_lim _ _ (seq_e_bdd he i) (seq_e_bdd he j)
  have h' : (fun n => inner ℝ (e (i n)) (e (j n))) =ᶠ[U] (fun _ => (1:ℝ)) := by
    filter_upwards [h] with n hn
    rw [hn,real_inner_self_eq_norm_sq,he.norm_eq_one]; norm_num
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr' h'.symm)
lemma UE_inner_ne {i j : ℕ→ℕ} (h : ∀ᶠ n in U, i n≠j n) :
    inner ℝ (UE T (e:=e) i) (UE T (e:=e) j) = 0 := by
  have H := T.inner_lim _ _ (seq_e_bdd he i) (seq_e_bdd he j)
  have h' : (fun n => inner ℝ (e (i n)) (e (j n))) =ᶠ[U] (fun _ => (0:ℝ)) := by
    filter_upwards [h] with n hn
    exact he.inner_eq_zero hn
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr' h'.symm)
lemma UE_eq_iff {i j : ℕ→ℕ} :
    UE T (e:=e) i = UE T (e:=e) j ↔ ∀ᶠ n in U,i n=j n := by
  constructor
  · intro eq
    by_contra hn
    have H := UE_inner_ne T he (U.eventually_not.mpr hn)
    rw [eq,real_inner_self_eq_norm_sq,UE_norm T he] at H
    norm_num at H
  · intro h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have H := norm_sub_sq_real (UE T (e:=e) i) (UE T (e:=e) j)
    rw [UE_inner_eq T he h,UE_norm T he,UE_norm T he] at H
    nlinarith
lemma ultra_orthonormal : Orthonormal ℝ (eUltra T (e:=e)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a,i,hi⟩ ⟨b,j,hj⟩
  subst a; subst b
  simp only [eUltra]
  split_ifs with h
  · have eq : UE T (e:=e) i = UE T (e:=e) j := congrArg Subtype.val h
    exact UE_inner_eq T he ((UE_eq_iff T he).mp eq)
  · apply UE_inner_ne T he
    apply U.eventually_not.mpr
    intro eq
    exact h (Subtype.ext ((UE_eq_iff T he).mpr eq))
lemma ultra_infinite : Infinite (UI T (e:=e)) := by
  let f : ℕ → UI T (e:=e) := fun i => ⟨UE T (e:=e) (fun _ => i),⟨fun _ => i,rfl⟩⟩
  apply Infinite.of_injective f
  intro i j h
  have B := (UE_eq_iff T he).mp (congrArg Subtype.val h)
  obtain ⟨_,hij⟩ := B.exists
  exact hij
end MP
