import GapSum

open Finset BigOperators
open scoped Classical
namespace Layered

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

noncomputable def mass (p : Law Ω) (T : Finset Ω) : ℝ := ∑ c ∈ T, p.p c
noncomputable def shannon (p : Law Ω) : ℝ := ∑ c : Ω, -p.p c * Real.log (p.p c)
noncomputable def binaryH (x : ℝ) : ℝ := -x*Real.log x - (1-x)*Real.log (1-x)
noncomputable def splitH (u v x : ℝ) : ℝ :=
  binaryH x + x*Real.log u + (1-x)*Real.log v

/- Classical Shannon entropy bound by a two-block partition: chain rule
   and maximum entropy log(card) on either block (Cover--Thomas, Elements
   of Information Theory, 2nd ed., Theorems 2.5.1 and 2.6.4).
   Finite sample spaces; both blocks nonempty. -/
def ShannonSplitBound : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (T : Finset Ω),
    0 < T.card → T.card < Fintype.card Ω →
    shannon p ≤ splitH T.card (Fintype.card Ω - T.card : ℕ) (mass p T)

theorem mass_nonneg (p : Law Ω) (T : Finset Ω) : 0 ≤ mass p T := by
  exact sum_nonneg (fun _ _ => p.nonneg _)
theorem mass_le_one (p : Law Ω) (T : Finset Ω) : mass p T ≤ 1 := by
  rw [← p.total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun c _ _ => p.nonneg c)
theorem mass_compl (p : Law Ω) (T : Finset Ω) [DecidableEq Ω] :
    mass p (univ \ T) = 1 - mass p T := by
  unfold mass
  have h := sum_sdiff (s₁:=T) (s₂:=univ) (f:=p.p) (subset_univ T)
  linarith [p.total]

noncomputable def pushLaw (p : Law Ω) (f : Ω → Γ) : Law Γ where
  p := fun y => mass p (univ.filter (fun c => f c = y))
  nonneg := fun _ => mass_nonneg _ _
  total := by
    classical
    unfold mass
    rw [sum_fiberwise_of_maps_to (f:=p.p) (g:=f) (t:=univ) (s:=univ) (by simp)]
    exact p.total

theorem pushLaw_mass (p : Law Ω) (f : Ω → Γ) (T : Finset Γ) :
    mass (pushLaw p f) T = mass p (univ.filter (fun c => f c ∈ T)) := by
  classical
  simp only [mass,pushLaw]
  exact sum_fiberwise_eq_sum_filter univ T f p.p

theorem shannon_push (p : Law Ω) (f : Ω → Γ) :
    shannon (pushLaw p f) =
      ∑ c : Ω, -p.p c * Real.log (mass p (univ.filter (fun d => f d = f c))) := by
  classical
  unfold shannon pushLaw mass
  calc
    _ = ∑ y : Γ, ∑ c ∈ univ.filter (fun d => f d = y),
      -p.p c * Real.log (∑ d ∈ univ.filter (fun d => f d = f c), p.p d) := by
        apply sum_congr rfl
        intro y hy
        rw [← sum_neg_distrib, sum_mul]
        apply sum_congr rfl
        intro c hc
        rw [(mem_filter.mp hc).2]
    _ = _ := by
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

variable {s : ℕ} (n : Fin s → ℕ)

theorem entropy_push (p : Law (Code n)) (Q : Finset (Coord n)) (f : Code n → Γ)
    (hf : ∀ c d, agrees n Q c d ↔ f c = f d) :
    entropy n p Q = shannon (pushLaw p f) := by
  classical
  rw [shannon_push]
  unfold entropy mass
  apply sum_congr rfl
  intro c hc
  have he : fiber n Q c = univ.filter (fun d => f d = f c) := by
    ext d; simp [mem_fiber,hf,eq_comm]
  rw [he]

theorem entropy_loss_uniform_fibers (p : Law (Code n)) (Q : Finset (Coord n))
    (h : ∀ c d, d ∈ fiber n Q c → p.p d = p.p c) :
    entropy n p Q =
      shannon p - ∑ c : Code n, p.p c * Real.log ((fiber n Q c).card) := by
  classical
  unfold entropy shannon
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c hc
  have he : ∑ d ∈ fiber n Q c, p.p d = (fiber n Q c).card * p.p c := by
    calc
      _ = ∑ _d ∈ fiber n Q c, p.p c := sum_congr rfl (fun d hd => h c d hd)
      _ = _ := by simp
  rw [he]
  by_cases hp : p.p c = 0
  · simp [hp]
  · have hc : (0:ℝ) < (fiber n Q c).card := by exact_mod_cast card_pos.mpr ⟨c,self_mem_fiber n Q c⟩
    rw [Real.log_mul hc.ne' hp]
    ring

noncomputable def splitLaw [DecidableEq Ω] (T : Finset Ω) (x : ℝ)
    (hT : T.Nonempty) (hTc : (univ \ T).Nonempty)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : Law Ω where
  p := fun c => if c ∈ T then x/T.card else (1-x)/(univ \ T).card
  nonneg := fun c => by split <;> positivity
  total := by
    have hc : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hc' : (0:ℝ) < (univ \ T).card := by exact_mod_cast hTc.card_pos
    rw [← sum_add_sum_compl T]
    have h1 : (∑ c ∈ T, if c ∈ T then x / (T.card : ℝ) else (1-x)/(univ \ T).card) = x := by
      rw [sum_congr rfl (fun _ h => if_pos h),sum_const,nsmul_eq_mul]
      field_simp
    have h2 : (∑ c ∈ univ \ T, if c ∈ T then x / (T.card : ℝ) else (1-x)/(univ \ T).card) = 1-x := by
      rw [sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2),sum_const,nsmul_eq_mul]
      field_simp
    change (∑ c ∈ T, _) + (∑ c ∈ univ \ T, _) = _
    rw [h1,h2]
    ring

theorem splitLaw_mass [DecidableEq Ω] (T : Finset Ω) (x : ℝ)
    (hT : T.Nonempty) (hTc : (univ \ T).Nonempty) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    mass (splitLaw T x hT hTc hx hx') T = x := by
  unfold mass splitLaw
  rw [sum_congr rfl (fun _ h => if_pos h),sum_const,nsmul_eq_mul]
  have hc : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  field_simp

theorem splitLaw_entropy [DecidableEq Ω] (T : Finset Ω) (x : ℝ)
    (hT : T.Nonempty) (hTc : (univ \ T).Nonempty) (hx : 0 < x) (hx' : x < 1) :
    shannon (splitLaw T x hT hTc hx.le hx'.le) =
      splitH T.card (univ \ T).card x := by
  have hc : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hc' : (0:ℝ) < (univ \ T).card := by exact_mod_cast hTc.card_pos
  have h1 : (0:ℝ) < 1-x := by linarith
  unfold shannon splitLaw
  rw [← sum_add_sum_compl T]
  have hA : (∑ c ∈ T, -(if c ∈ T then x/(T.card:ℝ) else (1-x)/(univ \ T).card) *
      Real.log (if c ∈ T then x/(T.card:ℝ) else (1-x)/(univ \ T).card)) =
      -x*Real.log (x/T.card) := by
    rw [sum_congr rfl (fun _ h => by rw [if_pos h]),sum_const,nsmul_eq_mul]
    field_simp
  have hB : (∑ c ∈ univ \ T, -(if c ∈ T then x/(T.card:ℝ) else (1-x)/(univ \ T).card) *
      Real.log (if c ∈ T then x/(T.card:ℝ) else (1-x)/(univ \ T).card)) =
      -(1-x)*Real.log ((1-x)/(univ \ T).card) := by
    rw [sum_congr rfl (fun _ h => by rw [if_neg (mem_sdiff.mp h).2]),sum_const,nsmul_eq_mul]
    field_simp
  change (∑ c ∈ T, _) + (∑ c ∈ univ \ T, _) = _
  rw [hA,hB,Real.log_div hx.ne' hc.ne',Real.log_div h1.ne' hc'.ne']
  unfold splitH binaryH
  ring

end Layered

