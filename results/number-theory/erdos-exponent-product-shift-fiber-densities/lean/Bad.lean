import SplitMoment

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

def largeSquare (P k m : ℕ) : Prop :=
  k<m ∧ ∃ q : ℕ, q.Prime ∧ P<q ∧ q^2∣m-k

theorem largeSquare_bound (X P k : ℕ) : freq X (largeSquare P k) ≤ primeTail P := by
  apply (freq_mono X (Q:=fun m=> ∃ q∈(range (X+1)).filter (fun q=>q.Prime ∧ P<q), k<m ∧ q^2∣m-k) (by
    intro m hm hmX h
    obtain ⟨hkm,q,hq,hP,hd⟩ := h
    have hle := Nat.le_of_dvd (by omega : 0<m-k) ((dvd_pow_self _ (by decide : 2≠0)).trans hd)
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,hP⟩,hkm,hd⟩)).trans
  apply (freq_union_fin _ _ _).trans
  apply (Finset.sum_le_sum (g:=fun q:ℕ=>(q:ℝ)⁻¹^2) ?_).trans (primeTail_sums _ P _)
  · intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    simpa [one_div, inv_pow, Nat.cast_pow] using freq_shift_dvd X k (p^2) (pow_pos hpp.1.pos _)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2

def initialBad (S : Finset ℕ) (L r : ℕ→ℕ) (P R m : ℕ) : Prop :=
  event S L r m ∧ ∃ k∈range (R+1), k<m ∧ ∃ q : ℕ, q.Prime ∧ P<q ∧ q∉S ∧ q^2∣m-k

theorem initialBad_event_upper (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime)
    (P R : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X in atTop, freq X (initialBad S L r P R) ≤
      eventMass S L * ((R+1:ℕ):ℝ)*primeTail P + ε := by
  classical
  let δ : ℝ := ε/(2*(R+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨P',hP'⟩ := Metric.tendsto_atTop.mp primeTail_vanish δ hδ
  have ht := hP' P' le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (primeTail_nonneg P')] at ht
  have htail : ((R+1:ℕ):ℝ)*primeTail P' ≤ ε/2 := by
    push_cast
    have he : (R+1:ℝ)*δ = ε/2 := by dsimp [δ]; field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left ht.le (by positivity)
  let Q : Finset ℕ := (range (P'+1)).filter fun q=>q.Prime ∧ P<q ∧ q∉S
  let F (X : ℕ) : ℝ := ∑ k∈range (R+1),∑ q∈Q,freq X (fun m=>event S L r m ∧ m ≡ k [MOD q^2])
  have hf : ∀ X, freq X (initialBad S L r P R) ≤ F X + ((R+1:ℕ):ℝ)*primeTail P' := by
    intro X
    apply (freq_mono X (Q := fun m=>∃ k∈range (R+1),
        (∃ q∈Q,event S L r m ∧ m ≡ k [MOD q^2]) ∨ largeSquare P' k m) (by
      intro m hm hmX h
      obtain ⟨hE,k,hk,hkm,q,hqp,hpq,hnot,hd⟩ := h
      refine ⟨k,hk,?_⟩
      by_cases hq : q≤P'
      · left
        refine ⟨q,?_,hE,(Nat.modEq_of_dvd' hkm.le hd).symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hqp,hpq,hnot⟩
      · exact Or.inr ⟨hkm,q,hqp,by omega,hd⟩)).trans
    apply (freq_union_fin _ _ _).trans
    unfold F
    rw [← show (∑ k∈range (R+1),primeTail P')=((R+1:ℕ):ℝ)*primeTail P' by simp [nsmul_eq_mul],
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    exact (freq_union _ _ _).trans (_root_.add_le_add (freq_union_fin _ _ _) (largeSquare_bound _ _ _))
  have hF : Tendsto F atTop (𝓝 (∑ k∈range (R+1),∑ q∈Q,eventMass S L/(q:ℝ)^2)) := by
    apply tendsto_finset_sum
    intro k hk
    apply tendsto_finset_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact append_event_density hq'.1 hq'.2.2 hp L r 2 k
  have hlim : (∑ k∈range (R+1),∑ q∈Q,eventMass S L/(q:ℝ)^2) ≤
      eventMass S L * ((R+1:ℕ):ℝ)*primeTail P := by
    simp_rw [div_eq_mul_inv,← inv_pow,← Finset.mul_sum]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    have hs := primeTail_sums Q P (fun q hq=>(Finset.mem_filter.mp hq).2.2.1)
    have hE := eventMass_pos S L hp
    push_cast
    calc
      _ = (eventMass S L*(R+1:ℝ))*(∑ q∈Q,(q:ℝ)⁻¹^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hF (ε/2) (by positivity)
  apply eventually_atTop.mpr
  refine ⟨N,fun X hX => ?_⟩
  have hh := hN X hX
  rw [Real.dist_eq] at hh
  have hh' := (abs_lt.mp hh).2
  linarith [hf X,htail,hlim,hh']

#print axioms initialBad_event_upper
end ErdosShift
