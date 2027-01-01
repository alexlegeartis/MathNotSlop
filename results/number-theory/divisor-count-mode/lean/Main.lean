import Oscillation
import Constants

noncomputable section
open Filter Real
open scoped Topology
namespace DivisorMode

-- Both actual residual Dirichlet coefficient families, on arbitrary disks.
theorem weight_all_disks (R:ℕ) :
    ∃ K:ℝ,0≤K ∧ ∀ z:ℂ,‖z‖≤(R:ℝ)→
      Summable (weight localA z) ∧ (∑' n,weight localA z n)≤K ∧
      Summable (weight localF z) ∧ (∑' n,weight localF z n)≤K :=by
  obtain ⟨K1,hK1,H1⟩:=weight_sum_radius R localA localA_zero localA_one (fun _ hz e=>localRadius hz e)
  obtain ⟨K2,hK2,H2⟩:=weight_sum_radius R localF localF_zero localF_one (fun _ hz e=>localF_radius hz e)
  exact ⟨K1+K2,by positivity,fun z hz=>⟨(H1 z hz).1,(H1 z hz).2.trans (by linarith),(H2 z hz).1,(H2 z hz).2.trans (by linarith)⟩⟩

-- Main statement for all actual divisor-count maximizers, with no choice
-- of tie convention or hypothesis on the maximizing value.
theorem original_question (sd:SelbergPrior) (st:StirlingPrior)
    (sq:SquarefreePrior) (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior):
    1/2<C ∧ C≤1 ∧ F 1=(C:ℂ) ∧
    (∃ K:ℝ,0<K ∧ ∀ᶠ x:ℕ in atTop,
      (∀ d,Mode x d→powTwo d ∧ lam x+c-1-K/lam x≤(val d:ℝ) ∧ (val d:ℝ)≤lam x+c+K/lam x) ∧
      (∀ d,Mode x d→(∀ m:ℤ,K/lam x< |lam x+c-(m:ℝ)|)→val d=⌊lam x+c⌋₊) ∧
      (∀ d e,Mode x d→Mode x e→val d≤val e+1 ∧ val e≤val d+1)) ∧
    Tendsto (fun x:ℕ=>scale x*(maxFreq x:ℝ)) atTop (𝓝 C) :=by
  have ha:=A_entire ns np bin
  have hf:=F_entire ns np bin
  exact ⟨C_gt_half sd sq,C_le_one sd,F_one_real sd,mode_rounding sd st sq ha hf,maximum_frequency sd st sq ha hf⟩

-- All interior fractional parts and no constant normalization limit, for
-- every possible selection of modal values; includes logarithmic scale.
theorem oscillation_answer (sd:SelbergPrior) (st:StirlingPrior)
    (sq:SquarefreePrior) (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior):
    (∀ α:ℝ,0<α→α<1→∃ seq:ℕ→ℕ,Tendsto seq atTop atTop ∧
      (∀ᶠ m:ℕ in atTop,∀ d,Mode (seq m) d→powTwo d ∧ val d=m) ∧
      ∀ M:ℕ→ℕ,(∀ x,Mode x (M x))→Tendsto (fun m=>modalRatio M (seq m)) atTop (𝓝 (Real.exp ((c-α)*Real.log 2)))) ∧
    (∀ M:ℕ→ℕ,(∀ x,Mode x (M x))→
      (¬∃ L:ℝ,Tendsto (modalRatio M) atTop (𝓝 L)) ∧
      ∃ B:ℝ,0≤B ∧ ∀ᶠ x:ℕ in atTop,|Real.log (M x:ℝ)-Real.log 2*lam x|≤B):=by
  have ha:=A_entire ns np bin; have hf:=F_entire ns np bin
  exact ⟨fun _ h1 h2=>modal_subsequence sd st sq ha hf h1 h2,fun _ h=>⟨no_modal_constant_limit sd st sq ha hf h,modal_log_order sd st sq ha hf h⟩⟩

-- Explicit product and absolutely convergent constant series, with the
-- conventional Euler constant specified as a limit of harmonic sums.
theorem explicit_constants (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior) (gp:GammaEulerPrior):
    (∀ z:ℂ,F z=(∏' p:Nat.Primes,displayLocal p z)/Complex.Gamma z) ∧
    Summable (fun p:Nat.Primes=>|localLog p|) ∧
    c=gamma+∑' p:Nat.Primes,localLog p ∧ deriv F 1/F 1=(c:ℂ) :=by
  obtain ⟨hs,hc⟩:=constant_series ns np bin gp
  exact ⟨F_display,hs,hc,c_complex ns np bin gp⟩

#print axioms original_question
#print axioms oscillation_answer
#print axioms explicit_constants
#print axioms mode_exists
#print axioms weight_sum_radius
#print axioms weight_all_disks
#print axioms central_expansion
#print axioms transfer_expansion
#print axioms locate_modes
#print axioms all_modes_power
#print axioms modal_subsequence
#print axioms constant_series
end DivisorMode
