import Faithful
import CFC
noncomputable section
open scoped ENNReal Topology lp ContinuousFunctionalCalculus
open Filter Set
namespace Barnes

universe u

-- Exact Gelfand formula, Mathlib.Analysis.Normed.Algebra.GelfandFormula,
-- spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius. The source
-- module is not present in the protected cache. This is a general prior,
-- not the special closed-intertwining obstruction.
def GelfandPrior : Prop :=
  ∀ (A:Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a:A),
    Tendsto (fun n:ℕ=>ENNReal.ofReal (‖a^n‖ ^ (1/(n:ℝ)))) atTop (𝓝 (spectralRadius ℂ a))

lemma spectral_decay {A:Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (h:GelfandPrior.{u}) {a:A} (ha:spectralRadius ℂ a=0):PowerDecay a:=by
  intro s hs
  have H:=h A a
  rw [ha] at H
  have hpos:0<ENNReal.ofReal s:=ENNReal.ofReal_pos.mpr hs
  filter_upwards [H.eventually (eventually_lt_nhds hpos),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hh: ‖a^n‖^(1/(n:ℝ))≤s:=(ENNReal.ofReal_lt_ofReal_iff hs).mp hn |>.le
  have hpow:=Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hh (Nat.cast_nonneg n)
  rw [←Real.rpow_mul (norm_nonneg _),show 1/(n:ℝ)*(n:ℝ)=1 by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn0.ne'],Real.rpow_one,Real.rpow_natCast] at hpow
  exact hpow

-- Read's bounded quasinilpotent operator on complex ℓ¹. Separability
-- of ℓ¹ is recorded separately as a known elementary fact.
def ReadSource : Prop := ∃ T:Op L1,T≠0∧Irreducible T∧spectralRadius ℂ T=0
def L1Separable : Prop := TopologicalSpace.SeparableSpace L1

instance : Nontrivial L1 := by
  refine ⟨⟨lp.single 1 0 1,0,?_⟩⟩
  intro h; have h0:=congrArg (fun x:L1=>x 0) h
  simp at h0

lemma readPrior_of_sources (h:ReadSource) (hsep:L1Separable) (hg:GelfandPrior.{0}):ReadPrior:=by
  obtain ⟨T,hn,hi,hs⟩:=h
  exact ⟨hsep,T,hn,hi,spectral_decay hg hs⟩

-- The closed-intertwining lemma in its original spectral-radius form.
theorem closed_quasinilpotent_intertwining {X:Type u} {H:Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint]
    (hg:GelfandPrior.{u}) (G:DenseGraph X H) {T:Op X} {S:Op H}
    (hT:spectralRadius ℂ T=0) (hS:IsSelfAdjoint S) (h:G.intertwines T S):T=0∧S=0:=
  closed_intertwining_obstruction G (spectral_decay hg hT) hS h

lemma generator_spectrum (w:Wiener):spectrum ℂ (generator w)={z:ℂ|‖z‖≤1}:=by
  ext z; constructor
  · intro h
    exact (spectrum.norm_le_norm_of_mem h).trans_eq (gen_norm w)
  · intro hz
    have H:=AlgHom.apply_mem_spectrum (evalAlg w z hz) (generator w)
    rwa [evalAlg_gen] at H

lemma nonsymmetric_wiener (w:Wiener):
    ∃ f:w.A,IsSelfAdjoint f ∧ ∃ x∈spectrum ℂ f,Complex.im x≠0:=by
  refine ⟨generator w,gen_star w,Complex.I,?_,by norm_num⟩
  rw [generator_spectrum]; change ‖Complex.I‖≤1; simp

-- Non-symmetry in the standard Banach-* definition, without invoking
-- the equivalence of symmetric and Hermitian algebras.
lemma nonpositive_star_mul_spectrum (w:Wiener):
    ∃ f:w.A,(-1:ℂ)∈spectrum ℂ (star f*f):=by
  refine ⟨generator w,?_⟩
  let ev:=evalAlg w Complex.I (by simp)
  have hh:=AlgHom.apply_mem_spectrum ev (star (generator w)*generator w)
  rw [gen_star,map_mul] at hh
  have he:ev (generator w)=Complex.I:=evalAlg_gen w _ _
  rw [he,Complex.I_mul_I] at hh
  rw [gen_star]; exact hh

end Barnes
