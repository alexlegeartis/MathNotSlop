import Transfer
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

namespace ZE
open Set Matrix
open scoped BigOperators ComplexOrder

abbrev Mat (W:ℕ):=Matrix (Fin W) (Fin W) ℂ

structure Density (W:ℕ) where
  A:Mat W
  psd:A.PosSemidef
  trace_one:A.trace=1

noncomputable def eig {W:ℕ} (p:Density W) : Prob W where
  val:=p.psd.isHermitian.eigenvalues
  nonneg:=p.psd.eigenvalues_nonneg
  sum_one:=by
    have H:=p.psd.isHermitian.trace_eq_sum_eigenvalues
    rw [p.trace_one] at H
    have J:=congrArg Complex.re H
    simpa using J.symm

/-- For a Hermitian difference the trace norm is the sum of absolute
    eigenvalues (its singular values), so half this is trace distance. -/
noncomputable def traceDist {W:ℕ} (p q:Density W):ℝ :=
  (∑ i,|(p.psd.isHermitian.sub q.psd.isHermitian).eigenvalues i|)/2

/-- Li–Mathias 1999, Theorem 1.1 and (1.2) with k=n, the classical
    Lidskii–Mirsky–Wielandt bound for arbitrary Hermitian matrices.
    Mathlib's ordered eigenvalues₀ are indexed via the same fixed
    reindexing in eigenvalues for every matrix of that dimension. -/
def LMWInput : Prop:=
  ∀ (W:ℕ) (A B:Mat W) (hA:A.IsHermitian) (hB:B.IsHermitian),
    (∑ i,|hA.eigenvalues i-hB.eigenvalues i|)≤∑ i,|(hA.sub hB).eigenvalues i|

lemma spectral_contract (I:LMWInput) {W:ℕ} (p q:Density W) :
    tv (eig p) (eig q)≤traceDist p q:=by
  unfold tv traceDist eig
  exact div_le_div_of_nonneg_right (I W p.A q.A p.psd.isHermitian q.psd.isHermitian) (by norm_num)

/-- A diagonal matrix with real diagonal has precisely the corresponding
    eigenvalue multiset. The proof uses the actual characteristic
    polynomial roots with multiplicity. -/
lemma sum_diagonal_eigenvalues {W:ℕ} (v:Fin W→ℝ) (f:ℝ→ℝ)
    (hA:(Matrix.diagonal (fun i=> (v i:ℂ))).IsHermitian) :
    (∑ i,f (hA.eigenvalues i))=∑ i,f (v i):=by
  have E:(Matrix.diagonal (fun i=> (v i:ℂ))).charpoly.roots
      = Multiset.map (fun i:Fin W=>(v i:ℂ)) Finset.univ.val:=by
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have H:=hA.roots_charpoly_eq_eigenvalues
  rw [E] at H
  have J:=congrArg (fun s:Multiset ℂ=>(s.map (fun z=>f z.re)).sum) H
  simpa [Multiset.map_map,Function.comp_def,Finset.sum] using J.symm

noncomputable def diag {W:ℕ} (p:Prob W):Density W where
  A:=Matrix.diagonal (fun i=>(p i:ℂ))
  psd:=Matrix.PosSemidef.diagonal (fun i=>by change (0:ℂ)≤(p i:ℂ);exact_mod_cast p.nonneg i)
  trace_one:=by
    rw [Matrix.trace_diagonal]
    exact_mod_cast p.sum_one

lemma diag_power {W:ℕ} (p:Prob W) (α:ℝ) : power α (eig (diag p))=power α p:=by
  unfold power eig
  exact sum_diagonal_eigenvalues (fun i=>p i) (fun x=>x^α) (diag p).psd.isHermitian

lemma sum_eigs_congr {W:ℕ} {A B:Mat W} (E:A=B) (hA:A.IsHermitian) (hB:B.IsHermitian) (f:ℝ→ℝ) :
    (∑ i,f (hA.eigenvalues i))=∑ i,f (hB.eigenvalues i):=by
  subst B
  rfl

lemma diag_dist {W:ℕ} (p q:Prob W) : traceDist (diag p) (diag q)=tv p q:=by
  have E:(diag p).A-(diag q).A=Matrix.diagonal (fun i=>((p i-q i:ℝ):ℂ)) :=by
    ext i j
    by_cases h:i=j <;> simp [diag,Matrix.diagonal_apply,h]
  unfold traceDist tv
  congr 1
  let hA: (Matrix.diagonal (fun i=>((p i-q i:ℝ):ℂ))).IsHermitian:=
    E ▸ ((diag p).psd.isHermitian.sub (diag q).psd.isHermitian)
  have H:=sum_diagonal_eigenvalues (fun i=>p i-q i) abs hA
  exact (sum_eigs_congr E ((diag p).psd.isHermitian.sub (diag q).psd.isHermitian) hA abs).trans H

theorem quantum_values (I:LMWInput) (G:GroupLog) (α t:ℝ) :
    Qvalues @eig @traceDist G α t=values G α t:=by
  apply spectral_values @eig @traceDist G α t (spectral_contract I)
  intro W p q
  exact ⟨diag p,diag q,(diag_dist p q).le,diag_power p,diag_power q⟩

theorem quantum_stability (I:LMWInput) (G:GroupLog) (α:ℝ) :
    (∀ ε:ℝ,0<ε → ∃ δ:ℝ,0<δ ∧ ∀ W:ℕ,2≤W → ∀ p q:Density W,
      traceDist p q≤δ → chg G α (eig p) (eig q)<ε) ↔ Stable G α:=
  spectral_stable @eig @traceDist G α (quantum_values I G α)

theorem quantum_modulus (I:LMWInput) (G:GroupLog) (α t:ℝ) :
    sSup (Qvalues @eig @traceDist G α t)=omega G α t:=by rw [quantum_values I];rfl

end ZE
