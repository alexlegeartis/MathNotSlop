import Repeated
import ZeroGap

namespace SB
open Finset
open scoped BigOperators

/-- Precisely Ward's prime-divisor theorem for nondegenerate binary
    integral recurrences, in the equivalent parameter form.
    Q≠0, discriminant≠0 and nonzero Hankel determinant mean that both
    distinct nonzero roots appear. The four coefficient cases are exactly
    those where their ratio is a root of unity (Ward 1954 p.613,
    Somer–Carlip 2004 Thm 3.5). If all prime divisors lie among divisors
    of a fixed nonzero integer M, the nondegenerate case is impossible.
    No binomid hypothesis appears in this established arithmetic input. -/
def WardInput : Prop :=
  ∀ (P Q:ℤ) (F:Seq), Rec P Q F → Q≠0 → P^2≠4*Q → Hankel F≠0 →
    Nonzero F → ∀ M:ℤ,M≠0 → PrimeSupport F M → TorsionCoeffs P Q

/-- The normalized Lucas all-level theorem, Shapiro (2023), Thm 15
    and Lemma 16, restricted to nonzero terms as required by the definition. -/
def LucasInput : Prop :=
  ∀ (P Q:ℤ) (U:Seq), Rec P Q U → U 0=0 → U 1=1 →
    Nonzero (pos U) → AllLevel (pos U)

def lucas (P Q:ℤ) : Seq
  | 0 => 0
  | 1 => 1
  | n+2 => P*lucas P Q (n+1)-Q*lucas P Q n

lemma lucas_rec (P Q:ℤ) : Rec P Q (lucas P Q) := fun _=>rfl

lemma lucas_alllevel (L:LucasInput) {P Q:ℤ} {F:Seq} (rec:Rec P Q F)
    (hf:Nonzero (pos F)) (h0:F 0=0) : AllLevel (pos F) := by
  let U:=lucas P Q
  have H : F=(fun n=>F 1*U n) := by
    apply rec_unique_forward (P:=P) (Q:=Q) rec
    · exact rec_shift_scale (lucas_rec P Q) 0 (F 1)
    · simp [U,lucas,h0]
    · simp [U,lucas]
  have h1:F 1≠0:=hf 0
  have hU:Nonzero (pos U) := by
    intro n hn
    have Hn := congrFun H (n+1)
    change F (n+1)=F 1*U (n+1) at Hn
    change U (n+1)=0 at hn
    exact hf n (by change F (n+1)=0; rw [Hn,hn,mul_zero])
  have Hb:= L P Q U (lucas_rec P Q) rfl rfl hU
  have Hp : pos F=(fun n=>F 1*pos U n) := by funext n; exact congrFun H (n+1)
  rw [Hp]
  exact (alllevel_scale (pos U) hU _ h1).mpr Hb

lemma finite_prime_support {P Q:ℤ} {F:Seq} (rec:Rec P Q F) (bin:Binomid (pos F)) :
    PrimeSupport F (Q*F 0) := by
  intro p hp n hn
  by_contra hn'
  have hq : ¬(p:ℤ)∣Q := fun h=>hn' (dvd_mul_of_dvd_left h _)
  have h0 : ¬(p:ℤ)∣F 0 := fun h=>hn' (dvd_mul_of_dvd_right h _)
  exact prime_obstruction rec bin hp hq h0 n hn

def InitBinClass (P Q:ℤ) (F:Seq) : Prop :=
  Q=0 ∨ F 0=0 ∨ Geometric (pos F) ∨ ∃ r C,TorsionCase P Q r C ∧ FiniteBlock (pos F) r
def InitLevelClass (P Q:ℤ) (F:Seq) : Prop :=
  Q=0 ∨ F 0=0 ∨ Geometric (pos F) ∨ ∃ r C,TorsionCase P Q r C ∧ FiniteRect (pos F) r

/-- Complete classification for the strengthened initialization convention
    where the recurrence holds also at n=0 of the source. -/
theorem initialized_binomid (W:WardInput) (L:LucasInput) {P Q:ℤ} {F:Seq}
    (R:Rec P Q F) (hf:Nonzero (pos F)) : Binomid (pos F) ↔ InitBinClass P Q F := by
  constructor
  · intro hb
    by_cases hQ:Q=0
    · exact Or.inl hQ
    by_cases h0:F 0=0
    · exact Or.inr (Or.inl h0)
    by_cases hdet:Hankel F=0
    · exact Or.inr (Or.inr (Or.inl (geometric_of_hankel_zero R hf hb hdet)))
    have supp := finite_prime_support R hb
    by_cases hdisc:P^2=4*Q
    · exact Or.inr (Or.inr (Or.inl (repeated_geometric R hQ h0 (mul_ne_zero hQ h0) hdisc supp)))
    have hF:Nonzero F := by intro n; cases n with | zero=>exact h0 | succ n=>exact hf n
    have ht:=W P Q F R hQ hdisc hdet hF (Q*F 0) (mul_ne_zero hQ h0) supp
    obtain ⟨r,C,hc⟩:=torsion_case_exists hQ ht
    exact Or.inr (Or.inr (Or.inr ⟨r,C,hc,(finite_block_iff (torsion_r hc).1 hf (torsion_drift (rec_pos R) hc)).mp hb⟩))
  · intro h
    rcases h with h|h|h|⟨r,C,hc,ht⟩
    · exact (geometric_alllevel hf (qzero_pos_geometric (h ▸ R))).1
    · exact (lucas_alllevel L R hf h).1
    · exact (geometric_alllevel hf h).1
    · exact (finite_block_iff (torsion_r hc).1 hf (torsion_drift (rec_pos R) hc)).mpr ht

theorem initialized_alllevel (W:WardInput) (L:LucasInput) {P Q:ℤ} {F:Seq}
    (R:Rec P Q F) (hf:Nonzero (pos F)) : AllLevel (pos F) ↔ InitLevelClass P Q F := by
  constructor
  · intro h
    rcases (initialized_binomid W L R hf).mp h.1 with hq|hz|hg|⟨r,C,hc,ht⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl hg))
    · exact Or.inr (Or.inr (Or.inr ⟨r,C,hc,(alllevel_finite_iff (torsion_r hc).1 hf
       (torsion_drift (rec_pos R) hc)).mp h⟩))
  · intro h
    rcases h with hq|hz|hg|⟨r,C,hc,ht⟩
    · exact geometric_alllevel hf (qzero_pos_geometric (hq ▸ R))
    · exact lucas_alllevel L R hf hz
    · exact geometric_alllevel hf hg
    · exact (alllevel_finite_iff (torsion_r hc).1 hf (torsion_drift (rec_pos R) hc)).mpr ht

/-- The literal printed recurrence (3) on f(1),f(2),... (internal f 0,f 1,...).
    For Q≠0, Pf(1)=f(2) is precisely the vanishing rational backward term.
    For Q=0, one first-term divisibility comparison is necessary. -/
def LiteralBinClass (P Q:ℤ) (f:Seq) : Prop :=
  if Q=0 then f 0∣f 1 else
    P*f 0=f 1 ∨ Geometric f ∨ ∃ r C,TorsionCase P Q r C ∧ FiniteBlock f r
def LiteralLevelClass (P Q:ℤ) (f:Seq) : Prop :=
  if Q=0 then f 0∣f 1 else
    P*f 0=f 1 ∨ Geometric f ∨ ∃ r C,TorsionCase P Q r C ∧ FiniteRect f r

/-- Complete exact answer to Shapiro (2023), OQ29(1), literal n≥1
    convention, including the formerly omitted Q=0 endpoint. -/
theorem literal_binomid (W:WardInput) (L:LucasInput) {P Q:ℤ} {f:Seq}
    (R:Rec P Q f) (hf:Nonzero f) : Binomid f ↔ LiteralBinClass P Q f := by
  by_cases hQ:Q=0
  · subst Q
    simpa [LiteralBinClass] using qzero_binomid R
  · have hF:Nonzero (pos (extend P Q f)) := by rw [extend_pos]; exact fun n=>mul_ne_zero hQ (hf n)
    have H := initialized_binomid W L (extend_rec R) hF
    rw [extend_pos,binomid_scale f Q hQ] at H
    unfold InitBinClass at H
    rw [extend_pos,extend_zero] at H
    simp_rw [geo_scale_iff f hQ,finite_block_scale_iff f _ hQ,sub_eq_zero] at H
    simpa [LiteralBinClass,hQ] using H

theorem literal_alllevel (W:WardInput) (L:LucasInput) {P Q:ℤ} {f:Seq}
    (R:Rec P Q f) (hf:Nonzero f) : AllLevel f ↔ LiteralLevelClass P Q f := by
  by_cases hQ:Q=0
  · subst Q
    simpa [LiteralLevelClass] using qzero_alllevel R hf
  · have hF:Nonzero (pos (extend P Q f)) := by rw [extend_pos]; exact fun n=>mul_ne_zero hQ (hf n)
    have H := initialized_alllevel W L (extend_rec R) hF
    rw [extend_pos,alllevel_scale f hf Q hQ] at H
    unfold InitLevelClass at H
    rw [extend_pos,extend_zero] at H
    simp_rw [geo_scale_iff f hQ,finite_rect_scale_iff f _ hQ,sub_eq_zero] at H
    simpa [LiteralLevelClass,hQ] using H

end SB
