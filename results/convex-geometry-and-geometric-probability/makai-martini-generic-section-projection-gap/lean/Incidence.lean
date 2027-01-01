import Smooth
import Geo
open scoped BigOperators
open Set
namespace MM
noncomputable section
/-- Generic low-dimensional parametric avoidance: regular-level theorem and
    nullity of lower-dimensional C¹ images (Guillemin–Pollack, §1.4 and §2.3).
    The parameter set may be arbitrary; full row rank is needed only there. -/
def RegularAvoidance : Prop :=
  ∀ (I P : Type) [Fintype I] [Fintype P] (m : ℕ),
    Fintype.card P < m →
    ∀ (A : I → (P → ℝ) → V m) (b : (P → ℝ) → V m),
      (∀ i, ContDiff ℝ 1 (A i)) → ContDiff ℝ 1 b →
      ∀ S : Set (P → ℝ),
      (∀ p ∈ S, ∀ y : V m, ∃ c : I → ℝ, (∑ i, c i • A i p) = y) →
      ∀ r : ℝ, 0 < r → ∃ c : I → ℝ, ‖c‖ < r ∧
        ∀ p ∈ S, b p + ∑ i, c i • A i p ≠ 0
/-- Generic small smooth-support perturbations in a finite family; classical
    smooth positively curved approximation and support-function realization. -/
def SmoothSupportFamily : Prop :=
  ∀ (d : ℕ) (I : Type) [Fintype I] (K : HC d), 2 ≤ d → Body K →
    ∀ ε : ℝ, 0 < ε →
    ∀ (h : I → V d → ℝ) (g : I → V d → V d),
      (∀ i, ContDiff ℝ 2 (h i)) → (∀ i, ContDiff ℝ 1 (g i)) →
      (∀ i u v, HasDerivAt (fun t : ℝ => h i (u+t • v)) (dot (g i u) v) 0) →
      (∀ i u, h i (-u) = h i u) →
      ∃ (X₀ : V d → V d) (r : ℝ), ContDiff ℝ 1 X₀ ∧ 0 < r ∧
        ∀ c : I → ℝ, ‖c‖ < r →
          ∃ L : HC d, Body L ∧ dist L K < ε ∧
            (symmetric (K : Set (V d)) → symmetric (L : Set (V d))) ∧
            ∀ u, unit u → uniqueSupport (L : Set (V d)) u
              (X₀ u + ∑ i, c i • (h i u • u + (g i u - dot u (g i u) • u)))
def m (d : ℕ) : ℕ := 3*d+2
abbrev ParIndex (d : ℕ) := (Fin 3 × Fin d) ⊕ Unit
abbrev Par (d : ℕ) := ParIndex d → ℝ
def vec {d} (p : Par d) (j : Fin 3) : V d := fun i => p (Sum.inl (j,i))
def off {d} (p : Par d) : ℝ := p (Sum.inr ())
def pack {d} (v w η : V d) (b : ℝ) : Par d :=
  Sum.elim (fun q => (![v,w,η] : Fin 3 → V d) q.1 q.2) (fun _ => b)
lemma pack_vec0 {d} (v w η : V d) (b : ℝ) : vec (pack v w η b) 0 = v := rfl
lemma pack_vec1 {d} (v w η : V d) (b : ℝ) : vec (pack v w η b) 1 = w := rfl
lemma pack_vec2 {d} (v w η : V d) (b : ℝ) : vec (pack v w η b) 2 = η := rfl
lemma pack_off {d} (v w η : V d) (b : ℝ) : off (pack v w η b) = b := rfl
def goodPar {d} (p : Par d) : Prop :=
  orthoPair (vec p 0) (vec p 1) ∧ unit (vec p 2)
def samp {d} (p : Par d) (i : Fin (m d)) : V d := sample (vec p 0) (vec p 1) i
abbrev CI d := Ind d (4*m d+1)
def field {d} (e : CI d) (p : Par d) : V (m d) :=
  fun i => dot (vec p 2) (displacement (basis e) (samp p i))
def intercept {d} (X : V d → V d) (p : Par d) : V (m d) :=
  fun i => dot (vec p 2) (X (samp p i)) - off p
lemma smooth_vec {d} (j : Fin 3) : ContDiff ℝ 1 (fun p : Par d => vec p j) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_apply ℝ ℝ _
lemma smooth_off {d} : ContDiff ℝ 1 (@off d) := contDiff_apply ℝ ℝ _
lemma smooth_samp {d} (i : Fin (m d)) : ContDiff ℝ 1 (fun p : Par d => samp p i) := by
  unfold samp sample
  have h₀ := @smooth_vec d 0
  have h₁ := @smooth_vec d 1
  fun_prop
lemma smooth_field {d} (e : CI d) : ContDiff ℝ 1 (field e) := by
  apply contDiff_pi.mpr
  intro i
  exact ((@smooth_dot d).of_le le_top).comp
    ((smooth_vec (d:=d) 2).prodMk (((smooth_disp (basis e)).of_le le_top).comp (smooth_samp i)))
lemma smooth_intercept {d} {X : V d → V d} (h : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (intercept X) := by
  apply contDiff_pi.mpr
  intro i
  exact (((@smooth_dot d).of_le le_top).comp
    ((smooth_vec (d:=d) 2).prodMk (h.comp (smooth_samp i)))).sub smooth_off
lemma fields_onto {d} {p : Par d} (hp : goodPar p) (y : V (m d)) :
    ∃ c : CI d → ℝ, (∑ e, c e • field e p) = y := by
  obtain ⟨c,hc⟩ := even_interpolate hp.1 (fun i => y i • vec p 2)
  refine ⟨c,?_⟩
  ext i
  have hi := congrArg (dot (vec p 2)) (hc i)
  change dot (vec p 2) (displacement (poly c) (samp p i)) =
    dot (vec p 2) (y i • vec p 2) at hi
  rw [disp_coeff,dot_sum_right,dot_smul_right] at hi
  have hu : dot (vec p 2) (vec p 2) = 1 := hp.2
  rw [hu,mul_one] at hi
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,field]
  simpa only [dot_smul_right] using hi
lemma avoid {d} (Sard : RegularAvoidance) {X : V d → V d} (hX : ContDiff ℝ 1 X)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : CI d → ℝ, ‖c‖ < r ∧ ∀ p, goodPar p →
      intercept X p + ∑ e, c e • field e p ≠ 0 := by
  have hdim : Fintype.card (ParIndex d) < m d := by
    simp [Fintype.card_sum,Fintype.card_prod,m]
  exact Sard (CI d) (ParIndex d) (m d) hdim field (intercept X)
    smooth_field (smooth_intercept hX) {p | goodPar p} (fun p hp => fields_onto hp) r hr
lemma density_no_bad {d} (support : SmoothSupportFamily) (Sard : RegularAvoidance)
    (hd : 3 ≤ d) {K : HC d} (hK : Body K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : HC d, Body L ∧ dist L K < ε ∧
      (symmetric (K : Set (V d)) → symmetric (L : Set (V d))) ∧
      ∀ k ≥ 2, ¬ Bad (k:=k) (L : Set (V d)) := by
  obtain ⟨X,r,hX,hr,hfamily⟩ := support d (CI d) K (by omega) hK ε hε
    (fun e => symval (basis e)) (fun e => symgrad (basis e))
    (fun e => (smooth_symval (basis e)).of_le le_top)
    (fun e => (smooth_symgrad (basis e)).of_le le_top)
    (fun e => grad_symval (basis e)) (fun e u => by simp [symval,add_comm])
  obtain ⟨c,hc,havoid⟩ := avoid Sard hX hr
  obtain ⟨L,hL,hnear,hsym,hunique⟩ := hfamily c hc
  refine ⟨L,hL,hnear,hsym,?_⟩
  intro k hk hbad
  obtain ⟨f,η,b,hf,hη,he⟩ := hbad
  let i₀ : Fin k := ⟨0,by omega⟩
  let i₁ : Fin k := ⟨1,by omega⟩
  let p := pack (f i₀) (f i₁) η b
  have hpair : orthoPair (f i₀) (f i₁) := frame_pair hf (by intro hh; have := congrArg Fin.val hh; contradiction)
  have hgp : goodPar p := by
    simpa [p,goodPar,pack_vec0,pack_vec1,pack_vec2] using And.intro hpair hη
  apply havoid p hgp
  ext i
  have hu := sample_unit hpair i
  have hs := hunique (sample (f i₀) (f i₁) i) hu
  have hg : dot η (X (sample (f i₀) (f i₁) i) +
      ∑ e, c e • displacement (basis e) (sample (f i₀) (f i₁) i)) = b :=
    support_in_cut (a:=aa i) (c:=bb i) (i:=i₀) (j:=i₁) hs he
  simp only [dot_add_right,dot_sum_right,dot_smul_right] at hg
  change intercept X p i + (∑ e, c e • field e p) i = 0
  simp only [intercept,field,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,samp,p,
    pack_vec0,pack_vec1,pack_vec2,pack_off]
  linarith
end
end MM
