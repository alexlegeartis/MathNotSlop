import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators

variable {X : Type*}

-- Uniform boundedness for small positive perturbations.
def NB (F : ℝ → X → ℝ) : Prop :=
  ∃ M : ℝ, 0≤M ∧ ∃ δ : ℝ, 0<δ ∧ ∀ e : ℝ, 0<e → e<δ → ∀ x, |F e x|≤M

def liftF (f : X → ℝ) : ℝ → X → ℝ := fun _ => f
def con (a : ℝ) : ℝ → X → ℝ := fun _ _ => a
def evar : ℝ → X → ℝ := fun e _ => e

theorem NB.const (a : ℝ) : NB (con a : ℝ → X → ℝ) :=
  ⟨|a|,abs_nonneg _,1,by norm_num,fun _ _ _ _ => le_rfl⟩
theorem NB.eps : NB (evar : ℝ → X → ℝ) :=
  ⟨1,by norm_num,1,by norm_num,fun _ he hδ _ => by simpa [evar,abs_of_pos he] using hδ.le⟩
theorem NB.lift {f : X→ℝ} {M : ℝ} (hM : 0≤M) (h : ∀ x, |f x|≤M) : NB (liftF f) :=
  ⟨M,hM,1,by norm_num,fun _ _ _ x => h x⟩

theorem NB.add {F G : ℝ→X→ℝ} (hF : NB F) (hG : NB G) : NB (F+G) := by
  obtain ⟨M,hM,δ,hδ,h⟩:=hF; obtain ⟨N,hN,η,hη,h'⟩:=hG
  refine ⟨M+N,add_nonneg hM hN,min δ η,lt_min hδ hη,?_⟩
  intro e he hes x
  exact (abs_add_le _ _).trans (add_le_add (h e he (lt_min_iff.mp hes).1 x) (h' e he (lt_min_iff.mp hes).2 x))

theorem NB.mul {F G : ℝ→X→ℝ} (hF : NB F) (hG : NB G) : NB (F*G) := by
  obtain ⟨M,hM,δ,hδ,h⟩:=hF; obtain ⟨N,hN,η,hη,h'⟩:=hG
  refine ⟨M*N,mul_nonneg hM hN,min δ η,lt_min hδ hη,?_⟩
  intro e he hes x
  change |F e x * G e x|≤M*N
  rw [abs_mul]
  exact mul_le_mul (h e he (lt_min_iff.mp hes).1 x) (h' e he (lt_min_iff.mp hes).2 x) (abs_nonneg _) hM

theorem NB.neg {F : ℝ→X→ℝ} (hF : NB F) : NB (-F) := by
  obtain ⟨M,hM,δ,hδ,h⟩:=hF
  exact ⟨M,hM,δ,hδ,fun e he hd x => by simpa using h e he hd x⟩
theorem NB.sub {F G : ℝ→X→ℝ} (hF : NB F) (hG : NB G) : NB (F-G) := by simpa [sub_eq_add_neg] using hF.add hG.neg
theorem NB.pow {F : ℝ→X→ℝ} (hF : NB F) (k : ℕ) : NB (F^k) := by
  induction k with
  | zero => exact NB.const 1
  | succ k ih => rw [pow_succ]; exact ih.mul hF
theorem NB.congr {F G : ℝ→X→ℝ} (hF : NB F) (h : ∃ δ>0, ∀ e, 0<e → e<δ → ∀x,F e x=G e x) : NB G := by
  obtain ⟨M,hM,δ,hδ,hF⟩:=hF; obtain ⟨η,hη,hh⟩:=h
  refine ⟨M,hM,min δ η,lt_min hδ hη,?_⟩
  intro e he hl x
  rw [← hh e he (lt_min_iff.mp hl).2 x]
  exact hF e he (lt_min_iff.mp hl).1 x

-- Coefficients and exact cubic remainder are bounded uniformly in x.
structure Jet (F : ℝ→X→ℝ) (a b c : X→ℝ) : Prop where
  ba : NB (liftF a)
  bb : NB (liftF b)
  bc : NB (liftF c)
  rem : ∃ R : ℝ→X→ℝ, NB R ∧ ∃ δ>0, ∀ e, 0<e → e<δ → ∀ x,
    F e x = a x + e*b x + e^2*c x + e^3*R e x

theorem Jet.congr {F G : ℝ→X→ℝ} {a b c : X→ℝ} (h : Jet F a b c)
    (he : ∃ η>0, ∀ e, 0<e → e<η → ∀x,F e x=G e x) : Jet G a b c := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem;obtain ⟨η,hη,he⟩:=he
  refine ⟨h.ba,h.bb,h.bc,R,hR,min δ η,lt_min hδ hη,?_⟩
  intro e hpos hsmall x
  rw [←he e hpos (lt_min_iff.mp hsmall).2 x]
  exact hr e hpos (lt_min_iff.mp hsmall).1 x

theorem Jet.const (v : ℝ) : Jet (con v : ℝ→X→ℝ) (fun _ => v) 0 0 := by
  refine ⟨NB.const _,NB.const 0,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hδ x; simp [con]

theorem Jet.lift {f : X→ℝ} (hf : NB (liftF f)) : Jet (liftF f) f 0 0 := by
  refine ⟨hf,NB.const 0,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hδ x; simp [liftF]

theorem Jet.eps : Jet (evar : ℝ→X→ℝ) 0 1 0 := by
  refine ⟨NB.const 0,NB.const 1,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hδ x; simp [evar]

theorem Jet.add {F G : ℝ→X→ℝ} {a b c d f g : X→ℝ}
    (hF : Jet F a b c) (hG : Jet G d f g) : Jet (F+G) (a+d) (b+f) (c+g) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=hF.rem; obtain ⟨S,hS,η,hη,hs⟩:=hG.rem
  refine ⟨hF.ba.add hG.ba,hF.bb.add hG.bb,hF.bc.add hG.bc,R+S,hR.add hS,min δ η,lt_min hδ hη,?_⟩
  intro e he hsmall x
  simp only [Pi.add_apply]
  rw [hr e he (lt_min_iff.mp hsmall).1 x,hs e he (lt_min_iff.mp hsmall).2 x]
  ring

theorem Jet.neg {F : ℝ→X→ℝ} {a b c : X→ℝ} (h : Jet F a b c) : Jet (-F) (-a) (-b) (-c) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem
  refine ⟨h.ba.neg,h.bb.neg,h.bc.neg,-R,hR.neg,δ,hδ,?_⟩
  intro e he hsmall x; simp only [Pi.neg_apply]; rw [hr e he hsmall x]; ring

theorem Jet.sub {F G : ℝ→X→ℝ} {a b c d f g : X→ℝ}
    (hF : Jet F a b c) (hG : Jet G d f g) : Jet (F-G) (a-d) (b-f) (c-g) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem Jet.mul {F G : ℝ→X→ℝ} {a b c d f g : X→ℝ}
    (hF : Jet F a b c) (hG : Jet G d f g) :
    Jet (F*G) (a*d) (a*f+b*d) (a*g+b*f+c*d) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=hF.rem; obtain ⟨S,hS,η,hη,hs⟩:=hG.rem
  let T:= liftF a*S+liftF b*liftF g+liftF c*liftF f+R*liftF d+
    evar*(liftF b*S+liftF c*liftF g+R*liftF f)+evar^2*(liftF c*S+R*liftF g)+evar^3*R*S
  have hT : NB T :=
    (((((hF.ba.mul hS).add (hF.bb.mul hG.bc)).add (hF.bc.mul hG.bb)).add (hR.mul hG.ba)).add
      (NB.eps.mul (((hF.bb.mul hS).add (hF.bc.mul hG.bc)).add (hR.mul hG.bb)))).add
      ((NB.eps.pow 2).mul ((hF.bc.mul hS).add (hR.mul hG.bc))) |>.add (((NB.eps.pow 3).mul hR).mul hS)
  refine ⟨hF.ba.mul hG.ba,(hF.ba.mul hG.bb).add (hF.bb.mul hG.ba),
    ((hF.ba.mul hG.bc).add (hF.bb.mul hG.bb)).add (hF.bc.mul hG.ba),
    T,hT,min δ η,lt_min hδ hη,?_⟩
  intro e he hsmall x
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  rw [hr e he (lt_min_iff.mp hsmall).1 x,hs e he (lt_min_iff.mp hsmall).2 x]
  simp [T,liftF,evar]
  <;> ring

-- A generic classical Taylor bound at 1 for real exponents. The precise
-- standard theorem is cited in CROSSWALK, and no MF-specific data enter it.
def TaylorRpow : Prop :=
  ∀ p : ℝ, ∃ M : ℝ, 0≤M ∧ ∀ x : ℝ, |x|≤1/2 →
    |(1+x)^p-1-p*x-(p*(p-1)/2)*x^2|≤M*|x|^3

theorem Jet.rpow (tr : TaylorRpow) {F : ℝ→X→ℝ} {b c : X→ℝ}
    (h : Jet F 1 b c) (p : ℝ) :
    Jet (fun e x => F e x ^ p) 1 (fun x => p*b x)
      (fun x => p*c x+(p*(p-1)/2)*(b x)^2) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem
  let T:=liftF b+evar*liftF c+evar^2*R
  let D:=liftF c+evar*R
  let a:=p*(p-1)/2
  have hT : NB T := (h.bb.add (NB.eps.mul h.bc)).add ((NB.eps.pow 2).mul hR)
  have hD : NB D := h.bc.add (NB.eps.mul hR)
  have hTcopy := hT
  obtain ⟨M,hM,η,hη,hTm⟩:=hTcopy
  obtain ⟨L,hL,hL'⟩:=tr p
  let U : ℝ→X→ℝ := fun e x => ((1+e*T e x)^p-1-p*(e*T e x)-a*(e*T e x)^2)/e^3
  have hU : NB U := by
    refine ⟨L*M^3,by positivity,min η (1/(2*(M+1))),lt_min hη (by positivity),?_⟩
    intro e he hsmall x
    have hm := hTm e he (lt_min_iff.mp hsmall).1 x
    have hη' := (lt_min_iff.mp hsmall).2
    have hb : |e*T e x|≤1/2 := by
      rw [abs_mul,abs_of_pos he]
      have hη'' := (lt_div_iff₀ (by positivity : 0<2*(M+1))).mp hη'
      nlinarith [mul_le_mul_of_nonneg_left hm he.le]
    have hh := hL' (e*T e x) hb
    change |((1+e*T e x)^p-1-p*(e*T e x)-a*(e*T e x)^2)/e^3|≤L*M^3
    rw [abs_div,abs_of_pos (pow_pos he 3)]
    apply (div_le_iff₀ (pow_pos he 3)).2
    calc
      _ ≤ L*|e*T e x|^3 := hh
      _ = L*(e^3*|T e x|^3) := by rw [abs_mul,abs_of_pos he,mul_pow]
      _ ≤ _ := by
        have hpp := pow_le_pow_left₀ (abs_nonneg _) hm 3
        nlinarith [mul_le_mul_of_nonneg_left hpp (by positivity : 0≤L*e^3)]
  let V:=con p*R+con a*D*(T+liftF b)+U
  have hV : NB V := ((NB.const p).mul hR).add (((NB.const a).mul hD).mul (hT.add h.bb)) |>.add hU
  refine ⟨NB.const 1,(NB.const p).mul h.bb,((NB.const p).mul h.bc).add ((NB.const a).mul (h.bb.pow 2)),
    V,hV,δ,hδ,?_⟩
  intro e he hs x
  rw [hr e he hs x]
  change (1+e*b x+e^2*c x+e^3*R e x)^p = _
  have heq : 1+e*b x+e^2*c x+e^3*R e x=1+e*T e x := by simp [T,liftF,evar]; ring
  rw [heq]
  try simp only [Pi.add_apply,Pi.mul_apply]
  unfold V U
  simp only [Pi.add_apply,Pi.mul_apply,con,liftF]
  field_simp
  simp [T,D,evar,liftF]
  <;> ring

-- Integration of a uniform jet under a probability measure.
def SJ (F : ℝ → ℝ) (a b c : ℝ) : Prop :=
  Jet (fun e (_:Unit) => F e) (fun _=>a) (fun _=>b) (fun _=>c)

theorem SJ.eventually_pos {F : ℝ→ℝ} {c : ℝ} (h : SJ F 0 0 c) (hc : 0<c) :
    ∃ δ>0, ∀ e, 0<e → e<δ → 0<F e := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=h.rem
  obtain ⟨M,hM,η,hη,hb⟩:=hR
  refine ⟨min δ (min η (c/(2*(M+1)))),lt_min hδ (lt_min hη (by positivity)),?_⟩
  intro e he hs
  have hs' := lt_min_iff.mp (lt_min_iff.mp hs).2
  have hRm:=hb e he hs'.1 ()
  have hpos := (lt_div_iff₀ (by positivity : 0<2*(M+1))).mp hs'.2
  have hlow : -M≤R e () := (abs_le.mp hRm).1
  have hRlow : 0<c+e*R e () := by nlinarith [mul_le_mul_of_nonneg_left hlow he.le]
  have hrep := hr e he (lt_min_iff.mp hs).1 ()
  rw [hrep]
  have heq : 0+e*0+e^2*c+e^3*R e ()=e^2*(c+e*R e ()) := by ring
  rw [heq]
  exact mul_pos (pow_pos he _) hRlow

#print axioms MF.Jet.mul
#print axioms MF.Jet.rpow
#print axioms MF.SJ.eventually_pos
