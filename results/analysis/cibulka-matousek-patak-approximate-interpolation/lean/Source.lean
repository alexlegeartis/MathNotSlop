import Data
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Function
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset
open scoped BigOperators
namespace CMP

/-- Exact regularity used by the 2014 source: k-2 ordinary derivatives exist
everywhere, and the last derivative is convex. k=1 is nondecreasing. -/
def KMonotone (k:ℕ) (f:ℝ→ℝ) : Prop :=
    if k=1 then Monotone f else
    (∀ j<k-2, Differentiable ℝ (iteratedDeriv j f)) ∧
      ConvexOn ℝ univ (iteratedDeriv (k-2) f)

def Interpolable {n:ℕ} (k:ℕ) (x:QV n) (y:V n) : Prop :=
    ∃ f:ℝ→ℝ, KMonotone k f ∧ ∀ j, f (x j:ℝ)=y j

def heights {n:ℕ} (k:ℕ) (x:QV n) : Set (V n) :=
    {y|Interpolable k x y}

def trunc {n:ℕ} (p:ℕ) (x:QV n) (t:ℝ) : V n :=
    fun j=>max ((x j:ℝ)-t) 0 ^ p

def sourceSpline {m k:ℕ} (x:QV (m+k)) (t:ℝ) : V m :=
    (k:ℝ) • mv (rmat (dd0 x)) (trunc (k-1) x t)

def spline {m k:ℕ} (x:QV (m+k)) (t:ℝ) : V m :=
    mv (rmat (D x)) (trunc (k-1) x t)

def firstNode {m k:ℕ} (hk:0<k) : Fin (m+k) := ⟨0,by omega⟩
def lastNode {m k:ℕ} (hk:0<k) : Fin (m+k) := ⟨m+k-1,by omega⟩

/-- Explicit established source hypotheses (not the novel algorithm):
Cibulka–Matoušek–Paták v1 (2014), p7 B-spline positivity/support,
p8 Lemma 2.2, from Kopotun–Shadrin (2003), Corollary 6.5. The divided
difference is written in its standard Lagrange-denominator formula. -/
structure KnownKS {m k:ℕ} (hk:0<k) (x:QV (m+k)) : Prop where
  characterize : ∀ y:V (m+k), Interpolable k x y ↔
    ∀ a:V m, (∀ t∈Icc (x (firstNode hk):ℝ) (x (lastNode hk):ℝ), 0≤dot a (sourceSpline x t)) →
      0≤dot a (mv (rmat (dd0 x)) y)
  nonneg : ∀ i t, 0≤sourceSpline x t i
  support : ∀ i t, (t≤(x (left (k:=k) i):ℝ) ∨ (x (right (k:=k) i):ℝ)≤t) →
      sourceSpline x t i=0

lemma sourceSpline_scale {m k:ℕ} (x:QV (m+k)) (t:ℝ) (i:Fin m) :
    sourceSpline x t i=(k:ℝ)*mv (rmat (dd0 x)) (trunc (k-1) x t) i := rfl

lemma D_scale_mv {m k:ℕ} (x:QV (m+k)) (y:V (m+k)) (i:Fin m) :
    mv (rmat (D x)) y i=(widths x i:ℝ)*mv (rmat (dd0 x)) y i := by
  unfold mv dot rmat D
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

def rescale {m k:ℕ} (x:QV (m+k)) (a:V m) : V m :=
    fun i=>a i*(widths x i:ℝ)

lemma dot_rescale {m k:ℕ} (x:QV (m+k)) (a:V m) (y:V (m+k)) :
    dot (rescale x a) (mv (rmat (dd0 x)) y)=dot a (mv (rmat (D x)) y) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  rw [D_scale_mv]
  unfold rescale
  ring

lemma spline_rescale {m k:ℕ} (x:QV (m+k)) (a:V m) (t:ℝ) :
    dot (rescale x a) (sourceSpline x t)=(k:ℝ)*dot a (spline x t) := by
  rw [sourceSpline,dot_smul,spline,dot_rescale]

lemma rescale_surj {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) (b:V m) :
    ∃ a:V m,rescale x a=b := by
  refine ⟨fun i=>b i/(widths x i:ℝ),?_⟩
  funext i
  unfold rescale
  exact div_mul_cancel₀ _ (by exact_mod_cast (widths_pos hx hk i).ne')

lemma spline_nonneg {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) (i:Fin m) (t:ℝ) : 0≤spline x t i := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have h:=hKS.nonneg i t
  rw [sourceSpline_scale] at h
  have h0:=nonneg_of_mul_nonneg_right h hkR
  unfold spline
  rw [D_scale_mv]
  exact mul_nonneg (by exact_mod_cast (widths_pos hx hk i).le) h0

lemma spline_zero_outside {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) {t:ℝ} (ht:t<(x (firstNode hk):ℝ) ∨ (x (lastNode hk):ℝ)<t) :
    spline x t=0 := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  funext i
  have hleft : (firstNode (m:=m) hk)≤left (k:=k) i := by
    change 0≤(i:ℕ); omega
  have hright : right (k:=k) i≤lastNode (m:=m) hk := by
    change (i:ℕ)+k≤m+k-1; omega
  have h : sourceSpline x t i=0 := by
    apply hKS.support
    rcases ht with h|h
    · left; exact h.le.trans (by exact_mod_cast hx.monotone hleft)
    · right; exact (show (x (right (k:=k) i):ℝ)≤(x (lastNode hk):ℝ) by exact_mod_cast hx.monotone hright).trans h.le
  rw [sourceSpline_scale] at h
  have hz := (mul_eq_zero.mp h).resolve_left hkR.ne'
  change mv (rmat (D x)) (trunc (k-1) x t) i=0
  rw [D_scale_mv,hz,mul_zero]

def Acone {m k:ℕ} (x:QV (m+k)) : Set (V m) :=
    {a|∀ t:ℝ,0≤dot a (spline x t)}

theorem scaled_characterization {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) (y:V (m+k)) :
    Interpolable k x y ↔ ∀ a∈Acone x,0≤dot (tv (rmat (D x)) a) y := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  rw [hKS.characterize y]
  constructor
  · intro h a ha
    have hpos : ∀ t∈Icc (x (firstNode hk):ℝ) (x (lastNode hk):ℝ),
        0≤dot (rescale x a) (sourceSpline x t) := by
      intro t ht
      rw [spline_rescale]
      exact mul_nonneg hkR.le (ha t)
    have h1:=h (rescale x a) hpos
    rw [dot_rescale] at h1
    exact (transpose_dot (rmat (D x)) a y).symm ▸ h1
  · intro h b hb
    obtain ⟨a,ha⟩:=rescale_surj hx hk b
    have hA : a∈Acone x := by
      intro t
      by_cases ht:t∈Icc (x (firstNode hk):ℝ) (x (lastNode hk):ℝ)
      · have hs:=hb t ht
        rw [←ha,spline_rescale] at hs
        exact nonneg_of_mul_nonneg_right hs hkR
      · have ht':t<(x (firstNode hk):ℝ) ∨ (x (lastNode hk):ℝ)<t := by
          simp only [Set.mem_Icc,not_and_or,not_le] at ht
          exact ht
        rw [spline_zero_outside hx hKS ht',dot_zero]
    have h1:=h a hA
    have h2:= (transpose_dot (rmat (D x)) a y) ▸ h1
    rwa [←dot_rescale,ha] at h2

#print axioms scaled_characterization
end CMP
