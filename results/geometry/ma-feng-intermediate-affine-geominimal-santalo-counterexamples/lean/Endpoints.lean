import SphereMean
import Positive
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

-- A support function is the actual attained supporting-plane maximum.
def IsSupportOf {d : ℕ} (K : Set (V d)) (H : sphere d→ℝ) : Prop :=
  ∀ u, (∀ x∈K, dot u.1 x≤H u) ∧ ∃ x∈K,dot u.1 x=H u
def AdmissibleSupport {d : ℕ} (H : sphere d→ℝ) : Prop :=
  ∃ K : Set (V d), ConvexBody K ∧ IsSupportOf K H

-- Standard compact convex-body support regularity: origin interior implies
-- uniform positive lower bound; compactness gives upper bound and continuity.
def SupportRegularity : Prop :=
  ∀ d (H : sphere d→ℝ), AdmissibleSupport H → PosBound H ∧ Continuous H

theorem supp_admissible {d : ℕ} {e : ℝ} (he : |e|<1/3) : AdmissibleSupport (supp (d:=d) e) :=
  ⟨K d e,K_body he,IsSupport he⟩
theorem supp_pos {d : ℕ} {e : ℝ} (he : |e|<1/3) : PosBound (supp (d:=d) e) :=
  ⟨supp_meas d e,1-|e|,1+|e|,by linarith,supp_bounds e⟩
theorem ball_admissible (d : ℕ) : AdmissibleSupport (fun (_ : sphere d)=>1) := by
  convert supp_admissible (d:=d) (e:=0) (by norm_num) using 1
  funext u; simp [supp]

def Gvalue {d : ℕ} (μ : Measure (sphere d)) (m p : ℝ) (H D Q : sphere d→ℝ) : ℝ :=
  E μ (fun u=>Q u^p*H u^(1-p)*D u)*(E μ (fun u=>Q u^(-m)))^(p/m)
def Gfun {d : ℕ} (μ : Measure (sphere d)) (m p : ℝ) (H D : sphere d→ℝ) : ℝ :=
  sInf {y | ∃ Q : sphere d→ℝ, AdmissibleSupport Q ∧ Gvalue μ m p H D Q=y}

-- Ma (2014) Theorem 1.5 (Eq.1.8), normalized by nκ. The underlying
-- positive-function inequality is Hölder, with the infimum restricted to
-- genuine origin-interior convex-body support functions.
def SourceComparison : Prop :=
  ∀ d (μ : Measure (sphere d)), IsProbabilityMeasure μ → SphericalProbability d μ →
    ∀ (m p : ℝ) (H D : sphere d→ℝ), 0<m → 1≤p →
      AdmissibleSupport H → PosBound H → PosBound D →
      (Ofun μ m p H D)^(m+p)≤(Gfun μ m p H D)^m

theorem Gviolated (comp : SourceComparison) {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]
    (sp : SphericalProbability d μ) {H D : sphere d→ℝ} (had : AdmissibleSupport H)
    (hH : PosBound H) (hD : PosBound D) {m p : ℝ} (hm : 0<m) (hp : 1≤p)
    (hh : (Wfun μ H D)^(m-p)<(Ofun μ m p H D)^(m+p)) :
    (Wfun μ H D)^(m-p)<(Gfun μ m p H D)^m :=
  hh.trans_le (comp d μ inferInstance sp m p H D hm hp had hH hD)

theorem Wfun_one {X : Type*} [MeasurableSpace X] (μ : Measure X) (H : X→ℝ) :
    Wfun μ H (fun _=>1)=E μ H := by unfold Wfun; simp
theorem Ofun_one_one {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {H : X→ℝ} :
    Ofun μ 1 1 H (fun _=>1)=1 := by unfold Ofun; norm_num; exact E_const μ 1

theorem endpoint_dual {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H : X→ℝ} (hH : PosBound H) :
    1≤Wfun μ H (fun _=>1)*dualfun μ 1 H ∧
    ((Wfun μ H (fun _=>1)*dualfun μ 1 H = 1) ↔ H=ᵐ[μ] fun _=>E μ H) := by
  obtain ⟨hm,l,u,hl,hb⟩:=hH
  rw [Wfun_one]
  have he : dualfun μ 1 H = E μ (fun x=>1/H x) := by unfold dualfun; norm_num [Real.rpow_neg_one,one_div]
  rw [he]
  refine ⟨mean_times_inverse hm hl hb,?_⟩
  constructor
  · intro hh
    by_contra hn
    linarith [mean_times_inverse_strict hm hl hb hn]
  · intro hh
    have hc:= (neg_power_Jensen (μ:=μ) hm hl hb (by norm_num : (-1:ℝ)<0)).1
    have h' := (neg_power_Jensen (μ:=μ) hm hl hb (by norm_num : (-1:ℝ)<0)).2.2.2 hh
    rw [Real.rpow_neg_one] at h'
    have hEq : E μ (fun x=>1/H x)=(E μ H)⁻¹ := by
      rw [h']
      congr 1
      funext x; rw [Real.rpow_neg_one,one_div]
    rw [hEq,mul_inv_cancel₀ hc.ne']

theorem endpoint_geominimal (reg : SupportRegularity) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (H : sphere d→ℝ) :
    Gfun μ 1 1 H (fun _=>1)=1 := by
  let S : Set ℝ := {y|∃ Q : sphere d→ℝ,AdmissibleSupport Q ∧ Gvalue μ 1 1 H (fun _=>1) Q=y}
  have hlo : ∀ x∈S, (1:ℝ)≤x := by
    intro x hx
    obtain ⟨Q,hQ,rfl⟩:=hx
    have hh := (endpoint_dual (μ:=μ) (reg d Q hQ).1).1
    unfold Gvalue
    norm_num
    rw [Wfun_one,dualfun] at hh
    exact hh
  have hmem : (1:ℝ)∈S := by
    refine ⟨fun _=>1,ball_admissible d,?_⟩
    unfold Gvalue
    norm_num
    rw [E_const]
    norm_num
  have hl : BddBelow S := ⟨1,hlo⟩
  change sInf S=1
  exact le_antisymm (csInf_le hl hmem) (le_csInf ⟨1,hmem⟩ hlo)

theorem Ofun_endpoint {X : Type*} [MeasurableSpace X] (μ : Measure X) {H : X→ℝ} (hH : PosBound H) (p : ℝ) :
    Ofun μ 1 p H (fun _=>1)=E μ (fun x=>H x^((1-p)/(1+p))) := by
  unfold Ofun E
  congr 1
  funext x
  obtain ⟨_,l,u,hl,hb⟩:=hH
  change (H x^(1-p)*1)^(1/(1+p))=H x^((1-p)/(1+p))
  rw [mul_one,←Real.rpow_mul (hl.trans_le (hb x).1).le]
  congr 1; ring

theorem endpoint_affine {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H : X→ℝ} (hH : PosBound H) {p : ℝ} (hp : 1<p) :
    (Wfun μ H (fun _=>1))^(1-p)≤(Ofun μ 1 p H (fun _=>1))^(1+p) ∧
    ((Wfun μ H (fun _=>1))^(1-p)=(Ofun μ 1 p H (fun _=>1))^(1+p) ↔ H=ᵐ[μ] fun _=>E μ H) := by
  rw [Wfun_one,Ofun_endpoint μ hH p]
  let q:=(1-p)/(1+p)
  have hq: q<0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hre : q*(1+p)=1-p := by unfold q; field_simp
  obtain ⟨hm,l,u,hl,hb⟩:=hH
  obtain ⟨hmpos,hle,heq⟩:=neg_power_Jensen (μ:=μ) hm hl hb hq
  have hpos : 0<(E μ H)^q := Real.rpow_pos_of_pos hmpos _
  have hex : (E μ H)^(1-p)=((E μ H)^q)^(1+p) := by rw [←Real.rpow_mul hmpos.le,hre]
  rw [hex]
  have hEpos : 0<E μ (fun x=>H x^q) := hpos.trans_le hle
  refine ⟨Real.rpow_le_rpow hpos.le hle (by linarith),?_⟩
  constructor
  · intro hEqual
    apply heq.1
    by_contra hn
    have hlt : (E μ H)^q<E μ (fun x=>H x^q) := lt_of_le_of_ne hle hn
    have ht:=Real.rpow_lt_rpow hpos.le hlt (by linarith : 0<1+p)
    exact (ne_of_lt ht) hEqual
  · intro hh
    rw [heq.2 hh]

#print axioms MF.endpoint_dual
#print axioms MF.endpoint_geominimal
#print axioms MF.endpoint_affine
