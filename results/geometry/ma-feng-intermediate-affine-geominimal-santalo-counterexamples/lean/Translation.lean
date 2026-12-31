import Common
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators

def tH {d : ℕ} (e : ℝ) (u : sphere d) := 1+e*u.1 0
def tK (d : ℕ) (e : ℝ) := {x : V d | x-e•basis 0∈K d 0}

theorem tH_bounds {d : ℕ} (e : ℝ) (u : sphere d) : 1-|e|≤tH e u ∧ tH e u≤1+|e| := by
  have hh : |e*u.1 0|≤|e| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (unit_coord_abs u 0) (abs_nonneg e)
  unfold tH
  exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
theorem tH_meas {d : ℕ} (e : ℝ) : Measurable (tH (d:=d) e) := measurable_const.add (measurable_const.mul (coord_meas d 0))
theorem tH_cont {d : ℕ} (e : ℝ) : Continuous (tH (d:=d) e) := continuous_const.add (continuous_const.mul (coord_cont d 0))
theorem tH_pos {d : ℕ} {e : ℝ} (he : |e|<1) : PosBound (tH (d:=d) e) :=
  ⟨tH_meas e,1-|e|,1+|e|,by linarith,tH_bounds e⟩
theorem tH_mean {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ] (sp : SphericalProbability d μ) (e : ℝ) :
    E μ (tH e)=1 := by
  unfold tH E
  rw [integral_add (integrable_const 1) (by simpa only [pow_one] using (coord_int μ 0 1).const_mul e),integral_const_mul]
  change E μ (fun _=>1)+e*E μ (fun u=>u.1 0)=1
  rw [E_const,sp.mean1,mul_zero,add_zero]

theorem tH_ae_nonconst {d : ℕ} {μ : Measure (sphere d)} (sp : SphericalProbability d μ) {e : ℝ} (he : e≠0) (c : ℝ) :
    ¬ tH (d:=d) e=ᵐ[μ] fun _=>c := by
  intro hh
  have h := ae_constant_of_continuous sp (tH_cont e) hh
  have h0:=h (U 0)
  have h1:=h (negU (U 0))
  change 1+e*basis (d:=d) 0 0=c at h0
  change 1+e*(-basis (d:=d) 0) 0=c at h1
  simp [basis,Pi.neg_apply] at h0 h1
  exact he (by linarith)
theorem tK_halfspace {d : ℕ} (e : ℝ) (x : V d) :
    x∈tK d e ↔ ∀ u:sphere d, dot u.1 x≤tH e u := by
  change (∀ u : sphere d, dot u.1 (x-e•basis 0)≤supp 0 u) ↔ _
  simp only [dot_sub,dot_smul,dot_basis,supp,zero_mul,add_zero,tH]
  constructor <;> intro hh u <;> linarith [hh u]

theorem tK_support {d : ℕ} (e : ℝ) : IsSupportOf (tK d e) (tH e) := by
  intro u
  refine ⟨fun x hx=>(tK_halfspace e x).1 hx u, u.1+e•basis 0,?_ ,?_⟩
  · apply (tK_halfspace e _).2
    intro w
    rw [dot_add,dot_smul,dot_basis]
    unfold tH
    linarith [dot_unit_le w u]
  · rw [dot_add,dot_smul,dot_basis,dot_self,u.2]
    rfl
theorem tK_compact {d : ℕ} (e : ℝ) : IsCompact (tK d e) := by
  have he : tK d e=(fun x : V d=>x+e•basis 0) '' K d 0 := by
    ext x; constructor
    · intro hx; exact ⟨x-e•basis 0,hx,by abel⟩
    · rintro ⟨y,hy,rfl⟩
      change y+e•basis 0-e•basis 0∈K d 0
      simpa only [add_sub_cancel_right] using hy
  rw [he]
  exact (K_compact (d:=d) (e:=0) (by norm_num)).image (continuous_id.add continuous_const)
theorem tK_convex {d : ℕ} (e : ℝ) : Convex ℝ (tK d e) := by
  intro x hx y hy a b ha hb hab
  apply (tK_halfspace e _).2
  intro u
  rw [dot_add,dot_smul,dot_smul]
  calc
    _ ≤ a*tH e u+b*tH e u := add_le_add (mul_le_mul_of_nonneg_left ((tK_halfspace e x).1 hx u) ha)
      (mul_le_mul_of_nonneg_left ((tK_halfspace e y).1 hy u) hb)
    _ = (a+b)*tH e u := by ring
    _ = _ := by rw [hab,one_mul]

-- The origin lies in a genuine open box within every family of unit-normal
-- halfspaces whose support distances have uniform positive lower bound.
theorem halfspace_interior {d : ℕ} {S : Set (V d)} {H : sphere d→ℝ} {l : ℝ}
    (hl : 0<l) (hh : ∀u,l≤H u) (hS : ∀ x,(∀u,dot u.1 x≤H u)→x∈S) :
    (0:V d)∈interior S := by
  let δ : ℝ := l/(2*(d+2:ℝ))
  have hδ:0<δ := by unfold δ; positivity
  let U : Set (V d) := ⋂ j : Fin (d+2), {x| |x j|<δ}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j=>isOpen_lt ((continuous_apply j).abs) continuous_const
  have h0 : (0:V d)∈U := by simp [U,hδ]
  apply mem_interior_iff_mem_nhds.2
  apply Filter.mem_of_superset (hU.mem_nhds h0)
  intro x hx
  apply hS
  intro u
  have hx' : ∀ j, |x j|<δ := by simpa [U] using hx
  have hi : dot u.1 x≤(d+2:ℝ)*δ := by
    unfold dot
    calc
      _≤ ∑ j : Fin (d+2), δ := by
        apply Finset.sum_le_sum; intro j _
        calc
          _≤ |u.1 j*x j| := le_abs_self _
          _=|u.1 j| * |x j| := abs_mul _ _
          _≤1*δ := mul_le_mul (unit_coord_abs u j) (hx' j).le (abs_nonneg _) (by norm_num)
          _=_ := one_mul _
      _=_ := by simp
  have he : (d+2:ℝ)*δ=l/2 := by unfold δ; field_simp
  rw [he] at hi
  linarith [hh u]

theorem tK_body {d : ℕ} {e : ℝ} (he : |e|<1) : ConvexBody (tK d e) :=
  ⟨tK_compact e,tK_convex e,halfspace_interior (l:=1-|e|) (by linarith)
    (fun u=>(tH_bounds e u).1) (fun x hx=>(tK_halfspace e x).2 hx)⟩

theorem tK_affine_failure {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]
    (sp : SphericalProbability d μ) {e p : ℝ} (he : 0 < |e|) (he' : |e|<1) (hp : 1<p) :
    (Wfun μ (tH e) (fun _=>1))^((d+2:ℝ)-p)<(Ofun μ (d+2:ℝ) p (tH e) (fun _=>1))^((d+2:ℝ)+p) := by
  let n : ℝ := d+2
  have hn : 0<n := by unfold n; positivity
  have hn' : 0<n+p := by linarith
  let q:=(1-p)*n/(n+p)
  have hq : q<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hn) hn'
  have hNC:=tH_ae_nonconst sp (abs_pos.mp he) (E μ (tH e))
  have hH:=tH_pos (d:=d) he'
  obtain ⟨hM,l,u,hl,hb⟩:=hH
  have hJ:=neg_power_Jensen_strict (μ:=μ) hM hl hb hq hNC
  rw [tH_mean sp,Real.one_rpow] at hJ
  have ho : Ofun μ n p (tH e) (fun _=>1)=E μ (fun u=>tH e u^q) := by
    unfold Ofun E
    congr 1
    funext x
    change (tH e x^(1-p)*1)^(n/(n+p))=tH e x^q
    rw [mul_one,←Real.rpow_mul (hl.trans_le (hb x).1).le]
    congr 1; unfold q; ring
  change (Wfun μ (tH e) (fun _=>1))^(n-p)<(Ofun μ n p (tH e) (fun _=>1))^(n+p)
  rw [Wfun_one,tH_mean sp,Real.one_rpow,ho]
  convert Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) hJ hn' using 1
  rw [Real.one_rpow]

#print axioms MF.tK_body
#print axioms MF.tK_support
#print axioms MF.tK_affine_failure
