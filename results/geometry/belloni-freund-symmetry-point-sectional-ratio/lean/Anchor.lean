import Core
open Set Function MeasureTheory Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- Coordinate realization of the zero-sum subspace in R^{m+1}.
def ell (m : ℕ) : Option (Fin m) → X m→ₗ[ℝ]ℝ
  | none => -(∑ i : Fin m,(LinearMap.proj i : X m→ₗ[ℝ]ℝ))
  | some i => LinearMap.proj i

@[simp] theorem ell_some (m : ℕ) (i : Fin m) (x : X m) : ell m (some i) x=x i := rfl
@[simp] theorem ell_none (m : ℕ) (x : X m) : ell m none x= -(∑ i,x i) := by
  simp [ell,LinearMap.sum_apply]

theorem ell_sum_zero (m : ℕ) (x : X m) : (∑ i : Option (Fin m),ell m i x)=0 := by
  rw [Fintype.sum_option]
  simp

abbrev AIndex (m : ℕ) := Option (Option (Fin m) × Bool)

def aForm (α : ℝ) (m : ℕ) : AIndex m → X m→ₗ[ℝ]ℝ
  | none => 0
  | some (i,true) => α⁻¹ • ell m i
  | some (i,false) => -ell m i

def gA (α : ℝ) (m : ℕ) : X m→ℝ := rowMax (aForm α m)

def A (α : ℝ) (m : ℕ) : Set (X m) := {x | gA α m x≤1}

@[simp] theorem aForm_none (α : ℝ) (m : ℕ) (x : X m) : aForm α m none x=0 := rfl
@[simp] theorem aForm_pos (α : ℝ) (m : ℕ) (i : Option (Fin m)) (x : X m) :
    aForm α m (some (i,true)) x=ell m i x/α := by simp [aForm,div_eq_mul_inv,mul_comm]
@[simp] theorem aForm_neg (α : ℝ) (m : ℕ) (i : Option (Fin m)) (x : X m) :
    aForm α m (some (i,false)) x= -ell m i x := rfl

theorem gA_nonneg (α : ℝ) (m : ℕ) (x : X m) : 0≤gA α m x :=
  rowMax_nonneg (aForm α m) none rfl x

@[simp] theorem gA_zero (α : ℝ) (m : ℕ) : gA α m (0:X m)=0 := rowMax_zero _

theorem gA_smul (α : ℝ) (m : ℕ) {c : ℝ} (hc : 0≤c) (x : X m) :
    gA α m (c • x)=c*gA α m x := rowMax_smul _ hc _

theorem a_le_gA_pos (α : ℝ) (m : ℕ) (i : Option (Fin m)) (x : X m) :
    ell m i x/α≤gA α m x := by simpa [gA] using row_le_max (aForm α m) x (some (i,true))

theorem a_le_gA_neg (α : ℝ) (m : ℕ) (i : Option (Fin m)) (x : X m) :
    -ell m i x≤gA α m x := row_le_max (aForm α m) x (some (i,false))

theorem A_mem_iff {α : ℝ} (hα : 0<α) (m : ℕ) (x : X m) :
    x∈A α m ↔ ∀ i : Option (Fin m),-1≤ell m i x ∧ ell m i x≤α := by
  change gA α m x≤1 ↔ _
  constructor
  · intro hx i
    have hh := (a_le_gA_neg α m i x).trans hx
    have hj := (a_le_gA_pos α m i x).trans hx
    exact ⟨by linarith,(div_le_one hα).mp hj⟩
  · intro hx
    apply (rowMax_le_iff (aForm α m) x 1).mpr
    rintro (_|⟨i,b⟩)
    · simp
    · cases b
      · simp only [aForm_neg]; linarith [(hx i).1]
      · simp only [aForm_pos]; exact (div_le_one hα).mpr (hx i).2

theorem A_zero_interior {α : ℝ} (hα : 0<α) (m : ℕ) : (0:X m)∈interior (A α m) := by
  have ho : IsOpen {x : X m | gA α m x<1} := isOpen_lt (rowMax_cont _) continuous_const
  have hsub : {x : X m | gA α m x<1}⊆A α m := by intro x hx; exact le_of_lt (show gA α m x<1 from hx)
  exact interior_mono hsub (by rw [ho.interior_eq]; change gA α m 0<1; simp)

theorem A_body {α : ℝ} (hα : 0<α) (m : ℕ) : Body (A α m) := by
  have hclosed : IsClosed (A α m) := isClosed_le (rowMax_cont _) continuous_const
  have hsub : A α m⊆Icc (fun _ : Fin m=>-1) (fun _ : Fin m=>α) := by
    intro x hx
    have hh := (A_mem_iff hα m x).mp hx
    exact ⟨fun i=>(hh (some i)).1,fun i=>(hh (some i)).2⟩
  refine ⟨isCompact_Icc.of_isClosed_subset hclosed hsub,?_,⟨0,A_zero_interior hα m⟩⟩
  intro x hx y hy a b ha hb hab
  have h := rowMax_combo (aForm α m) x y ha hb
  change gA α m x≤1 at hx
  change gA α m y≤1 at hy
  change gA α m (a • x+b • y)≤a*gA α m x+b*gA α m y at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb])

theorem gA_eq_zero {α : ℝ} (hα : 0<α) (m : ℕ) {x : X m} : gA α m x=0 ↔ x=0 := by
  constructor
  · intro h
    funext i
    have hi := a_le_gA_neg α m (some i) x
    have hj := a_le_gA_pos α m (some i) x
    rw [h,ell_some] at hi hj
    have hp := (div_le_iff₀ hα).mp hj
    change x i=0
    linarith
  · rintro rfl; exact gA_zero α m

theorem gA_reflect {α : ℝ} (hα : 0<α) (hα1 : α≤1) (m : ℕ) (x : X m) :
    gA α m ((-α) • x)≤gA α m x := by
  apply (rowMax_le_iff (aForm α m) _ _).mpr
  rintro (_|⟨i,b⟩)
  · simpa only [aForm_none] using gA_nonneg α m x
  · cases b
    · rw [aForm_neg,map_smul,smul_eq_mul]
      have h := a_le_gA_pos α m i x
      have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hα).mp h) hα.le
      have hsq : α^2≤1 := by nlinarith
      have hg := mul_le_mul_of_nonneg_right hsq (gA_nonneg α m x)
      nlinarith
    · rw [aForm_pos,map_smul,smul_eq_mul]
      have he : (-α)*ell m i x/α= -ell m i x := by field_simp [hα.ne']
      rw [he]
      exact a_le_gA_neg α m i x

-- Each contact point has one coordinate -1 and all the remaining m
-- zero-sum coordinates 1/m, including the omitted (negative-sum) coordinate.
def contact (m : ℕ) (i : Option (Fin m)) : X m :=
  fun j=>if some j=i then -1 else (m:ℝ)⁻¹

theorem contact_ell {m : ℕ} (hm : 0<m) (i j : Option (Fin m)) :
    ell m j (contact m i)=if j=i then -1 else (m:ℝ)⁻¹ := by
  have hp : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  cases j with
  | some k => rfl
  | none =>
    rw [ell_none]
    cases i with
    | none =>
      simp [contact,Finset.sum_const,nsmul_eq_mul,hp,Nat.cast_ofNat]
    | some k =>
      have he : (∑ l : Fin m,contact m (some k) l) =
          -1+((m-1:ℕ):ℝ)*(m:ℝ)⁻¹ := by
        classical
        rw [←Finset.add_sum_erase (s:=Finset.univ) (f:=contact m (some k)) (Finset.mem_univ k)]
        have hh : ∑ l ∈ (Finset.univ : Finset (Fin m)).erase k,contact m (some k) l=
          ∑ l ∈ (Finset.univ : Finset (Fin m)).erase k,(m:ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro l hl
          simp [contact,Finset.ne_of_mem_erase hl]
        rw [hh]
        simp [contact,Finset.sum_const,nsmul_eq_mul]
      rw [he]
      have hs : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by exact_mod_cast Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')
      rw [hs]
      simp only [reduceCtorEq,if_false]
      field_simp [hp]
      ring

theorem contact_mem {α : ℝ} (hα : 0<α) {m : ℕ} (hm : 0<m)
    (hma : 1≤(m:ℝ)*α) (i : Option (Fin m)) : contact m i∈A α m := by
  rw [A_mem_iff hα]
  intro j
  rw [contact_ell hm]
  have hp : 0<(m:ℝ) := by exact_mod_cast hm
  split_ifs
  · constructor <;> linarith
  · exact ⟨by linarith [inv_nonneg.mpr hp.le],(show (m:ℝ)⁻¹≤α from by rw [←one_div]; exact (div_le_iff₀ hp).mpr (by nlinarith only [hma]))⟩

theorem contact_unit_gauge {α : ℝ} (hα : 0<α) (hα1 : α≤1) {m : ℕ} (hm : 0<m)
    (hma : 1≤(m:ℝ)*α) (i : Option (Fin m)) :
    gA α m ((-α) • contact m i)=1 := by
  have hmem : gA α m (contact m i)≤1 := contact_mem hα hm hma i
  have hle := (gA_reflect hα hα1 m _).trans hmem
  have hge := a_le_gA_pos α m i ((-α) • contact m i)
  rw [map_smul,smul_eq_mul,contact_ell hm,if_pos rfl] at hge
  have he : (-α)*(-1)/α=1 := by field_simp [hα.ne']
  rw [he] at hge
  exact le_antisymm hle hge

theorem A_symmetry_bound {α : ℝ} (hα : 0<α) {m : ℕ} (hm : 0<m)
    (hma : 1≤(m:ℝ)*α) {x : X m} {β : ℝ} (hf : Feasible (A α m) x β) : β≤α := by
  have hi (i : Option (Fin m)) : (1+β)*ell m i x+β≤α := by
    have hh := hf.2 (contact m i) (contact_mem hα hm hma i)
    have h := ((A_mem_iff hα m _).mp hh i).2
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,contact_ell hm,if_pos rfl] at h
    linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hi i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,ell_sum_zero,mul_zero,zero_add] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  exact le_of_mul_le_mul_left h (by positivity : 0<(m:ℝ)+1)

theorem A_symmetry_unique {α : ℝ} (hα : 0<α) {m : ℕ} (hm : 0<m)
    (hma : 1≤(m:ℝ)*α) {x : X m} (hf : Feasible (A α m) x α) : x=0 := by
  have hi (i : Option (Fin m)) : ell m i x≤0 := by
    have hh := hf.2 (contact m i) (contact_mem hα hm hma i)
    have h := ((A_mem_iff hα m _).mp hh i).2
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,contact_ell hm,if_pos rfl] at h
    have hp : 0<1+α := by linarith
    have hprod : (1+α)*ell m i x≤0 := by linarith
    by_contra! hlt
    exact (not_le_of_gt (mul_pos hp hlt)) hprod
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _=>hi i)).mp (ell_sum_zero m x)
  funext j
  exact he (some j) (Finset.mem_univ _)

theorem A_exact {α : ℝ} (hα : 0<α) (hα1 : α≤1) {m : ℕ} (hm : 0<m)
    (hma : 1≤(m:ℝ)*α) : ExactUnique (A α m) α := by
  refine ⟨by change gA α m 0≤1; simp,⟨hα.le,?_⟩,?_,?_⟩
  · intro x hx
    have he : (1+α) • (0:X m)-α • x=(-α) • x := by simp
    rw [he]
    exact (gA_reflect hα hα1 m x).trans hx
  · intro p hp β hf
    exact A_symmetry_bound hα hm hma hf
  · intro p hp hf
    exact A_symmetry_unique hα hm hma hf

theorem rat_ell {m : ℕ} (i : Option (Fin m)) {x : X m} (hx : ∀ j,RatReal (x j)) :
    RatReal (ell m i x) := by
  cases i with
  | none => rw [ell_none]; exact rat_neg (rat_sum _ _ (fun j _=>hx j))
  | some j => exact hx j

theorem rat_aForm {α : ℝ} (hα : RatReal α) {m : ℕ} (i : AIndex m) {x : X m}
    (hx : ∀ j,RatReal (x j)) : RatReal (aForm α m i x) := by
  rcases i with _|⟨i,b⟩
  · exact rat_zero
  · cases b
    · rw [aForm_neg]; exact rat_neg (rat_ell i hx)
    · rw [aForm_pos]; exact rat_div (rat_ell i hx) hα

#print axioms A_exact
#print axioms contact_unit_gauge
end
end BF
