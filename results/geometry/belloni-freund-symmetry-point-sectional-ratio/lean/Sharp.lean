import SectionUpper
import Limit
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- General (not necessarily origin-centered) Minkowski symmetry point and
-- prescribed attained maximal factor; uniqueness is explicitly separated.
def MaxSymAt {m d : ℕ} (K : Set (Space m d)) (p : Space m d) (α : ℝ) : Prop :=
  p∈K ∧ Feasible K p α ∧ ∀ x∈K,∀ β,Feasible K x β → β≤α

def UniqueSymAt {m d : ℕ} (K : Set (Space m d)) (p : Space m d) (α : ℝ) : Prop :=
  MaxSymAt K p α ∧ ∀ x∈K,Feasible K x α → x=p

theorem unique_of_exact {m d : ℕ} {S : Set (Space m d)} {α : ℝ} (h : ExactUnique S α) :
    UniqueSymAt S 0 α := ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem sym_of_max {m d : ℕ} {S : Set (Space m d)} {p : Space m d} {α : ℝ}
    (h : MaxSymAt S p α) : sym S=α ∧ symAt S p=α := by
  have hh : α∈{β : ℝ | ∃ x∈S,Feasible S x β} := ⟨p,h.1,h.2.1⟩
  have hsup : ∀ b∈{β : ℝ | ∃ x∈S,Feasible S x β},b≤α := by
    rintro b ⟨x,hx,hb⟩; exact h.2.2 x hx b hb
  have hAt : α∈{β : ℝ | Feasible S p β} := h.2.1
  have hAtup : ∀ b∈{β : ℝ | Feasible S p β},b≤α := fun b hb=>h.2.2 p h.1 b hb
  exact ⟨le_antisymm (csSup_le ⟨α,hh⟩ hsup) (le_csSup ⟨α,hsup⟩ hh),
    le_antisymm (csSup_le ⟨α,hAt⟩ hAtup) (le_csSup ⟨α,hAtup⟩ hAt)⟩

theorem all_point_lower (prior : BelloniFreundThm3) {m d : ℕ} (hD : 0<m+d)
    {S : Set (Space m d)} (hS : Body S) {p : Space m d} {α : ℝ} (h : MaxSymAt S p α) :
    lower α≤ratio m d S p := by
  have hh := lower_bound prior hD hS h.1
  rwa [(sym_of_max h).2] at hh

def AllRatios (α : ℝ) : Set ℝ :=
  {r | ∃ m d : ℕ,0<m+d ∧ ∃ (S : Set (Space m d)) (p : Space m d),
    Body S ∧ MaxSymAt S p α ∧ r=ratio m d S p}

def UniqueRatios (α : ℝ) : Set ℝ :=
  {r | ∃ m d : ℕ,0<m+d ∧ ∃ (S : Set (Space m d)) (p : Space m d),
    Body S ∧ UniqueSymAt S p α ∧ r=ratio m d S p}

theorem unique_ratios_subset (α : ℝ) : UniqueRatios α⊆AllRatios α := by
  rintro r ⟨m,d,hD,S,p,hS,hp,rfl⟩
  exact ⟨m,d,hD,S,p,hS,hp.1,rfl⟩

theorem ratio_from_polytope {α : ℝ} (hα : 0<α) (hα1 : α≤1) {δ : ℝ} (hδ : 0<δ) :
    ∃ r∈UniqueRatios α,r<lower α+δ := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 2 (1/α))
  have hm2 : 2≤m := by exact_mod_cast (show (2:ℝ)≤(m:ℝ) from (le_max_left _ _).trans hm)
  have hma : 1≤(m:ℝ)*α := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hm)
  have hlim := upper_limit (width0_pos hα) m
  have hnear : ∀ᶠ d : ℕ in atTop,(1+1/((d:ℝ)+1))*(width0 α)^((d:ℝ)/((m:ℝ)+d))<width0 α+δ :=
    hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))
  have he : ∀ᶠ d : ℕ in atTop,1≤d ∧
      (1+1/((d:ℝ)+1))*(width0 α)^((d:ℝ)/((m:ℝ)+d))<width0 α+δ := (eventually_ge_atTop 1).and hnear
  obtain ⟨d,hd,hbound⟩ := he.exists
  let ε := 1/((d:ℝ)+1)
  have hε : 0<ε := by unfold ε; positivity
  obtain ⟨S,hS,hpoly,huni,hr⟩ := polytope_section_bound hα hα1 hε hm2 hd hma
  refine ⟨ratio m d S 0,⟨m,d,by omega,S,0,hS,unique_of_exact huni,rfl⟩,?_⟩
  have hex : exponent m d=(d:ℝ)/((m:ℝ)+d) := by unfold exponent; simp
  rw [hex] at hr
  exact hr.trans_lt hbound

theorem unique_sharp_inf (prior : BelloniFreundThm3) {α : ℝ} (hα : 0<α) (hα1 : α≤1) :
    sInf (UniqueRatios α)=lower α := by
  have hlower : ∀ r∈UniqueRatios α,lower α≤r := by
    rintro r ⟨m,d,hD,S,p,hS,hp,rfl⟩
    exact all_point_lower prior hD hS hp.1
  have hn : (UniqueRatios α).Nonempty := by
    obtain ⟨r,hr,_⟩ := ratio_from_polytope hα hα1 (δ:=1) zero_lt_one
    exact ⟨r,hr⟩
  refine le_antisymm ?_ (le_csInf hn hlower)
  by_contra! h
  let δ := (sInf (UniqueRatios α)-lower α)/2
  have hδ : 0<δ := by unfold δ; linarith
  obtain ⟨r,hr,hlt⟩ := ratio_from_polytope hα hα1 hδ
  have hle := csInf_le (show BddBelow (UniqueRatios α) from ⟨lower α,hlower⟩) hr
  unfold δ at hlt
  linarith

theorem all_sharp_inf (prior : BelloniFreundThm3) {α : ℝ} (hα : 0<α) (hα1 : α≤1) :
    sInf (AllRatios α)=lower α := by
  have hlower : ∀ r∈AllRatios α,lower α≤r := by
    rintro r ⟨m,d,hD,S,p,hS,hp,rfl⟩
    exact all_point_lower prior hD hS hp
  have hnU : (UniqueRatios α).Nonempty := by
    obtain ⟨r,hr,_⟩ := ratio_from_polytope hα hα1 (δ:=1) zero_lt_one
    exact ⟨r,hr⟩
  have hn := hnU.mono (unique_ratios_subset α)
  refine le_antisymm ?_ (le_csInf hn hlower)
  rw [←unique_sharp_inf prior hα hα1]
  exact csInf_le_csInf ⟨lower α,hlower⟩ hnU (unique_ratios_subset α)

theorem maximal_symmetry_ratio (prior : BelloniFreundThm3) {m d : ℕ} (hD : 0<m+d)
    {S : Set (Space m d)} (hS : Body S) {p : Space m d} (h : MaxSymAt S p 1) :
    ratio m d S p=1 := by
  have hh := all_point_lower prior hD hS h
  norm_num [lower] at hh
  exact le_antisymm (ratio_le_one hS p) hh

def K9 : Set (Space 4 4) := K (1/4) (1/20) 4 4

-- Exact original refutation: a rational 9-dimensional polytope with unique
-- Minkowski center and rooted sectional ratio strictly below 2/3.
theorem rational_nine_counterexample :
    Module.finrank ℝ (Space 4 4)=9 ∧ Body K9 ∧ RationalPolytope K9 ∧
    ExactUnique K9 (1/4) ∧ ratio 4 4 K9 0<2/3 := by
  have hα : (0:ℝ)<1/4 := by norm_num
  have hα1 : (1/4:ℝ)≤1 := by norm_num
  have he : (0:ℝ)<1/20 := by norm_num
  have he1 : (1/20:ℝ)≤1 := by norm_num
  have ha : (1:ℝ)≤(4:ℝ)*(1/4) := by norm_num
  refine ⟨by rw [ambient_finrank],K_body hα hα1 he 4 4,
    K_rational hα hα1 he ⟨1/4,by norm_num⟩ ⟨1/20,by norm_num⟩ 4 4,
    K_exact hα hα1 he he1 (by norm_num : 0<4) (by exact_mod_cast ha),?_⟩
  have h := section_upper_bound hα hα1 he (m:=4) (d:=4) (by norm_num)
  have hw : width0 (1/4)=2/5 := by norm_num [width0]
  have hx : exponent 4 4=(4:ℝ)/(4+4) := by norm_num [exponent]
  rw [hw,hx] at h
  have hlt : (1+(1:ℝ)/20)*((2:ℝ)/5)^((4:ℝ)/(4+4))<2/3 := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hn 2
    nlinarith only [hh,nine_bound]
  exact h.trans_lt hlt

def UniversalRatios : Set ℝ := {r | ∃ α : ℝ,0<α ∧ α≤1 ∧ r∈AllRatios α}

theorem no_positive_dimension_free_bound (c : ℝ) (hc : 0<c) :
    ∃ α : ℝ,0<α ∧ α≤1 ∧ ∃ r∈UniqueRatios α,r<c := by
  let α := min (c/4) (1/2)
  have hα : 0<α := lt_min (by positivity) (by norm_num)
  have hα1 : α≤1 := (min_le_right _ _).trans (by norm_num)
  have hαc : α≤c/4 := min_le_left _ _
  have hhalf : lower α≤c/2 := by
    unfold lower
    apply (div_le_iff₀ (show 0<1+α by linarith)).mpr
    nlinarith [mul_nonneg hc.le hα.le]
  obtain ⟨r,hr,hlt⟩ := ratio_from_polytope hα hα1 (δ:=c/2) (by positivity)
  exact ⟨α,hα,hα1,r,hr,by linarith⟩

theorem universal_inf_zero : sInf UniversalRatios=0 := by
  have hnonneg : ∀ r∈UniversalRatios,0≤r := by
    rintro r ⟨α,ha,hα,hr⟩
    obtain ⟨m,d,hD,S,p,hS,hp,rfl⟩ := hr
    exact ratio_nonneg hS p
  have hn : UniversalRatios.Nonempty := by
    obtain ⟨α,ha,hα,r,hr,_⟩ := no_positive_dimension_free_bound 1 zero_lt_one
    exact ⟨r,α,ha,hα,unique_ratios_subset α hr⟩
  refine le_antisymm ?_ (le_csInf hn hnonneg)
  by_contra! h
  obtain ⟨α,ha,hα,r,hr,hl⟩ := no_positive_dimension_free_bound (sInf UniversalRatios) h
  have hm : r∈UniversalRatios := ⟨α,ha,hα,unique_ratios_subset α hr⟩
  exact not_lt_of_ge (csInf_le ⟨0,hnonneg⟩ hm) hl

#print axioms rational_nine_counterexample
#print axioms unique_sharp_inf
#print axioms all_sharp_inf
#print axioms universal_inf_zero
end
end BF
