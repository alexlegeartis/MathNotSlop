import Poset

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]

def rankSet (g : RankData P) (i : ℕ) : Finset P := Finset.univ.filter fun x=>g.ρ x=i
@[simp] lemma mem_rankSet (g : RankData P) (i : ℕ) (x : P) : x∈rankSet g i ↔ g.ρ x=i := by simp [rankSet]

def mass (g : RankData P) (w : P→ℝ) (I : Finset P) (i : ℕ) : ℝ :=
    ∑ x∈I.filter (fun x=>g.ρ x=i),w x

def total (g : RankData P) (w : P→ℝ) (i : ℕ) : ℝ := mass g w Finset.univ i

def profile (g : RankData P) (w : P→ℝ) (I : Finset P) (i : ℕ) : ℝ :=
    mass g w I i / total g w i

lemma mass_nonneg (g : RankData P) {w : P→ℝ} (hw : ∀ x,0≤w x) (I : Finset P) (i : ℕ) :
    0≤mass g w I i := sum_nonneg fun x _=>hw x
lemma mass_le_total (g : RankData P) {w : P→ℝ} (hw : ∀ x,0≤w x) (I : Finset P) (i : ℕ) :
    mass g w I i≤total g w i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ _; exact hw x
lemma total_nonneg (g : RankData P) {w : P→ℝ} (hw : ∀ x,0≤w x) (i : ℕ) : 0≤total g w i := mass_nonneg g hw _ i
lemma profile_zero (g : RankData P) {w : P→ℝ} {I : Finset P} (hI : lowerIdeal I)
    (hW : 0<total g w 0) : profile g w I 0=1 := by
  have he : I.filter (fun x=>g.ρ x=0)=Finset.univ.filter (fun x=>g.ρ x=0) := by
    ext x; simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun hx=>⟨(rank_zero_iff g x).mp hx ▸ ideal_bot hI,hx⟩⟩
  unfold profile mass total
  rw [he]
  change total g w 0 / total g w 0 = 1
  exact div_self hW.ne'
lemma profile_top (g : RankData P) (w : P→ℝ) {I : Finset P} (hI : lowerIdeal I) : profile g w I g.R=0 := by
  have he : I.filter (fun x=>g.ρ x=g.R)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx
    exact (ideal_proper_rank g hI (mem_filter.mp hx).1).ne (mem_filter.mp hx).2
  unfold profile mass; rw [he,sum_empty,zero_div]

-- A genuine transportation matrix between consecutive ranks, with all
-- marginals and support specified, not a postulated rank-profile inequality.
def rankCoupling (g : RankData P) (w : P→ℝ) (i : ℕ) (κ : P→P→ℝ) : Prop :=
    (∀ x y,0≤κ x y) ∧ (∀ x y,κ x y≠0→ g.ρ x=i ∧ g.ρ y=i+1 ∧ x≤y) ∧
    (∀ x,∑ y : P,κ x y=if g.ρ x=i then w x/total g w i else 0) ∧
    (∀ y,∑ x : P,κ x y=if g.ρ y=i+1 then w y/total g w (i+1) else 0)

lemma profile_rows {g : RankData P} {w : P→ℝ} {i : ℕ} {κ : P→P→ℝ}
    (h : rankCoupling g w i κ) (I : Finset P) : profile g w I i=∑ x∈I,∑ y : P,κ x y := by
  simp_rw [h.2.2.1]
  rw [←Finset.sum_filter]
  unfold profile mass
  rw [Finset.sum_div]
lemma profile_cols {g : RankData P} {w : P→ℝ} {i : ℕ} {κ : P→P→ℝ}
    (h : rankCoupling g w i κ) (I : Finset P) : profile g w I (i+1)=∑ y∈I,∑ x : P,κ x y := by
  simp_rw [h.2.2.2]
  rw [←Finset.sum_filter]
  unfold profile mass
  rw [Finset.sum_div]
lemma profile_monotone {g : RankData P} {w : P→ℝ} {i : ℕ} {κ : P→P→ℝ}
    (h : rankCoupling g w i κ) {I : Finset P} (hI : lowerIdeal I) :
    profile g w I (i+1)≤profile g w I i := by
  rw [profile_cols h,profile_rows h]
  have he : ∀ y∈I,∑ x : P,κ x y=∑ x∈I,κ x y := by
    intro y hy
    symm; apply Finset.sum_subset (Finset.subset_univ I)
    intro x _ hx
    by_contra hn
    exact hx (hI.2.2 y hy x (h.2.1 x y hn).2.2)
  calc
    _ = ∑ y∈I,∑ x∈I,κ x y := sum_congr rfl he
    _ = ∑ x∈I,∑ y∈I,κ x y := Finset.sum_comm
    _ ≤ _ := sum_le_sum fun x _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun y _ _=>h.1 x y)

lemma rank_partition (g : RankData P) {I : Finset P} (f : P→ℝ) {R : ℕ}
    (hI : ∀ x∈I,g.ρ x<R) : ∑ x∈I,f x = ∑ i∈range R,∑ x∈I.filter (fun x=>g.ρ x=i),f x := by
  symm
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [Finset.sum_ite_eq,mem_range,hI x hx]

lemma ideal_mu_mass {g : RankData P} {w : P→ℝ} (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    {I : Finset P} {R : ℕ} (hI : ∀ x∈I,g.ρ x<R) :
    (idealMu g I:ℝ) = -∑ i∈range R,(-1:ℝ)^i*mass g w I i := by
  unfold idealMu
  push_cast
  rw [rank_partition g (fun x=>(botMu g x:ℝ)) hI]
  congr 1; apply sum_congr rfl
  intro i hi
  unfold mass
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro x hx
  rw [hmu,signed,(mem_filter.mp hx).2]
lemma prefix_mu {g : RankData P} {w : P→ℝ} (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    (k : ℕ) : (idealMu g (prefixIdeal g k):ℝ)= -pref (signed (total g w)) k := by
  have hI : ∀ x∈prefixIdeal g k,g.ρ x<k+1 := fun x hx=>Nat.lt_succ_of_le ((mem_prefix g k x).mp hx)
  rw [ideal_mu_mass hmu hI,pref]
  congr 1; apply sum_congr rfl
  intro i hi
  have he : (prefixIdeal g k).filter (fun x=>g.ρ x=i) = rankSet g i := by
    ext x; simp only [mem_filter,mem_prefix,mem_rankSet]
    exact ⟨And.right,fun hx=>⟨hx ▸ Nat.le_of_lt_succ (mem_range.mp hi),hx⟩⟩
  simp [mass,signed,total,he,rankSet]
lemma ideal_mu_profile {g : RankData P} {w : P→ℝ} (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    (hW : ∀ i≤g.R,0<total g w i) {I : Finset P} (hI : lowerIdeal I) :
    (idealMu g I:ℝ) = -∑ i∈range g.R,delta (profile g w I) i*pref (signed (total g w)) i := by
  rw [ideal_mu_mass hmu (fun x hx=>ideal_proper_rank g hI hx)]
  have he : ∑ i∈range g.R,(-1:ℝ)^i*mass g w I i = ∑ i∈range g.R,signed (total g w) i*profile g w I i := by
    apply sum_congr rfl
    intro i hi
    unfold signed profile
    field_simp [(hW i (mem_range.mp hi).le).ne']
  rw [he,summation_parts_zero (profile_top g w hI)]

-- Full weighted lower-ideal principle, including equality, no unimodality.
theorem weighted_bound {g : RankData P} {w : P→ℝ} (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    (hW : ∀ i≤g.R,0<total g w i) (hC : ∀ i<g.R,∃ κ,rankCoupling g w i κ)
    {I : Finset P} (hI : lowerIdeal I) {M : ℝ} (hM : ∀ k<g.R,|pref (signed (total g w)) k|≤M) :
    |(idealMu g I:ℝ)|≤M ∧ (|(idealMu g I:ℝ)|=M ↔ ∃ σ : ℝ,(σ=1 ∨ σ= -1) ∧
     ∀ k<g.R,0<delta (profile g w I) k→pref (signed (total g w)) k=σ*M) := by
  have hm : ∀ i<g.R,profile g w I (i+1)≤profile g w I i := by
    intro i hi; obtain ⟨κ,hκ⟩:=hC i hi; exact profile_monotone hκ hI
  have hγ := delta_nonneg hm
  have h1 := delta_sum_one (profile_zero g hI (hW 0 (Nat.zero_le _))) (profile_top g w hI)
  rw [ideal_mu_profile hmu hW hI,abs_neg]
  exact ⟨convex_abs hγ h1 hM,convex_abs_equality hγ h1 hM⟩

theorem weighted_max {g : RankData P} {w : P→ℝ} (hR : 0<g.R)
    (hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>w x) (g.ρ x))
    (hW : ∀ i≤g.R,0<total g w i) (hC : ∀ i<g.R,∃ κ,rankCoupling g w i κ) :
    ∃ k<g.R,lowerIdeal (prefixIdeal g k) ∧ (∀ j<g.R,|(idealMu g (prefixIdeal g j):ℝ)|≤|(idealMu g (prefixIdeal g k):ℝ)|) ∧
      ∀ I,lowerIdeal I→|(idealMu g I:ℝ)|≤|(idealMu g (prefixIdeal g k):ℝ)| := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (range g.R) (fun i=>|pref (signed (total g w)) i|)
    (⟨0,mem_range.mpr hR⟩ : (range g.R).Nonempty)
  refine ⟨k,mem_range.mp hk,prefix_ideal g (mem_range.mp hk),?_,?_⟩
  · intro j hj; rw [prefix_mu hmu,prefix_mu hmu,abs_neg,abs_neg]; exact hmax j (mem_range.mpr hj)
  · intro I hI; rw [prefix_mu hmu,abs_neg]
    exact (weighted_bound hmu hW hC hI (fun j hj=>hmax j (mem_range.mpr hj))).1

end Readdy
