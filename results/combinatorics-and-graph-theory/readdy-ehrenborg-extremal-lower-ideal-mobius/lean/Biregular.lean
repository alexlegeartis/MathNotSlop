import Weighted

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]

def adjacent (g : RankData P) (i : ℕ) (x y : P) : Prop := g.ρ x=i ∧ g.ρ y=i+1 ∧ x≤y
lemma adjacent_covBy {g : RankData P} {i : ℕ} {x y : P} (h : adjacent g i x y) : x ⋖ y := by
  obtain ⟨hx,hy,hxy⟩:=h
  have hlt : x<y := lt_of_le_of_ne hxy (fun e=>by rw [←e,hx] at hy; omega)
  exact ⟨hlt,fun z hxz hzy=>by have H:=g.strict hxz; have H':=g.strict hzy; omega⟩

def upDegree (g : RankData P) (i : ℕ) (x : P) : ℕ := (univ.filter fun y=>adjacent g i x y).card
def downDegree (g : RankData P) (i : ℕ) (y : P) : ℕ := (univ.filter fun x=>adjacent g i x y).card

def biregular (g : RankData P) (i : ℕ) : Prop := ∃ a b : ℕ,0<a ∧ 0<b ∧
  (∀ x∈rankSet g i,upDegree g i x=a) ∧ (∀ y∈rankSet g (i+1),downDegree g i y=b)

def edgeTotal (g : RankData P) (i : ℕ) : ℝ := ∑ x : P,∑ y : P,if adjacent g i x y then 1 else 0
lemma row_count (g : RankData P) (i : ℕ) (x : P) :
    ∑ y : P,(if adjacent g i x y then (1:ℝ) else 0) = (upDegree g i x:ℝ) := by
  rw [←Finset.sum_filter]; simp [upDegree]
lemma col_count (g : RankData P) (i : ℕ) (y : P) :
    ∑ x : P,(if adjacent g i x y then (1:ℝ) else 0) = (downDegree g i y:ℝ) := by
  rw [←Finset.sum_filter]; simp [downDegree]
lemma up_outside (g : RankData P) {i : ℕ} {x : P} (h : x∉rankSet g i) : upDegree g i x=0 := by
  unfold upDegree
  rw [card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy
  exact h ((mem_rankSet g i x).mpr (mem_filter.mp hy).2.1)
lemma down_outside (g : RankData P) {i : ℕ} {y : P} (h : y∉rankSet g (i+1)) : downDegree g i y=0 := by
  unfold downDegree
  rw [card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx
  exact h ((mem_rankSet g (i+1) y).mpr (mem_filter.mp hx).2.2.1)
lemma edgeTotal_row {g : RankData P} {i a : ℕ} (h : ∀ x∈rankSet g i,upDegree g i x=a) :
    edgeTotal g i=((rankSet g i).card:ℝ)*a := by
  unfold edgeTotal
  simp_rw [row_count]
  rw [←Finset.sum_subset (Finset.subset_univ (rankSet g i)) (fun x _ hx=>by rw [up_outside g hx,Nat.cast_zero])]
  rw [show ∑ x∈rankSet g i,(upDegree g i x:ℝ)=∑ _x∈rankSet g i,(a:ℝ) from sum_congr rfl fun x hx=>by rw [h x hx]]
  simp
lemma edgeTotal_col {g : RankData P} {i b : ℕ} (h : ∀ y∈rankSet g (i+1),downDegree g i y=b) :
    edgeTotal g i=((rankSet g (i+1)).card:ℝ)*b := by
  unfold edgeTotal
  rw [Finset.sum_comm]
  simp_rw [col_count]
  rw [←Finset.sum_subset (Finset.subset_univ (rankSet g (i+1))) (fun y _ hy=>by rw [down_outside g hy,Nat.cast_zero])]
  rw [show ∑ y∈rankSet g (i+1),(downDegree g i y:ℝ)=∑ _y∈rankSet g (i+1),(b:ℝ) from sum_congr rfl fun y hy=>by rw [h y hy]]
  simp
lemma rank_total_constant (g : RankData P) (w : ℕ→ℝ) (i : ℕ) :
    total g (fun x=>w (g.ρ x)) i=((rankSet g i).card:ℝ)*w i := by
  change (∑ x∈rankSet g i,w (g.ρ x))=_
  rw [show ∑ x∈rankSet g i,w (g.ρ x)=∑ _x∈rankSet g i,w i from sum_congr rfl fun x hx=>by rw [(mem_rankSet g i x).mp hx]]
  simp

-- Uniform edge probability has the weighted marginals whenever weights are
-- constant (and positive) on each rank; the proof is actual double counting.
lemma biregular_coupling {g : RankData P} {i : ℕ} (h : biregular g i)
    (hne : (rankSet g i).Nonempty) (hne' : (rankSet g (i+1)).Nonempty)
    (w : ℕ→ℝ) (hw : 0<w i) (hw' : 0<w (i+1)) : ∃ κ,rankCoupling g (fun x=>w (g.ρ x)) i κ := by
  obtain ⟨a,b,ha,hb,hrow,hcol⟩:=h
  have he1 := edgeTotal_row hrow
  have he2 := edgeTotal_col hcol
  have hci : 0<((rankSet g i).card:ℝ) := by exact_mod_cast hne.card_pos
  have hcj : 0<((rankSet g (i+1)).card:ℝ) := by exact_mod_cast hne'.card_pos
  have hE : 0<edgeTotal g i := by rw [he1]; positivity
  let κ := fun x y : P=>if adjacent g i x y then (edgeTotal g i)⁻¹ else 0
  refine ⟨κ,?_,?_,?_,?_⟩
  · intro x y; unfold κ; split <;> positivity
  · intro x y h; unfold κ at h; split_ifs at h with hc
    · exact hc
    · exact (h rfl).elim
  · intro x
    have H : ∑ y : P,κ x y=(upDegree g i x:ℝ)*(edgeTotal g i)⁻¹ := by
      unfold κ; rw [←sum_filter]; simp [upDegree]
    rw [H,rank_total_constant]
    split_ifs with hx
    · rw [hrow x ((mem_rankSet g i x).mpr hx)]
      change (a:ℝ)*(edgeTotal g i)⁻¹ = w (g.ρ x)/(((rankSet g i).card:ℝ)*w i)
      rw [hx,he1]
      field_simp [hci.ne',hw.ne',show (a:ℝ)≠0 by exact_mod_cast ha.ne']
    · rw [up_outside g ((mem_rankSet g i x).not.mpr hx)]; simp
  · intro y
    have H : ∑ x : P,κ x y=(downDegree g i y:ℝ)*(edgeTotal g i)⁻¹ := by
      unfold κ; rw [←sum_filter]; simp [downDegree]
    rw [H,rank_total_constant]
    split_ifs with hy
    · rw [hcol y ((mem_rankSet g (i+1) y).mpr hy)]
      change (b:ℝ)*(edgeTotal g i)⁻¹ = w (g.ρ y)/(((rankSet g (i+1)).card:ℝ)*w (i+1))
      rw [hy,he2]
      field_simp [hcj.ne',hw'.ne',show (b:ℝ)≠0 by exact_mod_cast hb.ne']
    · rw [down_outside g ((mem_rankSet g (i+1) y).not.mpr hy)]; simp

-- Readdy's 1992 existence result. Unimodality is not needed. A finite graded
-- poset has nonempty levels; the Eulerian hypothesis is on every interval.
theorem eulerian_biregular_max {g : RankData P} (hR : 0<g.R) (he : Eulerian g)
    (hN : ∀ i≤g.R,(rankSet g i).Nonempty) (hB : ∀ i<g.R,biregular g i) :
    ∃ k<g.R,lowerIdeal (prefixIdeal g k) ∧
      ∀ I, lowerIdeal I→|(idealMu g I:ℝ)|≤|(idealMu g (prefixIdeal g k):ℝ)| := by
  have hmu : ∀ x,(botMu g x:ℝ)=signed (fun _=>1) (g.ρ x) := by
    intro x; rw [eulerian_bottom g he]; simp [signed]
  have hW : ∀ i≤g.R,0<total g (fun _=>1) i := by
    intro i hi
    have H := rank_total_constant g (fun _=>(1:ℝ)) i
    change total g (fun _=>1) i = ((rankSet g i).card:ℝ)*1 at H
    rw [H,mul_one]
    exact_mod_cast (hN i hi).card_pos
  have hC : ∀ i<g.R,∃ κ,rankCoupling g (fun _=>1) i κ := by
    intro i hi
    exact biregular_coupling (hB i hi) (hN i hi.le) (hN (i+1) hi) (fun _=>1) zero_lt_one zero_lt_one
  obtain ⟨k,hk,hI,_,hmax⟩:=weighted_max hR hmu hW hC
  exact ⟨k,hk,hI,hmax⟩

end Readdy
