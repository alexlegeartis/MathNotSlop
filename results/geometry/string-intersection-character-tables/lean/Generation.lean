import Lift
import PairCard
import HCard
import Mathlib.Algebra.Group.Subgroup.Map
namespace StringIP
open Subgroup Set
lemma gen_map {A B:Type*} [Group A] [Group B] {n:ℕ} (f:A→*B) (r:Fin n→A) (I:Finset (Fin n)) :
    (gen r I).map f=gen (f∘r) I := by
  unfold gen
  rw [MonoidHom.map_closure,Set.image_image]
  rfl
lemma gen_pair {A:Type*} [Group A] {n:ℕ} (r:Fin n→A) (i j:Fin n) :
    gen r {i,j}=Subgroup.closure ({r i,r j}:Set A) := by
  simp [gen,Set.image_pair]
lemma order_dvd_sub {A:Type*} [Group A] [Finite A] (K:Subgroup A) {x:A} (h:x∈K) :
    orderOf x ∣ Nat.card K := by
  rw [←Subgroup.orderOf_mk x h]
  exact orderOf_dvd_natCard (⟨x,h⟩:K)
lemma project_generates (b:H) (h3:3∣orderOf (a*b)) (h7:orderOf (b*c)=7)
    (h13:orderOf (a*b*c)=13) : Generates (projected b) := by
  let K := gen (projected b) Finset.univ
  have ha : a∈K := gen_mem (r:=projected b) (I:=Finset.univ) (i:=0) (Finset.mem_univ _)
  have hb : b∈K := gen_mem (r:=projected b) (I:=Finset.univ) (i:=1) (Finset.mem_univ _)
  have hc : c∈K := gen_mem (r:=projected b) (I:=Finset.univ) (i:=2) (Finset.mem_univ _)
  have d3 := h3.trans (order_dvd_sub K (K.mul_mem ha hb))
  have d7 := order_dvd_sub K (K.mul_mem hb hc)
  rw [h7] at d7
  have d13 := order_dvd_sub K (K.mul_mem (K.mul_mem ha hb) hc)
  rw [h13] at d13
  have L : Subgroup.closure ({a,c}:Set H)≤K := by
    rw [Subgroup.closure_le]
    rintro u (rfl|rfl)
    · exact ha
    · exact hc
  have d4 := Subgroup.card_dvd_of_le L
  rw [pair_card sq_a sq_c a_ne c_ne ac_ne,ord_ac] at d4
  have d1092 := Nat.lcm_dvd d4 (Nat.lcm_dvd d3 (Nat.lcm_dvd d7 d13))
  norm_num at d1092
  change K=⊤
  apply Subgroup.eq_top_of_le_card
  rw [card_H]
  exact Nat.le_of_dvd Nat.card_pos d1092
lemma project_plus : Generates (projected bp) :=
  project_generates bp (by rw [ord_abp]; decide) ord_bpc ord_abpc
lemma project_minus : Generates (projected bm) :=
  project_generates bm (by rw [ord_abm]) ord_bmc ord_abmc
def fstG : G→*H := MonoidHom.fst H C₂
lemma map_lifted (b:H) (I:Finset (Fin 3)) :
    (gen (lifted b) I).map fstG=gen (projected b) I := by
  rw [gen_map]
  congr 1
  funext i
  fin_cases i <;> rfl
lemma lift_generates (b:H) (h:Generates (projected b)) (h7:orderOf (b*c)=7) :
    Generates (lifted b) := by
  let K := gen (lifted b) Finset.univ
  have hm : K.map fstG=⊤ := (map_lifted b Finset.univ).trans h
  have h1 : lifted b 1∈K := gen_mem (Finset.mem_univ _)
  have h2 : lifted b 2∈K := gen_mem (Finset.mem_univ _)
  have hz : central∈K := by
    rw [←right_central b h7]
    exact K.pow_mem (K.mul_mem h1 h2) _
  change K=⊤
  apply eq_top_iff.mpr
  intro g hg
  have hmem : g.1∈K.map fstG := by rw [hm]; trivial
  obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp hmem
  change y.1=g.1 at hy'
  have H : (1,g.2*y.2⁻¹)∈K := by
    rcases C₂_cases (g.2*y.2⁻¹) with e|e
    · rw [e]; exact K.one_mem
    · rw [e]; exact hz
  have HH := K.mul_mem H hy
  have E : (1,g.2*y.2⁻¹)*y=g := by
    apply Prod.ext
    · simp [hy']
    · simp
  rwa [E] at HH
theorem rp_generates : Generates rp := lift_generates bp project_plus ord_bpc
theorem rm_generates : Generates rm := lift_generates bm project_minus ord_bmc
end StringIP
