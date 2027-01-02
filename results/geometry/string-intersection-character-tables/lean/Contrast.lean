import Generation
import EndTest
namespace StringIP
open Subgroup Set
abbrev leftI : Finset (Fin 3) := {0,1}
abbrev rightI : Finset (Fin 3) := {1,2}
abbrev middleI : Finset (Fin 3) := {1}
lemma left_right_inter : leftI ∩ rightI=middleI := by decide
lemma middle_left : middleI ⊆ leftI := by decide
lemma middle_right : middleI ⊆ rightI := by decide
lemma card_leftH (b:H) (hb:orderOf b=2) (hne:orderOf (a*b)≠1) :
    Nat.card (gen (projected b) leftI)=2*orderOf (a*b) := by
  rw [gen_pair,project0,project1]
  exact pair_card sq_a (sq_order_two hb) a_ne (order_two_ne hb) (distinct_ab hb hne)
lemma card_rightH (b:H) (hb:orderOf b=2) (hne:orderOf (b*c)≠1) :
    Nat.card (gen (projected b) rightI)=2*orderOf (b*c) := by
  rw [gen_pair,project1,project2]
  exact pair_card (sq_order_two hb) sq_c (order_two_ne hb) c_ne (distinct_bc hb hne)
lemma leftH_plus : Nat.card (gen (projected bp) leftI)=12 := by
  rw [card_leftH bp order_bp (by rw [ord_abp]; decide),ord_abp]
lemma leftH_minus : Nat.card (gen (projected bm) leftI)=6 := by
  rw [card_leftH bm order_bm (by rw [ord_abm]; decide),ord_abm]
lemma rightH_plus : Nat.card (gen (projected bp) rightI)=14 := by
  rw [card_rightH bp order_bp (by rw [ord_bpc]; decide),ord_bpc]
lemma rightH_minus : Nat.card (gen (projected bm) rightI)=14 := by
  rw [card_rightH bm order_bm (by rw [ord_bmc]; decide),ord_bmc]
lemma lift_left_ne (b:H) : lifted b 0≠lifted b 1 := by
  rw [lift0,lift1]; exact fun e=>j_ne (congrArg Prod.snd e)
lemma lift_right_ne (b:H) : lifted b 1≠lifted b 2 := by
  rw [lift1,lift2]; exact fun e=>j_ne ((congrArg Prod.snd e).symm)
lemma card_leftG (b:H) (hb:orderOf b=2) :
    Nat.card (gen (lifted b) leftI)=2*orderOf (lifted b 0 * lifted b 1) := by
  rw [gen_pair]
  exact pair_card ((lift_inv b hb 0).1) ((lift_inv b hb 1).1)
    ((lift_inv b hb 0).2) ((lift_inv b hb 1).2) (lift_left_ne b)
lemma card_rightG (b:H) (hb:orderOf b=2) :
    Nat.card (gen (lifted b) rightI)=2*orderOf (lifted b 1 * lifted b 2) := by
  rw [gen_pair]
  exact pair_card ((lift_inv b hb 1).1) ((lift_inv b hb 2).1)
    ((lift_inv b hb 1).2) ((lift_inv b hb 2).2) (lift_right_ne b)
lemma leftG_plus : Nat.card (gen rp leftI)=12 := by
  rw [card_leftG bp order_bp,rp_left]
lemma leftG_minus : Nat.card (gen rm leftI)=12 := by
  rw [card_leftG bm order_bm,rm_left]
lemma rightG_plus : Nat.card (gen rp rightI)=28 := by
  rw [card_rightG bp order_bp,rp_right]
lemma rightG_minus : Nat.card (gen rm rightI)=28 := by
  rw [card_rightG bm order_bm,rm_right]
lemma projected_inter (b:H) (hb:orderOf b=2)
    (hL:Nat.card (gen (projected b) leftI)=6 ∨ Nat.card (gen (projected b) leftI)=12)
    (hR:Nat.card (gen (projected b) rightI)=14) :
    gen (projected b) leftI ⊓ gen (projected b) rightI=gen (projected b) middleI := by
  let L := gen (projected b) leftI
  let R := gen (projected b) rightI
  let M := gen (projected b) middleI
  have hm : M≤L⊓R := le_inf (gen_mono middle_left) (gen_mono middle_right)
  have hc : Nat.card M=2 := by
    change Nat.card (gen (projected b) {1})=2
    rw [gen_single,project1,Nat.card_zpowers,hb]
  have dL := Subgroup.card_dvd_of_le (inf_le_left : L⊓R≤L)
  have dR := Subgroup.card_dvd_of_le (inf_le_right : L⊓R≤R)
  have d := Nat.dvd_gcd dL dR
  change Nat.card ↥(L⊓R) ∣ Nat.gcd (Nat.card L) (Nat.card R) at d
  change Nat.card L=6 ∨ Nat.card L=12 at hL
  change Nat.card R=14 at hR
  have d2 : Nat.card ↥(L⊓R)∣2 := by
    rcases hL with h|h
    · simpa [h,hR] using d
    · simpa [h,hR] using d
  have hcard : Nat.card ↥(L⊓R)≤Nat.card M := by
    rw [hc]; exact Nat.le_of_dvd (by decide : 0<2) d2
  exact (Subgroup.eq_of_le_of_card_ge hm hcard).symm
lemma plusH_inter : gen (projected bp) leftI ⊓ gen (projected bp) rightI=gen (projected bp) middleI := projected_inter bp order_bp (Or.inr leftH_plus) rightH_plus
lemma minusH_inter : gen (projected bm) leftI ⊓ gen (projected bm) rightI=gen (projected bm) middleI := projected_inter bm order_bm (Or.inl leftH_minus) rightH_minus
lemma injective_on_of_card_map {A B:Type*} [Group A] [Group B] [Finite A] [Finite B]
    (K:Subgroup A) (f:A→*B) (h:Nat.card (K.map f)=Nat.card K) : Set.InjOn f (K:Set A) := by
  let F : K→K.map f := fun x=>⟨f x,⟨x,x.2,rfl⟩⟩
  have sur : Function.Surjective F := by
    rintro ⟨y,⟨x,hx,rfl⟩⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have inj := ((Nat.bijective_iff_surjective_and_card F).mpr ⟨sur,h.symm⟩).1
  intro x hx y hy hxy
  exact congrArg Subtype.val (inj (Subtype.ext hxy : F ⟨x,hx⟩ = F ⟨y,hy⟩))
lemma plus_left_inj : Set.InjOn fstG (gen rp leftI : Set G) := by
  apply injective_on_of_card_map
  rw [map_lifted,leftH_plus,leftG_plus]
lemma plus_inter : gen rp leftI ⊓ gen rp rightI=gen rp middleI := by
  apply le_antisymm _ (le_inf (gen_mono middle_left) (gen_mono middle_right))
  intro g hg
  have hl : fstG g∈gen (projected bp) leftI := by
    rw [←map_lifted]; exact ⟨g,hg.1,rfl⟩
  have hr : fstG g∈gen (projected bp) rightI := by
    rw [←map_lifted]; exact ⟨g,hg.2,rfl⟩
  have hmid : fstG g∈gen (projected bp) middleI := by
    rw [←plusH_inter]; exact ⟨hl,hr⟩
  change fstG g∈gen (projected bp) {1} at hmid
  rw [gen_single,project1] at hmid
  rcases zpowers_two (sq_order_two order_bp) hmid with h|h
  · have E : g=1 := plus_left_inj hg.1 (Subgroup.one_mem _) (h.trans (map_one fstG).symm)
    rw [E]; exact Subgroup.one_mem _
  · have hm : rp 1∈gen rp middleI := gen_mem (by decide : (1:Fin 3)∈middleI)
    have E : g=rp 1 := plus_left_inj hg.1 (gen_mono middle_left hm) h
    rw [E]; exact hm
lemma minus_not_IP : ¬IP rm := by
  intro ip
  have hl : rm 0∈gen rm leftI := gen_mem (by decide : (0:Fin 3)∈leftI)
  have h1 : rm 1∈gen rm leftI := gen_mem (by decide : (1:Fin 3)∈leftI)
  have h1' : rm 1∈gen rm rightI := gen_mem (by decide : (1:Fin 3)∈rightI)
  have hr : rm 2∈gen rm rightI := gen_mem (by decide : (2:Fin 3)∈rightI)
  have hc1 : central∈gen rm leftI := by
    rw [←minus_left_central]; exact (gen rm leftI).pow_mem ((gen rm leftI).mul_mem hl h1) _
  have hc2 : central∈gen rm rightI := by
    rw [←right_central bm ord_bmc]
    exact (gen rm rightI).pow_mem ((gen rm rightI).mul_mem h1' hr) _
  have hc : central∈gen rm leftI⊓gen rm rightI := ⟨hc1,hc2⟩
  rw [ip leftI rightI,left_right_inter,gen_single] at hc
  rcases zpowers_two (rm_inv 1).1 hc with h|h
  · exact j_ne (congrArg Prod.snd h)
  · exact j_ne (congrArg Prod.snd h)
lemma plus_IP (e:EndInput G) : IP rp := by
  have K : IPon rp (Finset.univ : Finset (Fin 3)) := by
    apply e rp rp_inv (lift_string bp) Finset.univ
      (fun i hi j hj k _ _=>Finset.mem_univ k) 0 2
    · refine ⟨Finset.mem_univ _,Finset.mem_univ _,by decide,?_⟩
      intro k _
      fin_cases k <;> decide
    · rw [show (Finset.univ : Finset (Fin 3)).erase 0=rightI by decide]
      exact IPon_pair rp 1 2 rp_inv (lift_right_ne bp)
    · rw [show (Finset.univ : Finset (Fin 3)).erase 2=leftI by decide]
      exact IPon_pair rp 0 1 rp_inv (lift_left_ne bp)
    · rw [show (Finset.univ : Finset (Fin 3)).erase 0=rightI by decide,
        show (Finset.univ : Finset (Fin 3)).erase 2=leftI by decide,inf_comm,Finset.inter_comm,left_right_inter]
      exact plus_inter
  intro I J; exact K I J (Finset.subset_univ _) (Finset.subset_univ _)
theorem counterexample (e:EndInput G) :
    Generates rp ∧ Generates rm ∧ Inv rp ∧ Inv rm ∧ IsString rp ∧ IsString rm ∧
      SameMarks rp rm ∧ IP rp ∧ ¬IP rm :=
  ⟨rp_generates,rm_generates,rp_inv,rm_inv,lift_string bp,lift_string bm,same_marks,plus_IP e,minus_not_IP⟩
end StringIP
