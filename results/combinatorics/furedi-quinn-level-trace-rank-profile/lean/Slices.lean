import Model
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

lemma strong_slice0 (U : Fam α) (x : α) :
    slice0 (strong U) x=strong (slice0 U x) ∪ strong (slice1 U x) := by
  ext d
  simp only [mem_slice0,mem_strong,mem_union,cube_s0,cube_s1]
  constructor
  · rintro ⟨⟨a,ha⟩,hd⟩
    by_cases hx : x∈a
    · exact Or.inr ⟨a.erase x,by rwa [insert_erase hx],notMem_erase _ _,hd⟩
    · exact Or.inl ⟨a,ha,hx,hd⟩
  · rintro (⟨a,ha,_,hd⟩|⟨a,ha,_,hd⟩)
    · exact ⟨⟨a,ha⟩,hd⟩
    · exact ⟨⟨insert x a,ha⟩,hd⟩

lemma strong_slice1 (U : Fam α) (x : α) :
    slice1 (strong U) x=strong (slice0 U x ∩ slice1 U x) := by
  ext d
  simp only [mem_slice1,mem_strong]
  constructor
  · rintro ⟨⟨a,ha⟩,hd⟩
    exact ⟨a,(cube_free hd).mpr ha⟩
  · rintro ⟨a,ha⟩
    have H := cube_s0.mp ((cube_inter.mp ha).1)
    exact ⟨⟨a,(cube_free H.2.2).mp ha⟩,H.2.2⟩

lemma strong_card_slice (U : Fam α) (x : α) :
    (strong U).card=(strong (slice0 U x)∪strong (slice1 U x)).card+
      (strong (slice0 U x∩slice1 U x)).card := by
  rw [← strong_slice0,← strong_slice1,add_comm,card_memberSubfamily_add_card_nonMemberSubfamily]

lemma strong_inter_sub (A B : Fam α) : strong (A∩B)⊆strong A∩strong B := by
  intro d hd
  exact mem_inter.mpr ⟨strong_mono inter_subset_left hd,strong_mono inter_subset_right hd⟩

lemma strong_empty : strong (∅ : Fam α)=∅ := by
  ext d
  simp only [mem_strong,notMem_empty,iff_false]
  exact fun ⟨a,ha⟩=>notMem_empty a (cube_bottom ha)

lemma strong_singleton_empty : strong ({∅} : Fam α)={∅} := by
  ext d
  constructor
  · intro hd
    obtain ⟨a,ha⟩ := mem_strong.mp hd
    simpa using (subset_empty.mp (show d⊆∅ from by
      have ht := mem_singleton.mp (cube_top ha)
      simpa [ht] using (subset_union_right : d⊆a∪d)))
  · intro hd
    rw [mem_singleton.mp hd]
    exact empty_mem_strong.mpr ⟨∅,mem_singleton_self _⟩

lemma strong_lower (U : Fam α) : (strong U).card≤U.card := by
  refine memberFamily_induction_on U ?_ ?_ ?_
  · simp [strong_empty]
  · simp [strong_singleton_empty]
  · intro x U ih0 ih1
    change (strong (slice0 U x)).card ≤ (slice0 U x).card at ih0
    change (strong (slice1 U x)).card ≤ (slice1 U x).card at ih1
    have H := card_le_card (strong_inter_sub (slice0 U x) (slice1 U x))
    rw [strong_card_slice U x,← card_memberSubfamily_add_card_nonMemberSubfamily x U]
    change (strong (slice0 U x) ∪ strong (slice1 U x)).card + (strong (slice0 U x ∩ slice1 U x)).card ≤ (slice1 U x).card + (slice0 U x).card
    have E := card_union_add_card_inter (strong (slice0 U x)) (strong (slice1 U x))
    omega

lemma weak_s0 (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    U.Shatters d ↔ (slice0 U x ∪ slice1 U x).Shatters d := by
  constructor
  · intro H s hs
    obtain ⟨a,ha,hda⟩ := H hs
    by_cases hxa : x∈a
    · refine ⟨a.erase x,mem_union.mpr (Or.inr (mem_slice1.mpr ⟨by rwa [insert_erase hxa],notMem_erase _ _⟩)),?_⟩
      have E : d∩a.erase x=d∩a := by ext y; by_cases hy:y=x <;> simp [hy,hx]
      exact E.trans hda
    · exact ⟨a,mem_union.mpr (Or.inl (mem_slice0.mpr ⟨ha,hxa⟩)),hda⟩
  · intro H s hs
    obtain ⟨a,ha,hda⟩ := H hs
    rcases mem_union.mp ha with ha|ha
    · exact ⟨a,(mem_slice0.mp ha).1,hda⟩
    · refine ⟨insert x a,(mem_slice1.mp ha).1,?_⟩
      simpa [inter_insert_of_notMem hx] using hda

lemma weak_s1 (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    U.Shatters (insert x d) ↔ (slice0 U x).Shatters d ∧ (slice1 U x).Shatters d := by
  constructor
  · intro H
    constructor
    · intro s hs
      obtain ⟨a,ha,he⟩ := H (hs.trans (subset_insert _ _))
      have hxa : x∉a := by
        intro h
        have hh : x∈insert x d∩a := mem_inter.mpr ⟨mem_insert_self _ _,h⟩
        rw [he] at hh
        exact hx (hs hh)
      exact ⟨a,mem_slice0.mpr ⟨ha,hxa⟩,by simpa [insert_inter_of_notMem hxa] using he⟩
    · intro s hs
      obtain ⟨a,ha,he⟩ := H (insert_subset_insert x hs)
      have hxa : x∈a := mem_inter.mp (he ▸ mem_insert_self x s : x∈insert x d∩a) |>.2
      refine ⟨a.erase x,mem_slice1.mpr ⟨by rwa [insert_erase hxa],notMem_erase _ _⟩,?_⟩
      ext y
      by_cases hy:y=x
      · subst y; simp [hx,notMem_mono hs hx]
      · have E := congrArg (fun z : Finset α => y∈z) he
        simpa [hy] using E
  · rintro ⟨A,B⟩ s hs
    by_cases hxs : x∈s
    · have hsd : s.erase x⊆d := by
        intro y hy
        exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      obtain ⟨a,ha,he⟩ := B hsd
      refine ⟨insert x a,(mem_slice1.mp ha).1,?_⟩
      rw [← insert_inter_distrib,he,insert_erase hxs]
    · have hsd : s⊆d := fun y hy=>(mem_insert.mp (hs hy)).resolve_left (fun H=>hxs (H ▸ hy))
      obtain ⟨a,ha,he⟩ := A hsd
      exact ⟨a,(mem_slice0.mp ha).1,by simpa [insert_inter_of_notMem (mem_slice0.mp ha).2] using he⟩

lemma weak_slice0 (U : Fam α) (x : α) :
    slice0 U.shatterer x=(slice0 U x∪slice1 U x).shatterer := by
  ext d
  simp only [mem_slice0,mem_shatterer]
  constructor
  · rintro ⟨H,hx⟩
    exact (weak_s0 U x d hx).mp H
  · intro H
    obtain ⟨a,ha,hda⟩ := H.exists_superset
    have ha' : x∉a := by
      rcases mem_union.mp ha with h|h
      · exact (mem_slice0.mp h).2
      · exact (mem_slice1.mp h).2
    have hx := notMem_mono hda ha'
    exact ⟨(weak_s0 U x d hx).mpr H,hx⟩

lemma weak_slice1 (U : Fam α) (x : α) :
    slice1 U.shatterer x=(slice0 U x).shatterer∩(slice1 U x).shatterer := by
  ext d
  simp only [mem_slice1,mem_shatterer,mem_inter]
  constructor
  · rintro ⟨H,hx⟩
    exact (weak_s1 U x d hx).mp H
  · intro H
    obtain ⟨a,ha,hda⟩ := H.1.exists_superset
    have hx:=notMem_mono hda (mem_slice0.mp ha).2
    exact ⟨(weak_s1 U x d hx).mpr H,hx⟩

end
end FQ
