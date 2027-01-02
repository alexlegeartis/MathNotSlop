import Surplus
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def DownQ (K : Finset α) : Prop := ∀ x∈K,∀ y∈rest α,y≤x → y∈K
def qideals (α : Type*) [Fintype α] [PartialOrder α] : Finset (Finset α) :=
  (rest α).powerset.filter DownQ
def req (K : Finset α) : Finset α := (mins α).filter (fun a=>hasAbove a K)
def opt (K : Finset α) : Finset α := mins α\req K
def lifts (K : Finset α) : Finset (Finset α) := (ideals α).filter (fun I=>I∩rest α=K)
def lift (K S : Finset α) : Finset α := K∪req K∪S

theorem mem_qideals {K : Finset α} : K∈qideals α ↔ K⊆rest α ∧ DownQ K := by simp [qideals]
@[simp] theorem mem_req {K : Finset α} {a : α} : a∈req K ↔ a∈mins α ∧ hasAbove a K := by simp [req]
theorem req_sub (K : Finset α) : req K⊆mins α := Finset.filter_subset _ _
theorem opt_sub (K : Finset α) : opt K⊆mins α := Finset.sdiff_subset
theorem req_opt_disjoint (K : Finset α) : Disjoint (req K) (opt K) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (Finset.mem_sdiff.mp hb).2 ha
theorem opt_card (K : Finset α) : (opt K).card=t α-(req K).card := by
  exact Finset.card_sdiff_of_subset (req_sub K)
theorem req_nonempty {K : Finset α} (hK : K∈qideals α) (h : K.Nonempty) : (req K).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ha,hax⟩ := min_below_rest ((mem_qideals.mp hK).1 hx)
  exact ⟨a,mem_req.mpr ⟨ha,x,hx,hax⟩⟩
theorem req_eq_empty : req (∅ : Finset α)=∅ := by
  ext a; simp [hasAbove]
theorem proj_qideal {I : Finset α} (hI : I∈ideals α) : I∩rest α∈qideals α := by
  refine mem_qideals.mpr ⟨Finset.inter_subset_right,?_⟩
  intro x hx y hy hyx
  exact Finset.mem_inter.mpr ⟨mem_ideals.mp hI x (Finset.mem_inter.mp hx).1 y hyx,hy⟩
theorem rest_of_above {a x : α} (hax : a<x) : x∈rest α := by
  apply mem_rest.mpr
  intro hx; exact hax.ne (mem_mins.mp hx a hax.le)
theorem req_proj {I : Finset α} {a : α} :
    a∈req (I∩rest α) ↔ a∈mins α ∧ hasAbove a I := by
  rw [mem_req]
  constructor
  · rintro ⟨ha,x,hx,hax⟩
    exact ⟨ha,x,(Finset.mem_inter.mp hx).1,hax⟩
  · rintro ⟨ha,x,hx,hax⟩
    exact ⟨ha,x,Finset.mem_inter.mpr ⟨hx,rest_of_above hax⟩,hax⟩

theorem lift_down {K S : Finset α} (hK : K∈qideals α) (hS : S⊆opt K) : Down (lift K S) := by
  have hk := (mem_qideals.mp hK).1
  have hq := (mem_qideals.mp hK).2
  intro x hx y hy
  simp only [lift,Finset.mem_union,or_assoc] at hx ⊢
  rcases hx with hx|hx|hx
  · by_cases hm : y∈mins α
    · have hne : y≠x := fun h=>mem_rest.mp (hk hx) (h ▸ hm)
      exact Or.inr (Or.inl (mem_req.mpr ⟨hm,x,hx,lt_of_le_of_ne hy hne⟩))
    · exact Or.inl (hq x hx y (mem_rest.mpr hm) hy)
  · have eq := mem_mins.mp (req_sub K hx) y hy
    exact Or.inr (Or.inl (eq.symm ▸ hx))
  · have eq := mem_mins.mp (opt_sub K (hS hx)) y hy
    exact Or.inr (Or.inr (eq.symm ▸ hx))

theorem lift_proj {K S : Finset α} (hK : K∈qideals α) (hS : S⊆opt K) :
    lift K S∩rest α=K := by
  have hk := (mem_qideals.mp hK).1
  ext a
  simp only [lift,Finset.mem_inter,Finset.mem_union,or_assoc]
  constructor
  · rintro ⟨ha,hr⟩
    rcases ha with ha|ha|ha
    · exact ha
    · exact False.elim (mem_rest.mp hr (req_sub K ha))
    · exact False.elim (mem_rest.mp hr (opt_sub K (hS ha)))
  · intro ha
    exact ⟨Or.inl ha,hk ha⟩

theorem req_subset_of_proj {K I : Finset α} (hI : I∈lifts K) : req K⊆I := by
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hI
  intro a ha
  obtain ⟨hm,x,hx,hax⟩ := mem_req.mp ha
  have hxI : x∈I := (Finset.mem_inter.mp (hp.symm ▸ hx)).1
  exact mem_ideals.mp hi x hxI a hax.le

theorem lift_inverse {K S : Finset α} (hK : K∈qideals α) (hS : S⊆opt K) :
    lift K S∩opt K=S := by
  have hk := (mem_qideals.mp hK).1
  ext a
  simp only [lift,Finset.mem_inter,Finset.mem_union,or_assoc]
  constructor
  · rintro ⟨ha,hopt⟩
    rcases ha with ha|ha|ha
    · exact False.elim (mem_rest.mp (hk ha) (opt_sub K hopt))
    · exact False.elim ((Finset.mem_sdiff.mp hopt).2 ha)
    · exact ha
  · intro ha
    exact ⟨Or.inr (Or.inr ha),hS ha⟩

theorem lift_surj {K I : Finset α} (hI : I∈lifts K) :
    lift K (I∩opt K)=I := by
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hI
  ext a
  simp only [lift,Finset.mem_inter,Finset.mem_union,or_assoc]
  constructor
  · rintro (ha|ha|⟨ha,_⟩)
    · exact (Finset.mem_inter.mp (hp.symm ▸ ha)).1
    · exact req_subset_of_proj hI ha
    · exact ha
  · intro ha
    by_cases hmin : a∈mins α
    · by_cases hreq : a∈req K
      · exact Or.inr (Or.inl hreq)
      · exact Or.inr (Or.inr ⟨ha,Finset.mem_sdiff.mpr ⟨hmin,hreq⟩⟩)
    · exact Or.inl (hp ▸ Finset.mem_inter.mpr ⟨ha,mem_rest.mpr hmin⟩)

theorem lift_card {K : Finset α} (hK : K∈qideals α) :
    (lifts K).card=2^(t α-(req K).card) := by
  rw [←opt_card,←Finset.card_powerset]
  symm
  refine Finset.card_bij' (fun S _=>lift K S) (fun I _=>I∩opt K) ?_ ?_ ?_ ?_
  · intro S hS
    have hs := Finset.mem_powerset.mp hS
    exact Finset.mem_filter.mpr ⟨mem_ideals.mpr (lift_down hK hs),lift_proj hK hs⟩
  · intro I hI
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro S hS; exact lift_inverse hK (Finset.mem_powerset.mp hS)
  · intro I hI; exact lift_surj hI

-- All ideal fibers indexed by their exact nonminimal part.
theorem sum_fibers {β : Type*} [AddCommMonoid β] (f : Finset α→β) :
    ∑ I∈ideals α,f I=∑ K∈qideals α,∑ I∈lifts K,f I := by
  classical
  exact (Finset.sum_fiberwise_of_maps_to (s:=ideals α) (t:=qideals α)
    (g:=fun I=>I∩rest α) (fun I hI=>proj_qideal hI) f).symm

theorem count_lifts : countI α=∑ K∈qideals α,2^(t α-(req K).card) := by
  have h := sum_fibers (α:=α) (fun _=> (1:ℕ))
  have h' : (ideals α).card=∑ K∈qideals α,(lifts K).card := by simpa using h
  unfold countI
  rw [h']
  exact Finset.sum_congr rfl fun K hK=>lift_card hK

theorem surplus_lifts :
    (∑ a∈mins α,delta a)=∑ K∈qideals α,((req K).card:ℤ)*2^(t α-(req K).card) := by
  calc
    _ = ∑ a∈mins α,∑ I∈ideals α, if hasAbove a I then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [delta_card ha]
      simp [excess,Finset.sum_filter]
    _ = ∑ I∈ideals α,∑ a∈mins α,if hasAbove a I then (1:ℤ) else 0 := by rw [Finset.sum_comm]
    _ = ∑ I∈ideals α,((req (I∩rest α)).card:ℤ) := by
      apply Finset.sum_congr rfl
      intro I hI
      have he : req (I∩rest α)= (mins α).filter (hasAbove · I) := by
        ext a; rw [req_proj,Finset.mem_filter]
      rw [he,←Finset.sum_filter]
      simp
    _ = ∑ K∈qideals α,∑ I∈lifts K,((req (I∩rest α)).card:ℤ) := sum_fibers _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro K hK
      calc
        _ = ∑ _I∈lifts K,((req K).card:ℤ) := by
          apply Finset.sum_congr rfl
          intro I hI
          rw [(Finset.mem_filter.mp hI).2]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,lift_card hK,Nat.cast_pow]; push_cast; ring

end DS
