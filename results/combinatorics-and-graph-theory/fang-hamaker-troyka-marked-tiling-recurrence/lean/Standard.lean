import Restrict
import Mathlib.Tactic.FinCases

namespace FHT
open Finset
noncomputable section

/-- Order-preserving standardization of any surviving ordered subset,
with no alteration of the partner relation. -/
def activeRank {n m : ℕ} (s : State n) (h : s.active.card = m) : Fin m ≃o s.active :=
  s.active.orderIsoOfFin h

def stdAt {n m : ℕ} (s : State n) (h : s.active.card = m) : Inv m := by
  let e := activeRank s h
  let f : Fin m → Fin m := fun i =>
    e.symm ⟨s.perm.1 (e i).val,s.closed _ (e i).property⟩
  refine ⟨f,?_⟩
  intro i
  have he : e (f i) = ⟨s.perm.1 (e i).val,s.closed _ (e i).property⟩ :=
    e.apply_symm_apply _
  have he' : (e (f i)).val = s.perm.1 (e i).val := congrArg Subtype.val he
  apply e.injective
  change e (f (f i)) = e i
  change e (e.symm ⟨s.perm.1 (e (f i)).val,_⟩) = e i
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change s.perm.1 (e (f i)).val = (e i).val
  rw [he',s.perm.2]

def standardize {n : ℕ} (s : State n) : Inv s.active.card := stdAt s rfl

theorem standardization_partner {n m : ℕ} (s : State n) (h : s.active.card=m)
    (i : Fin m) :
    (activeRank s h ((stdAt s h).1 i)).val =
      s.perm.1 (activeRank s h i).val := by
  change (activeRank s h ((activeRank s h).symm ⟨s.perm.1 (activeRank s h i).val,_⟩)).val = _
  rw [(activeRank s h).apply_symm_apply]

/-- In a standardized active set, adjacent endpoints are exactly
consecutive ranks. This checks the source's contraction proviso explicitly. -/
theorem adjacent_iff_consecutive {n m : ℕ} (s : State n) (h : s.active.card=m)
    (i j : Fin m) :
    Adjacent s (activeRank s h i).val (activeRank s h j).val ↔ j.val=i.val+1 := by
  let e := activeRank s h
  constructor
  · intro ha
    have hij : i<j := e.lt_iff_lt.mp ha.1
    by_contra hne
    have hl : i.val+1<j.val := by
      change i.val<j.val at hij
      omega
    let r : Fin m := ⟨i.val+1,by have := j.isLt; omega⟩
    have hir : i<r := by change i.val < i.val + 1; omega
    have hrj : r<j := hl
    exact ha.2 (e r).val (e r).property ⟨e.strictMono hir,e.strictMono hrj⟩
  · intro hcon
    have hij : i<j := by change i.val<j.val; omega
    refine ⟨e.strictMono hij,?_⟩
    intro x hx hh
    obtain ⟨r, hr⟩ := e.surjective ⟨x,hx⟩
    have hr' : (e r).val = x := congrArg Subtype.val hr
    change (e i).val < x ∧ x < (e j).val at hh
    rw [← hr'] at hh
    have h1 : i<r := e.lt_iff_lt.mp hh.1
    have h2 : r<j := e.lt_iff_lt.mp hh.2
    change i.val<r.val at h1
    change r.val<j.val at h2
    omega

/-- Starting with the entire ordered ground set, standardization is the
original involution, not a distinct coordinate permutation. -/
theorem standardization_initial {n : ℕ} (p : Inv n)
    (h : (initial p).active.card=n) : stdAt (initial p) h = p := by
  have he : (fun i => (activeRank (initial p) h i).val) = (fun i : Fin n => i) := by
    symm
    exact Finset.orderEmbOfFin_unique h (fun i => Finset.mem_univ _)
      (fun _ _ hlt => hlt)
  have he' : ∀ i : Fin n, (activeRank (initial p) h i).val = i := congrFun he
  apply Subtype.ext
  funext i
  have hh := standardization_partner (initial p) h i
  rw [he' ((stdAt (initial p) h).1 i), he' i] at hh
  exact hh

/-- The literal permutation 132 from zero-based positions 0,1,2. -/
def perm132 : Inv 3 :=
  ⟨Equiv.swap 1 2, Equiv.swap_apply_self 1 2⟩

@[simp] theorem perm132_zero : perm132.1 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
@[simp] theorem perm132_one : perm132.1 1 = 2 := Equiv.swap_apply_left _ _
@[simp] theorem perm132_two : perm132.1 2 = 1 := Equiv.swap_apply_right _ _

def Standard132 {n : ℕ} (s : State n) : Prop :=
  ∃ h : s.active.card = 3, stdAt s h = perm132

def triple {n : ℕ} (x y z : Fin n) (i : Fin 3) : Fin n :=
  if i.val=0 then x else if i.val=1 then y else z

theorem triple_mono {n : ℕ} (x y z : Fin n) (hxy : x<y) (hyz : y<z) :
    StrictMono (triple x y z) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [triple] at hij ⊢
  all_goals first | exact hxy | exact hyz | exact lt_trans hxy hyz | omega

theorem triple_mem {n : ℕ} (x y z : Fin n) (i : Fin 3) :
    triple x y z i ∈ ({x,y,z} : Finset (Fin n)) := by
  fin_cases i <;> simp [triple]

theorem standardization132_iff {n : ℕ} (s : State n) : Pattern132 s ↔ Standard132 s := by
  classical
  constructor
  · rintro ⟨x,y,z,hxy,hyz,hs,hx,hy⟩
    have hc : s.active.card=3 := by
      rw [hs]
      simp [ne_of_lt hxy,ne_of_lt hyz,ne_of_lt (lt_trans hxy hyz)]
    have he : (fun i => (activeRank s hc i).val) = triple x y z := by
      symm
      exact Finset.orderEmbOfFin_unique hc (fun i => by rw [hs]; exact triple_mem x y z i)
        (triple_mono x y z hxy hyz)
    have h0 : (activeRank s hc 0).val=x := by simpa [triple] using congrFun he 0
    have h1 : (activeRank s hc 1).val=y := by simpa [triple] using congrFun he 1
    have h2 : (activeRank s hc 2).val=z := by simpa [triple] using congrFun he 2
    have hz : s.perm.1 z = y := by rw [← hy,s.perm.2]
    refine ⟨hc,Subtype.ext ?_⟩
    funext j
    have hj := standardization_partner s hc j
    apply (activeRank s hc).injective
    apply Subtype.ext
    rw [hj]
    fin_cases j <;> simp [h0,h1,h2,hx,hy,hz]
  · rintro ⟨hc,hstd⟩
    let x := (activeRank s hc 0).val
    let y := (activeRank s hc 1).val
    let z := (activeRank s hc 2).val
    have hxy : x<y := (activeRank s hc).strictMono (by decide : (0 : Fin 3)<1)
    have hyz : y<z := (activeRank s hc).strictMono (by decide : (1 : Fin 3)<2)
    have hs : s.active = {x,y,z} := by
      ext a
      constructor
      · intro ha
        obtain ⟨i,hi⟩ := (activeRank s hc).surjective ⟨a,ha⟩
        have hi' := congrArg Subtype.val hi
        fin_cases i
        · have hh : x=a := hi'
          exact Finset.mem_insert.mpr (Or.inl hh.symm)
        · have hh : y=a := hi'
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hh.symm)))
        · have hh : z=a := hi'
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hh.symm))))
      · intro ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with e|e|e <;> subst a
        · exact (activeRank s hc 0).property
        · exact (activeRank s hc 1).property
        · exact (activeRank s hc 2).property
    refine ⟨x,y,z,hxy,hyz,hs,?_ ,?_⟩
    · have h := standardization_partner s hc 0
      rw [hstd,perm132_zero] at h
      exact h.symm
    · have h := standardization_partner s hc 1
      rw [hstd,perm132_one] at h
      exact h.symm

theorem literal_IContains132 {n : ℕ} (p : Inv n) :
    IContains132 p ↔ ∃ s : State n,
      Relation.ReflTransGen Step (initial p) s ∧ Standard132 s := by
  constructor
  · rintro ⟨s,h,hs⟩
    exact ⟨s,h,(standardization132_iff s).mp hs⟩
  · rintro ⟨s,h,hs⟩
    exact ⟨s,h,(standardization132_iff s).mpr hs⟩

end
end FHT
