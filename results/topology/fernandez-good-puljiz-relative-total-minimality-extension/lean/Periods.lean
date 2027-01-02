import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
open Set Function
namespace FGP
def PeriodSet {Z : Type*} [TopologicalSpace Z] (F : Z → Z) : Set ℕ :=
  {k | 0 < k ∧ ∃ L : Set Z, L.Nonempty ∧ IsCompact L ∧
    Function.minimalPeriod (fun L : Set Z => F '' L) L = k}
variable {Z : Type*} [TopologicalSpace Z] {F : Z → Z}
lemma image_iter (F : Z → Z) (L : Set Z) (n : ℕ) :
    (fun A : Set Z => F '' A)^[n] L = F^[n] '' L := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, image_image, iterate_succ']; rfl
lemma cycle_divisors {r : ℕ} [NeZero r] (T : ZMod r → Set Z)
    (compact : ∀ j, IsCompact (T j)) (step : ∀ j, F '' T j = T (j+1))
    (privatePt : ∀ j, ∃ x ∈ T j, ∀ i, x ∈ T i → i = j)
    {d : ℕ} (hd : 0 < d) (dr : d ∣ r) : d ∈ PeriodSet F := by
  let π := ZMod.castHom dr (ZMod d)
  let L := ⋃ j : {j : ZMod r // π j = 0}, T j.val
  have memL (x : Z) : x ∈ L ↔ ∃ j, π j = 0 ∧ x ∈ T j := by
    simp only [L,mem_iUnion,Subtype.exists,exists_prop]
  have shift (n : ℕ) (j : ZMod r) : F^[n] '' T j = T (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ',image_comp,ih,step,Nat.cast_succ,add_assoc]
  have back : IsPeriodicPt (fun A : Set Z => F '' A) d L := by
    change (fun A : Set Z => F '' A)^[d] L = L
    rw [image_iter]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨j,hj,hyj⟩ := (memL y).mp hy
      refine (memL _).mpr ⟨j+d,by simp [hj],?_⟩
      rw [← shift]; exact mem_image_of_mem _ hyj
    · intro hx
      obtain ⟨j,hj,hxj⟩ := (memL x).mp hx
      have hs := shift d (j-d)
      rw [sub_add_cancel] at hs
      obtain ⟨y,hy,e⟩ := (show x ∈ F^[d] '' T (j-d) by rwa [hs])
      exact ⟨y,(memL _).mpr ⟨j-d,by simp [hj],hy⟩,e⟩
  let n := minimalPeriod (fun A : Set Z => F '' A) L
  obtain ⟨w,hw,_⟩ := privatePt 0
  refine ⟨hd,L,⟨w,(memL _).mpr ⟨0,map_zero π,hw⟩⟩,
    isCompact_iUnion (fun j : {j : ZMod r // π j = 0} => compact j.val),Nat.dvd_antisymm back.minimalPeriod_dvd ?_⟩
  change d ∣ n
  have ret : (fun A : Set Z => F '' A)^[n] L = L := isPeriodicPt_minimalPeriod _ _
  rw [image_iter] at ret
  obtain ⟨x,hx,huniq⟩ := privatePt n
  have h0 := shift n 0
  rw [zero_add] at h0
  have ht : T 0 ⊆ L := fun y hy => (memL y).mpr ⟨0,map_zero π,hy⟩
  have xl : x ∈ L := (show F^[n] '' T 0 ⊆ L by
    exact (image_mono ht).trans (le_of_eq ret)) (h0.symm ▸ hx)
  obtain ⟨j,hj,hxj⟩ := (memL x).mp xl
  rw [huniq j hxj,map_natCast] at hj
  exact (ZMod.natCast_eq_zero_iff n d).mp hj
end FGP
