import Outer
open Set Function TopologicalSpace
namespace FGP
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
  {r : ℕ} [NeZero r] {B : Set Y} {H : Y → Y} {G : Z → Z}
lemma outer_dvd (q : ZMod r → Y → Z) (cq : ∀ j, Continuous (q j))
    (step : ∀ j x, G (q j x) = q (j+1) (H x)) (inj : Injective G)
    (dense : DensePowers B H) (hs : Surjective H)
    (cover : ∀ z, ∃ j x, q j x = z)
    (glue : ∀ j k x, x ∈ B → q j x = q k x)
    (orbit : ∀ x, ∃ u, FullOrbit H u ∧ u 0 = x)
    {L : Set Z} (cl : IsCompact L) {k : ℕ} (hk : 0 < k)
    (ret : IsPeriodicPt (fun A : Set Z => G '' A) k L)
    (external : ∃ i y, y ∉ B ∧ q i y ∈ L) :
    minimalPeriod (fun A : Set Z => G '' A) L ∣ r := by
  have fill (j : ZMod r) (x : Y) (hx : x ∉ B) (hit : q j x ∈ L) :
      range (q j) ⊆ L := by
    obtain ⟨u,hu,e⟩ := orbit x
    exact fill_copy q cq step inj dense cl hk ret j u hu (by rwa [e]) (by rwa [e])
  have pick (z : Z) (hz : z ∈ L) : ∃ j x, q j x = z ∧ range (q j) ⊆ L := by
    obtain ⟨j,x,rfl⟩ := cover z
    by_cases h : x ∈ B
    · obtain ⟨i,y,hy,hiy⟩ := external
      exact ⟨i,x,glue i j x h,fill i y hy hiy⟩
    exact ⟨j,x,rfl,fill j x h hz⟩
  apply IsPeriodicPt.minimalPeriod_dvd
  change (fun A : Set Z => G '' A)^[r] L = L
  rw [image_iter]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨j,x,rfl,sub⟩ := pick w hw
    rw [copy_iter q step,ZMod.natCast_self,add_zero]
    exact sub ⟨_,rfl⟩
  · intro hz
    obtain ⟨j,x,rfl,sub⟩ := pick z hz
    obtain ⟨y,rfl⟩ := hs.iterate r x
    refine ⟨q j y,sub ⟨y,rfl⟩,?_⟩
    rw [copy_iter q step,ZMod.natCast_self,add_zero]
end FGP
