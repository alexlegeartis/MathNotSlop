import RatMap
import Blocks

noncomputable section
open Set Polynomial
open scoped Polynomial BigOperators Classical
namespace HB

/-- Classical covering degree and Riemann–Hurwitz on P¹ for the actual
    rational map defined in RatMap. Local degrees are the above root
    multiplicities, not arbitrary supplied numbers. The final field
    is the finite-subset consequence of total ramification 2d−2. -/
structure RH (f : RF) : Prop where
  fiberFinite : ∀ a : Sphere,(fiber f a).Finite
  localPositive : ∀ z,0<localDeg f z
  fiberSum : ∀ a : Sphere, (∑ z∈(fiberFinite a).toFinset,localDeg f z)=dgr f
  ramBound : ∀ S : Finset Sphere,(∑ z∈S, (localDeg f z-1))≤2*dgr f-2

def RHtheorem : Prop := ∀ f : RF,0<dgr f → RH f

def fibersFin (f : RF) (h : RH f) (a : Sphere) : Finset Sphere := (h.fiberFinite a).toFinset
def markFin (f : RF) (h : RH f) (k : ℕ) : Finset Sphere :=
  (marked k).biUnion (fibersFin f h)

theorem mem_fiberFin {f : RF} (h : RH f) {z a : Sphere} :
    z∈fibersFin f h a ↔ sphereVal f z=a := by simp [fibersFin,fiber]

theorem mem_markFin {f : RF} (h : RH f) {z : Sphere} {k : ℕ} :
    z∈markFin f h k ↔ z∈preMark f k := by
  simp only [markFin, Finset.mem_biUnion, mem_fiberFin,preMark,Set.mem_setOf_eq]
  constructor
  · rintro ⟨a,ha,he⟩; simpa [he] using ha
  · intro hm; exact ⟨sphereVal f z,hm,rfl⟩

theorem fin_mark {f : RF} (h : RH f) (k : ℕ) : (preMark f k).Finite := by
  have he : (markFin f h k : Set Sphere)=preMark f k := by
    ext z; exact mem_markFin h
  rw [←he]; exact Finset.finite_toSet _

theorem fiber_disjoint {f : RF} (h : RH f) :
    Pairwise (fun a b : Sphere=>Disjoint (fibersFin f h a) (fibersFin f h b)) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro z ha hb
  exact hab ((mem_fiberFin h).mp ha |>.symm.trans ((mem_fiberFin h).mp hb))

theorem mark_sum {f : RF} (h : RH f) (k : ℕ) :
    ∑ z∈markFin f h k,localDeg f z=(k+1)*dgr f := by
  unfold markFin
  rw [Finset.sum_biUnion (fun _ _ _ _ hne => fiber_disjoint h hne)]
  simp [fibersFin,h.fiberSum,Finset.sum_const,marked_card,nsmul_eq_mul]

theorem ram_sum_card {f : RF} (h : RH f) (S : Finset Sphere) :
    (∑ z∈S, (localDeg f z-1))+S.card = ∑ z∈S,localDeg f z := by
  have hcard : (∑ _z∈S, (1:ℕ))=S.card := by simp
  rw [← hcard,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hp := h.localPositive z
  omega

theorem mark_card_lb {f : RF} (h : RH f) (hd : 0<dgr f) (k : ℕ) (hk : 1≤k) :
    (k-1)*dgr f+2 ≤ (markFin f h k).card := by
  have hs := mark_sum h k
  have hcard := ram_sum_card h (markFin f h k)
  have hr := h.ramBound (markFin f h k)
  rw [Nat.add_mul,one_mul] at hs
  rw [Nat.sub_mul,one_mul]
  have e : dgr f≤k*dgr f := by simpa using Nat.mul_le_mul_right (dgr f) hk
  omega

theorem mark_ncard {f : RF} (h : RH f) (k : ℕ) :
    (preMark f k).ncard=(markFin f h k).card := by
  have he : (markFin f h k : Set Sphere)=preMark f k := by
    ext z; exact mem_markFin h
  rw [←he,Set.ncard_coe_finset]

theorem mark_support_lb {f : RF} (h : RH f) (hd : 0<dgr f) (k : ℕ) (hk : 1≤k)
    {D : Set Sphere} (hD : D.Finite) (hsub : preMark f k⊆D) :
    (k-1)*dgr f+2≤D.ncard := by
  have hh := mark_card_lb h hd k hk
  rw [←mark_ncard h k] at hh
  exact hh.trans (Set.ncard_le_ncard hsub hD)

theorem no_ram_outside {f : RF} (h : RH f) {S : Finset Sphere}
    (hs : (∑ z∈S, (localDeg f z-1))=2*dgr f-2) :
    ∀ z∉S,localDeg f z=1 := by
  intro z hz
  have hr := h.ramBound (insert z S)
  rw [Finset.sum_insert hz,hs] at hr
  have hp := h.localPositive z
  omega

theorem mark_saturates {f : RF} (h : RH f) (hd : 0<dgr f) (k : ℕ) (hk : 1≤k)
    (he : (preMark f k).ncard=(k-1)*dgr f+2) :
    ∀ z∉preMark f k,localDeg f z=1 := by
  intro z hz
  apply no_ram_outside h (S:=markFin f h k)
  · rw [mark_ncard h k] at he
    have hs := mark_sum h k
    have hcard := ram_sum_card h (markFin f h k)
    rw [he] at hcard
    rw [Nat.add_mul,one_mul] at hs
    rw [Nat.sub_mul,one_mul] at hcard
    have e : dgr f≤k*dgr f := by simpa using Nat.mul_le_mul_right (dgr f) hk
    omega
  · exact fun hz'=>hz ((mem_markFin h).mp hz')
end HB
