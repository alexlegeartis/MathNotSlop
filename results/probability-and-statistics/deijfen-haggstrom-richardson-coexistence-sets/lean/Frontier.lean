module
public import Base
public import Mathlib.Data.Finset.Max
@[expose] public section
open Finset
namespace DH
abbrev Colors := ℕ→ℕ→Bool

def tested (n i : ℕ) : Prop := n%3=1 ∧ (i=0 ∨ i=testSide (n/3))

/-- The two endpoint update properties that follow from an actual
isolated layer race. No assumption is made about late success yet. -/
structure Rules (F : Colors) (N : ℕ) : Prop where
  untouched : ∀ n≥N,∀ i≤active (n+1), ¬tested n i →
    F (n+1) i=F n (if i≤active n then i else 0)
  same : ∀ r, N≤3*r+1 → F (3*r+1) 0=F (3*r+1) (testSide r) →
    F (3*r+2) 0=F (3*r+1) 0 ∧ F (3*r+2) (testSide r)=F (3*r+1) 0

theorem test_repr {n i : ℕ} (h : tested n i) :
    ∃ r, n=3*r+1 ∧ (i=0 ∨ i=testSide r) := by
  refine ⟨n/3,by unfold tested at h; omega,h.2⟩
theorem test_exists_old (r : ℕ) : testSide r≤active (3*r+1) := by
  rw [active_birth,←active_test]
  exact testSide_le r

theorem mismatch_prev {F : Colors} {N n i : ℕ} (hR : Rules F N) (hn : N≤n)
    (hi : i≤active (n+1)) (hmain : F (n+1) 0=F n 0)
    (hm : F (n+1) i≠F (n+1) 0) : i≤active n ∧ F n i≠F n 0 := by
  by_cases ht : tested n i
  · obtain ⟨r,rfl,hr⟩ := test_repr ht
    rcases hr with rfl|rfl
    · contradiction
    · refine ⟨test_exists_old _,?_⟩
      intro he
      have hh := hR.same r hn he.symm
      exact hm (hh.2.trans hh.1.symm)
  · have hh := hR.untouched n hn i hi ht
    by_cases h : i≤active n
    · simp [h] at hh
      exact ⟨h,fun he=>hm (hh.trans (he.trans hmain.symm))⟩
    · simp [h] at hh
      exact False.elim (hm (hh.trans hmain.symm))

theorem main_stable {F : Colors} {N : ℕ}
    (h : ∀ n≥N,F n 0=true→F (n+1) 0=true) :
    ∃ M≥N,∃ c : Bool, ∀ n≥M,F n 0=c := by
  by_cases ht : ∃ n≥N,F n 0=true
  · obtain ⟨M,hM,he⟩ := ht
    refine ⟨M,hM,true,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simpa
    | succ k ih =>
      have hh := h (M+k) (by omega) (ih (by omega))
      exact hh
  · refine ⟨N,le_rfl,false,?_⟩
    intro n hn
    cases he : F n 0
    · rfl
    · exact False.elim (ht ⟨n,hn,he⟩)

theorem mismatch_at_initial {F : Colors} {N M n : ℕ} (hR : Rules F N)
    (hM : N≤M) (c : Bool) (hc : ∀ k≥M,F k 0=c) (hn : M≤n)
    {i : ℕ} (hi : i≤active n) (hm : F n i≠c) :
    i≤active M ∧ F M i≠c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using And.intro hi hm
  | succ k ih =>
    have hmain : F (M+k+1) 0=F (M+k) 0 := (hc _ (by omega)).trans (hc _ (by omega)).symm
    have hmi : F (M+k+1) i≠F (M+k+1) 0 := by rw [hc _ (by omega)]; exact hm
    have hh := mismatch_prev hR (n:=M+k) (by omega) hi hmain hmi
    apply ih (by omega) hh.1
    rw [←hc (M+k) (by omega)]
    exact hh.2

/-- Fixed-side elimination once its test is late enough. If the main
keeps its color across that test, then both tested endpoints agree. -/
def LateKill (F : Colors) : Prop :=
  ∀ i>0,∃ N,∀ r, N≤3*r+1 → testSide r=i →
    F (3*r+2) 0=F (3*r+1) 0 → F (3*r+2) i=F (3*r+2) 0

theorem eventual_mono {F : Colors} {N : ℕ} (hR : Rules F N)
    (hperm : ∀ n≥N,F n 0=true→F (n+1) 0=true)
    (hkill : LateKill F) :
    ∃ M≥N,∀ n≥M,∀ i≤active n,F n i=F n 0 := by
  classical
  obtain ⟨M,hMN,c,hc⟩ := main_stable hperm
  have he (i : ℕ) : ∃ K≥M, ∀ n≥K, i≤active n → F n i=c := by
    by_cases hzero : i=0
    · exact ⟨M,le_rfl,fun n hn _=>by simpa [hzero] using hc n hn⟩
    · obtain ⟨J,hJ⟩ := hkill i (Nat.pos_of_ne_zero hzero)
      obtain ⟨r,hr,hri⟩ := test_late (Nat.pos_of_ne_zero hzero) (max M J)
      have hrM : M≤3*r+1 := (le_max_left _ _).trans hr
      have hrJ : J≤3*r+1 := (le_max_right _ _).trans hr
      let K := 3*r+2
      have hK : M≤K := by omega
      have hmain : F K 0=F (3*r+1) 0 := (hc _ hK).trans (hc _ hrM).symm
      have hnow := (hJ r hrJ hri hmain).trans (hc _ hK)
      refine ⟨K,hK,?_⟩
      intro n hn hi
      by_contra hm
      exact (mismatch_at_initial hR (hMN.trans hK) c (fun k hk=>hc k (hK.trans hk)) hn hi hm).2 hnow
  choose K hK hval using he
  let S := (Finset.range (active M+1)).image K
  let J := M+∑ k∈S,k
  have hJM : M≤J := by dsimp [J]; omega
  have hb (i : ℕ) (hi : i≤active M) : K i≤J := by
    have hm : K i∈S := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
    have hh := Finset.single_le_sum (f:=id) (fun k _=>Nat.zero_le k) hm
    simp only [id_eq] at hh
    dsimp [J]
    omega
  refine ⟨J,hMN.trans hJM,?_⟩
  intro n hn i hi
  rw [hc _ (hJM.trans hn)]
  by_contra hm
  have hh := mismatch_at_initial hR hMN c hc (hJM.trans hn) hi hm
  exact hm (hval i n ((hb i hh.1).trans hn) hi)

/-- Target side i has type 2; every other endpoint has type 1, for
arbitrarily large frontiers, when all tests of i preserve both. -/
def Pattern (F : Colors) (n i : ℕ) : Prop :=
  ∀ j≤active n,F n j=(j==i)
def KeepTarget (F : Colors) (i N : ℕ) : Prop :=
  ∀ r, N≤3*r+1 → testSide r=i → F (3*r+1) 0=false →
    F (3*r+1) i=true → F (3*r+2) 0=false ∧ F (3*r+2) i=true

theorem pattern_step {F : Colors} {N n i : ℕ} (hR : Rules F N)
    (hn : N≤n) (hi : 0<i) (hia : i≤active n) (hp : Pattern F n i)
    (hk : KeepTarget F i N) : Pattern F (n+1) i := by
  intro j hj
  have hm : F n 0=false := by simp [hp 0 (Nat.zero_le _),Ne.symm (ne_of_gt hi)]
  by_cases ht : tested n j
  · obtain ⟨r,rfl,hr⟩ := test_repr ht
    by_cases he : testSide r=i
    · have hside : F (3*r+1) i=true := by simp [hp i hia]
      obtain ⟨hm',hi'⟩ := hk r hn he hm hside
      rcases hr with rfl|rfl
      · simp [hm',Ne.symm (ne_of_gt hi)]
      · simp [hi',he]
    · have hside : F (3*r+1) (testSide r)=false := by simp [hp _ (test_exists_old r),he]
      obtain ⟨hm',hs'⟩ := hR.same r hn (hm.trans hside.symm)
      rw [hm] at hm' hs'
      rcases hr with rfl|rfl
      · simp [hm',Ne.symm (ne_of_gt hi)]
      · simp [hs',he]
  · have hh := hR.untouched n hn j hj ht
    by_cases ho : j≤active n
    · rw [if_pos ho] at hh
      exact hh.trans (hp j ho)
    · have hne : j≠i := by omega
      rw [if_neg ho,hm] at hh
      simpa [beq_eq_false_iff_ne.mpr hne] using hh

theorem pattern_forever {F : Colors} {N i : ℕ} (hR : Rules F N) (hi : 0<i)
    (hia : i≤active N) (hp : Pattern F N i) (hk : KeepTarget F i N) :
    ∀ n≥N, Pattern F n i := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa
  | succ k ih =>
    exact pattern_step (n:=N+k) hR (by omega) hi (hia.trans (active_mono (Nat.le_add_right _ _))) (ih (by omega)) hk

#print axioms DH.eventual_mono
#print axioms DH.pattern_forever
end DH
