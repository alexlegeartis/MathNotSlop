import Top
open Finset
open scoped BigOperators
namespace Leck
noncomputable section
variable {m n k : ℕ}
local instance : (p : Prop) → Decidable p := Classical.propDecidable

def sole (x : Pt m n k) (c : Coord m n) : Prop := zeros x c.1={c.2}
def blocked (x : Pt m n k) : Finset (Coord m n) :=
  univ.filter (fun c => v x c=k ∨ sole x c)
def allowed (x : Pt m n k) : Finset (Coord m n) := univ \ blocked x
@[simp] lemma mem_blocked (x : Pt m n k) (c : Coord m n) :
    c∈blocked x ↔ v x c=k ∨ sole x c := by simp [blocked]
lemma mem_allowed (x : Pt m n k) (c : Coord m n) :
    c∈allowed x ↔ v x c<k ∧ ∃ i : Fin n, i≠c.2 ∧ v x (c.1,i)=0 := by
  classical
  constructor
  · intro hc
    have h : ¬ (v x c=k ∨ sole x c) := fun h => (mem_sdiff.mp hc).2 ((mem_blocked _ _).mpr h)
    refine ⟨lt_of_le_of_ne (v_le x c) (fun he => h (Or.inl he)),?_⟩
    by_contra hn
    have hz : zeros x c.1={c.2} := by
      obtain ⟨i,hi⟩ := has_zero x c.1
      have he : i=c.2 := by by_contra he; exact hn ⟨i,he,hi⟩
      subst i
      ext j
      constructor
      · intro hj
        have hje : j=c.2 := by
          by_contra hje
          exact hn ⟨j,hje,(mem_zeros _ _ _).mp hj⟩
        simp [hje]
      · intro hj
        have hje := mem_singleton.mp hj
        exact (mem_zeros _ _ _).mpr (hje.symm ▸ hi)
    exact h (Or.inr hz)
  · rintro ⟨hc,i,hi,hz⟩
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hb
    rcases (mem_blocked _ _).mp hb with h|h
    · omega
    · have hmem : i∈zeros x c.1 := (mem_zeros _ _ _).mpr hz
      have he : i=c.2 := mem_singleton.mp (h ▸ hmem)
      exact hi he

/-- Precisely a legal one-coordinate increment. -/
def incPt (x : Pt m n k) (c : Coord m n) (hc : c∈allowed x) : Pt m n k :=
  mkPt (fun d => if d=c then v x c+1 else v x d)
    (by
      intro d
      by_cases h : d=c
      · subst d
        simpa using Nat.succ_le_of_lt ((mem_allowed _ _).mp hc).1
      · simp [h,v_le])
    (by
      intro j
      by_cases hj : j=c.1
      · subst j
        obtain ⟨i,hi,hz⟩ := ((mem_allowed _ _).mp hc).2
        refine ⟨i,?_⟩
        have h : (c.1,i)≠c := fun h => hi (congrArg Prod.snd h)
        simp [h,hz]
      · obtain ⟨i,hi⟩ := has_zero x j
        have h : (j,i)≠c := fun h => hj (congrArg Prod.fst h)
        exact ⟨i,by simp [h,hi]⟩)
@[simp] lemma inc_val (x : Pt m n k) (c : Coord m n) (hc : c∈allowed x) (d : Coord m n) :
    v (incPt x c hc) d=if d=c then v x c+1 else v x d := rfl
lemma inc_le (x : Pt m n k) (c : Coord m n) (hc : c∈allowed x) : leP x (incPt x c hc) := by
  intro d
  by_cases h : d=c
  · subst d; simp
  · simp [h]
lemma inc_rank (x : Pt m n k) (c : Coord m n) (hc : c∈allowed x) : rk (incPt x c hc)=rk x+1 := by
  have H := rank_replace c (x:=incPt x c hc) (y:=x) (by intro d hd; simp [hd])
  simp only [inc_val,if_true] at H
  omega

lemma sum_two_at_most {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→ℕ)
    {a b : ι} (hab : a≠b) : f a+f b≤∑ i,f i := by
  have H := sum_erase_add (s:=univ) (f:=f) (mem_univ a)
  have hb : b∈(univ : Finset ι).erase a := mem_erase.mpr ⟨Ne.symm hab,mem_univ _⟩
  have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hb
  omega

lemma next_surj {x y : Pt m n k} (hxy : leP x y) (hr : rk y=rk x+1) :
    ∃ c, ∃ hc : c∈allowed x, incPt x c hc=y := by
  classical
  obtain ⟨c,hc⟩ := exists_strict hxy (by omega)
  have H := rk_diff hxy
  have hsum : ∑ d, (v y d-v x d)=1 := by omega
  have hdiff := sum_at_most (fun d => v y d-v x d) c
  have hc' : v y c=v x c+1 := by omega
  have hother (d : Coord m n) (hd : d≠c) : v y d=v x d := by
    have hh := sum_two_at_most (fun d => v y d-v x d) hd
    have hle := hxy d
    omega
  have hAllowed : c∈allowed x := by
    apply (mem_allowed _ _).mpr
    refine ⟨by have H := v_le y c; omega,?_⟩
    obtain ⟨i,hi⟩ := has_zero y c.1
    have hne : (c.1,i)≠c := by
      intro he
      rw [he] at hi
      omega
    exact ⟨i,fun he => hne (Prod.ext rfl he), (hother _ hne).symm.trans hi⟩
  refine ⟨c,hAllowed,pt_ext (fun d => ?_)⟩
  by_cases h : d=c
  · subst d; simpa using hc'.symm
  · simpa [h] using (hother d h).symm

/-- Actual rank-(r+1) supersets of x correspond bijectively to its legal
increment coordinates, including when there are no legal moves. -/
def nextEquiv (x : Pt m n k) :
    ↥(allowed x) ≃ ↥(upper rk leP (rk x+1) x) :=
  Equiv.ofBijective
    (fun c => ⟨incPt x c.val c.property,mem_upper.mpr ⟨inc_rank x _ _,inc_le x _ _⟩⟩)
    (by
      constructor
      · intro c d h
        apply Subtype.ext
        by_contra hne
        have he : incPt x c.val c.property=incPt x d.val d.property := congrArg Subtype.val h
        have H := congrArg (fun y : Pt m n k => v y c.val) he
        simp [hne] at H
      · intro y
        have hy := mem_upper.mp y.property
        obtain ⟨c,hc,h⟩ := next_surj hy.2 hy.1
        exact ⟨⟨c,hc⟩,Subtype.ext h⟩)
theorem next_shadow_card (x : Pt m n k) :
    (upper rk leP (rk x+1) x).card=m*n-(blocked x).card := by
  have H := Fintype.card_congr (nextEquiv x)
  rw [Fintype.card_coe,Fintype.card_coe] at H
  rw [allowed,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at H
  exact H.symm

lemma sole_support (x : Pt m n k) (c : Coord m n) (h : sole x c) :
    support x c.1=n-1 := by
  have H := zeros_card x c.1
  rw [h,card_singleton] at H
  have H' := support_le x c.1
  omega

lemma noSat_noBlocked (x : Pt m n k) (hSat : ∀ c, v x c≠k)
    (hSupp : totalSupport x < n-1) : (blocked x).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  rcases (mem_blocked _ _).mp hc with h|h
  · exact hSat c h
  · have H := sum_at_most (support x) c.1
    change support x c.1≤totalSupport x at H
    rw [sole_support x c h] at H
    omega

lemma noSat_atMostOne (x : Pt m n k) (hSat : ∀ c, v x c≠k)
    (hSupp : totalSupport x < 2*(n-1)) : (blocked x).card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ha' : sole x a := ((mem_blocked _ _).mp ha).resolve_left (hSat a)
  have hb' : sole x b := ((mem_blocked _ _).mp hb).resolve_left (hSat b)
  by_cases h : a.1=b.1
  · have hzero : ( {a.2} : Finset (Fin n))={b.2} :=
      ha'.symm.trans (h.symm ▸ hb')
    have he : a.2=b.2 := by simpa using hzero
    exact Prod.ext h he
  · have H := sum_two_at_most (support x) h
    change support x a.1+support x b.1≤totalSupport x at H
    rw [sole_support x a ha',sole_support x b hb'] at H
    omega

#print axioms next_shadow_card
#print axioms noSat_noBlocked
#print axioms noSat_atMostOne
end
end Leck
