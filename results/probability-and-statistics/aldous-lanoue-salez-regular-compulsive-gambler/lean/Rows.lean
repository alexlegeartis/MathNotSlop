import Race
open Finset
open scoped BigOperators
namespace ALS

variable {V E Ω : Type} [DecidableEq V] [DecidableEq E] [Fintype Ω]

/-- Physical edge labels are symmetric and uniquely specify the unordered
pair of endpoints (on distinct endpoints). -/
structure Keys (V E : Type) where
  key : V→V→E
  symm : ∀ a b, key a b=key b a
  strict_inj : ∀ {a b c d}, a≠b → c≠d → key a b=key c d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def row (e : Keys V E) (i : V) (S : Finset V) : Finset E := S.image (e.key i)

def rowWin (e : Keys V E) (t : E→ℕ) (i : V) (K B : Finset V) : Prop :=
  race t (row e i K) (row e i B)

theorem rowWin_iff (e : Keys V E) (t : E→ℕ) (i : V) (K B : Finset V) :
    rowWin e t i K B ↔ ∃ k∈K, ∀ b∈B, t (e.key i k)<t (e.key i b) := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact ⟨k,hk,fun b hb' =>hb _ (mem_image.mpr ⟨b,hb',rfl⟩)⟩
  · rintro ⟨k,hk,h⟩
    refine ⟨e.key i k,mem_image.mpr ⟨k,hk,rfl⟩,?_⟩
    rintro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h b hb

theorem rowWin_mono (e : Keys V E) (t : E→ℕ) (i : V) {K K' B : Finset V} (h : K⊆K') :
    rowWin e t i K B → rowWin e t i K' B :=
  race_mono (image_subset_image h)

theorem rowWin_union (e : Keys V E) (t : E→ℕ) (i : V) (K B C : Finset V) :
    rowWin e t i K (B∪C) ↔ rowWin e t i K B ∧ rowWin e t i K C := by
  unfold rowWin row
  rw [Finset.image_union,race_union]

theorem row_card (e : Keys V E) (i : V) (S : Finset V) (hi : i∉S) :
    (row e i S).card=S.card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb h
  rcases e.strict_inj (a:=i) (b:=a) (c:=i) (d:=b) (fun h=>hi (h.symm ▸ ha)) (fun h=>hi (h.symm ▸ hb)) h with he|he
  · exact he.2
  · exact (hi (he.1.symm ▸ hb)).elim

theorem row_disjoint (e : Keys V E) (i : V) {S T : Finset V}
    (hiS : i∉S) (hiT : i∉T) (h : Disjoint S T) : Disjoint (row e i S) (row e i T) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,hae⟩ := mem_image.mp hx
  obtain ⟨b,hb,hbe⟩ := mem_image.mp hy
  rcases e.strict_inj (a:=i) (b:=a) (c:=i) (d:=b) (fun hh=>hiS (hh.symm ▸ ha)) (fun hh=>hiT (hh.symm ▸ hb)) (hae.trans hbe.symm) with he|he
  · exact Finset.disjoint_left.mp h ha (he.2.symm ▸ hb)
  · exact hiT (he.1.symm ▸ hb)

theorem different_rows_disjoint (e : Keys V E) {i j : V} (hij : i≠j) {S T : Finset V}
    (hiS : i∉S) (hjT : j∉T) (hjS : j∉S) (hiT : i∉T) :
    Disjoint (row e i S) (row e j T) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,hae⟩ := mem_image.mp hx
  obtain ⟨b,hb,hbe⟩ := mem_image.mp hy
  rcases e.strict_inj (a:=i) (b:=a) (c:=j) (d:=b) (fun hh=>hiS (hh.symm ▸ ha)) (fun hh=>hjT (hh.symm ▸ hb)) (hae.trans hbe.symm) with hh|hh
  · exact hij hh.1
  · exact hiT (hh.1.symm ▸ hb)

/-- Exact product of the cardinal fractions of disjoint opponent rows.
All graph-specific disjointness is proved here. -/
theorem row_prob (e : Keys V E) (d : Law Ω) (t : Ω→E→ℕ) (hRace : IndependentRaces d t)
    (O : Finset V) (K B : V→Finset V)
    (h : ∀ i∈O, (K i).Nonempty ∧ Disjoint (K i) (B i) ∧ Disjoint O (K i∪B i)) :
    prob d (fun ω=>∀ i∈O,rowWin e (t ω) i (K i) (B i)) =
      ∏ i∈O, ((K i).card:ℝ)/((K i).card+(B i).card:ℝ) := by
  have hh : ∀ i∈O, (row e i (K i)).Nonempty ∧ Disjoint (row e i (K i)) (row e i (B i)) := by
    intro i hi
    have H := h i hi
    have hni : i∉K i∪B i := fun hi' => Finset.disjoint_left.mp H.2.2 hi hi'
    exact ⟨H.1.image _,row_disjoint e i (fun hk=>hni (mem_union.mpr (Or.inl hk)))
      (fun hb=>hni (mem_union.mpr (Or.inr hb))) H.2.1⟩
  have hdis : ∀ i∈O, ∀ j∈O, i≠j →
      Disjoint (row e i (K i)∪row e i (B i)) (row e j (K j)∪row e j (B j)) := by
    intro i hi j hj hij
    unfold row
    rw [← Finset.image_union,← Finset.image_union]
    exact different_rows_disjoint e hij (fun hn=>Finset.disjoint_left.mp (h i hi).2.2 hi hn)
      (fun hn=>Finset.disjoint_left.mp (h j hj).2.2 hj hn)
      (fun hn=>Finset.disjoint_left.mp (h i hi).2.2 hj hn)
      (fun hn=>Finset.disjoint_left.mp (h j hj).2.2 hi hn)
  have he := hRace V O (fun i=>row e i (K i)) (fun i=>row e i (B i)) hh hdis
  change prob d (fun ω=>∀ i∈O,race (t ω) (row e i (K i)) (row e i (B i))) = _
  rw [he]
  apply Finset.prod_congr rfl
  intro i hi
  have H := (h i hi).2.2
  rw [row_card e i (K i) (fun hk=>Finset.disjoint_left.mp H hi (mem_union.mpr (Or.inl hk))),
      row_card e i (B i) (fun hb=>Finset.disjoint_left.mp H hi (mem_union.mpr (Or.inr hb)))]

noncomputable def q (l : ℕ) : ℝ := l/(l+1:ℝ)
noncomputable def p (l : ℕ) : ℝ := l/(l+2:ℝ)
noncomputable def tbar (l : ℕ) : ℝ := (1+q l)/2

def baseEvent (e : Keys V E) (t : E→ℕ) (R O : Finset V) (y : V) : Prop :=
  ∀ i∈O,rowWin e t i R {y}

def successEvent (e : Keys V E) (t : E→ℕ) (R A : Finset V) (j : V) : Prop :=
  baseEvent e t R A j

def jointBase (e : Keys V E) (t : E→ℕ) (R A C : Finset V) (j y : V) : Prop :=
  successEvent e t R A j ∧ baseEvent e t R (A∪C) y

def jointImproved (e : Keys V E) (t : E→ℕ) (R A C : Finset V) (j y : V) : Prop :=
  successEvent e t R A j ∧ baseEvent e t R A y ∧ baseEvent e t (insert j R) C y

def gainEvent (e : Keys V E) (t : E→ℕ) (R A C : Finset V) (j y : V) : Prop :=
  jointImproved e t R A C j y ∧ ¬baseEvent e t R (A∪C) y

theorem base_prob (e : Keys V E) (d : Law Ω) (t : Ω→E→ℕ) (hRace : IndependentRaces d t)
    (R O : Finset V) (y : V) (hn : R.Nonempty) (hy : y∉R)
    (ho : Disjoint O (insert y R)) :
    prob d (fun ω=>baseEvent e (t ω) R O y) = q R.card ^ O.card := by
  have h : ∀ i∈O, R.Nonempty ∧ Disjoint R ({y}:Finset V) ∧ Disjoint O (R∪{y}) := by
    intro i hi
    exact ⟨hn,disjoint_singleton_right.mpr hy,by simpa [union_comm] using ho⟩
  change prob d (fun ω=>∀ i∈O,rowWin e (t ω) i R {y}) = _
  rw [row_prob e d t hRace O (fun _=>R) (fun _=>{y}) h]
  simp [q,div_pow]

/-- Pre-J opponents encounter the two blockers J and y; after-J opponents
encounter y and either the old or the improved killer set. -/
theorem joint_prob (e : Keys V E) (d : Law Ω) (t : Ω→E→ℕ) (hRace : IndependentRaces d t)
    (R A C : Finset V) (j y : V) (hn : R.Nonempty) (hj : j∉R) (hy : y∉R) (hjy : j≠y)
    (hac : Disjoint A C) (hO : Disjoint (A∪C) (insert j (insert y R)))
    (improved : Bool) :
    prob d (fun ω=>if improved then jointImproved e (t ω) R A C j y
      else jointBase e (t ω) R A C j y) =
      p R.card ^ A.card * q (if improved then R.card+1 else R.card) ^ C.card := by
  classical
  let K : V→Finset V := fun i=>if i∈A then R else if improved then insert j R else R
  let B : V→Finset V := fun i=>if i∈A then ({j,y}:Finset V) else {y}
  have hkB : ∀ i∈A∪C, (K i).Nonempty ∧ Disjoint (K i) (B i) ∧ Disjoint (A∪C) (K i∪B i) := by
    intro i hi
    by_cases hai : i∈A
    · simp only [K,B,hai,if_pos]
      refine ⟨hn,?_,hO.mono_right ?_⟩
      · simp [hj,hy]
      · intro x hx
        simpa [or_comm,or_left_comm,or_assoc] using hx
    · cases improved
      · simp only [K,B,hai,if_neg,Bool.false_eq_true]
        refine ⟨hn,disjoint_singleton_right.mpr hy,hO.mono_right ?_⟩
        intro x hx; simp at hx ⊢; tauto
      · simp only [K,B,hai,if_neg,if_pos]
        refine ⟨insert_nonempty _ _,disjoint_singleton_right.mpr ?_,hO.mono_right ?_⟩
        · simp [hy,hjy.symm]
        · intro x hx; simp at hx ⊢; tauto
  have he : ∀ ω,(if improved then jointImproved e (t ω) R A C j y
      else jointBase e (t ω) R A C j y) ↔ ∀ i∈A∪C,rowWin e (t ω) i (K i) (B i) := by
    intro ω
    have hJ (i : V) : rowWin e (t ω) i R ({j,y}:Finset V) ↔
      rowWin e (t ω) i R {j} ∧ rowWin e (t ω) i R {y} := by
      have hh : ({j,y}:Finset V) = {j}∪{y} := by ext x; simp
      rw [hh,rowWin_union]
    cases improved
    · change jointBase e (t ω) R A C j y ↔ _
      constructor
      · rintro ⟨hs,hb⟩ i hi
        by_cases hai : i∈A
        · simpa [K,B,hai] using (hJ i).mpr ⟨hs i hai,hb i hi⟩
        · simpa [K,B,hai] using hb i hi
      · intro h
        refine ⟨?_,?_⟩
        · intro i hi
          exact (hJ i).mp (by simpa [K,B,hi] using h i (mem_union.mpr (Or.inl hi))) |>.1
        · intro i hi
          by_cases hai : i∈A
          · exact (hJ i).mp (by simpa [K,B,hai] using h i hi) |>.2
          · simpa [K,B,hai] using h i hi
    · change jointImproved e (t ω) R A C j y ↔ _
      constructor
      · rintro ⟨hs,hA,hC⟩ i hi
        by_cases hai : i∈A
        · simpa [K,B,hai] using (hJ i).mpr ⟨hs i hai,hA i hai⟩
        · simpa [K,B,hai] using hC i ((mem_union.mp hi).resolve_left hai)
      · intro h
        refine ⟨?_,?_,?_⟩
        · intro i hi
          exact (hJ i).mp (by simpa [K,B,hi] using h i (mem_union.mpr (Or.inl hi))) |>.1
        · intro i hi
          exact (hJ i).mp (by simpa [K,B,hi] using h i (mem_union.mpr (Or.inl hi))) |>.2
        · intro i hi
          have hni : i∉A := fun hA=>Finset.disjoint_left.mp hac hA hi
          simpa [K,B,hni] using h i (mem_union.mpr (Or.inr hi))
  rw [prob_congr d he,row_prob e d t hRace (A∪C) K B hkB,Finset.prod_union hac]
  congr 1
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp [K,B,hi,hjy,p]
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hni : i∉A := fun hA=>Finset.disjoint_left.mp hac hA hi
    cases improved <;> simp [K,B,hni,hj,q]

theorem joint_subset (e : Keys V E) (t : E→ℕ) (R A C : Finset V) (j y : V) :
    jointBase e t R A C j y → jointImproved e t R A C j y := by
  rintro ⟨hs,hb⟩
  refine ⟨hs,fun i hi=>hb i (mem_union.mpr (Or.inl hi)),fun i hi=>?_⟩
  exact rowWin_mono e t i (subset_insert _ _) (hb i (mem_union.mpr (Or.inr hi)))

theorem gain_prob (e : Keys V E) (d : Law Ω) (t : Ω→E→ℕ) (hRace : IndependentRaces d t)
    (R A C : Finset V) (j y : V) (hn : R.Nonempty) (hj : j∉R) (hy : y∉R) (hjy : j≠y)
    (hac : Disjoint A C) (hO : Disjoint (A∪C) (insert j (insert y R))) :
    prob d (fun ω=>gainEvent e (t ω) R A C j y) =
      p R.card ^ A.card * (q (R.card+1)^C.card-q R.card^C.card) := by
  have he : ∀ ω, gainEvent e (t ω) R A C j y ↔
      jointImproved e (t ω) R A C j y ∧ ¬jointBase e (t ω) R A C j y := by
    intro ω
    constructor
    · rintro ⟨hi,hb⟩
      exact ⟨hi,fun hh=>hb hh.2⟩
    · rintro ⟨hi,hb⟩
      exact ⟨hi,fun hh=>hb ⟨hi.1,hh⟩⟩
  rw [prob_congr d he,prob_diff d (fun ω=>joint_subset e (t ω) R A C j y)]
  have himp := joint_prob e d t hRace R A C j y hn hj hy hjy hac hO true
  have hbas := joint_prob e d t hRace R A C j y hn hj hy hjy hac hO false
  simp at himp hbas
  rw [himp,hbas]
  ring

end ALS
