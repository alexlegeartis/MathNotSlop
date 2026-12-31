import Score
import FairAverage

open Finset
open scoped BigOperators
namespace ALS
variable {m N : ℕ} [NeZero m]

theorem run_fixed {l : ℕ} {c : Bool} (hl : 0<l) (hlm : l<m) (w : Fin m→Bool) :
    RunPrefix w l c ↔
      ∀ i∈insert (idx m l) (roots m l), w i=if i=idx m l then !c else c := by
  have hn : idx m l∉roots m l := by simp [mem_roots,idx_val hlm]
  constructor
  · intro h i hi
    rcases mem_insert.mp hi with rfl|hr
    · simpa using (opposite_iff _ _).mp h.2.2.2
    · have hne : i≠idx m l := fun he=>hn (he ▸ hr)
      rw [if_neg hne]
      exact h.2.2.1 i hr
  · intro h
    refine ⟨hl,hlm,?_,?_⟩
    · intro i hi
      have hne : i≠idx m l := fun he=>hn (he ▸ hi)
      simpa [hne] using h i (mem_insert_of_mem hi)
    · apply (opposite_iff _ _).mpr
      simpa using h _ (mem_insert_self _ _)

theorem base_fixed {l : ℕ} {c : Bool} {y : Fin m} (hl : 0<l) (hlm : l<m) (hy : l<y.val) (w : Fin m→Bool) :
    (RunPrefix w l c ∧ w y=c) ↔
      ∀ i∈insert y (insert (idx m l) (roots m l)), w i=if i=idx m l then !c else c := by
  have hne : y≠idx m l := by
    intro he; have hh:=congrArg Fin.val he; rw [idx_val hlm] at hh; omega
  rw [run_fixed hl hlm w]
  constructor
  · rintro ⟨hr,hyc⟩ i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [hne] using hyc
    · exact hr i hi
  · intro h
    exact ⟨fun i hi=>h i (mem_insert_of_mem hi),by simpa [hne] using h y (mem_insert_self _ _)⟩

theorem return_fixed {l k : ℕ} {c : Bool} {y : Fin m} (hl : 0<l) (hk : 0<k)
    (hJ : l+k<m) (hy : l+k<y.val) (w : Fin m→Bool) :
    (ReturnPrefix w l k c ∧ w y=c) ↔
      ∀ i∈insert y (insert (idx m (l+k)) (roots m l∪interval m l (l+k))),
        w i=if i∈interval m l (l+k) then !c else c := by
  have hlm : l<m := by omega
  have hidx : (idx m (l+k)).val=l+k := idx_val hJ
  have hidxA : idx m (l+k)∉interval m l (l+k) := by simp [mem_interval,hidx]
  have hyA : y∉interval m l (l+k) := by simp [mem_interval]; omega
  constructor
  · rintro ⟨hr,hyc⟩ i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [hyA] using hyc
    rcases mem_insert.mp hi with rfl|hi
    · simpa [hidxA] using hr.2.2.2.2
    rcases mem_union.mp hi with hi|hi
    · have hni : i∉interval m l (l+k) := by
        intro hA; have := mem_interval.mp hA; have := mem_roots.mp hi; omega
      simp only [hni,if_false]
      exact hr.1.2.2.1 i hi
    · simp [hi, (opposite_iff _ _).mp (hr.2.2.2.1 i hi)]
  · intro h
    have hr : ∀ i∈roots m l,w i=c := by
      intro i hi
      have hni : i∉interval m l (l+k) := by
        intro hA; have := mem_interval.mp hA; have := mem_roots.mp hi; omega
      simpa [hni] using h i (mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl hi))))
    have hA : ∀ i∈interval m l (l+k),w i≠c := by
      intro i hi
      exact (opposite_iff _ _).mpr (by simpa [hi] using h i (mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr hi)))))
    have hli : idx m l∈interval m l (l+k) := mem_interval.mpr (by rw [idx_val hlm]; omega)
    exact ⟨⟨⟨hl,hlm,hr,hA _ hli⟩,hk,hJ,hA,by simpa [hidxA] using h _ (mem_insert_of_mem (mem_insert_self _ _))⟩,
      by simpa [hyA] using h y (mem_insert_self _ _)⟩

theorem avg_run {l : ℕ} {c : Bool} (hl : 0<l) (hlm : l<m) :
    avgWord (fun w : Fin m→Bool=>ind (RunPrefix w l c))=(1/2:ℝ)^(l+1) := by
  classical
  let F := insert (idx m l) (roots m l)
  have hc : F.card=l+1 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simp [mem_roots,idx_val hlm]),roots_card hlm.le]
  have he (w : Fin m→Bool) : ind (RunPrefix w l c) =
      ind (∀ i∈F, w i=if i=idx m l then !c else c) * (1:ℝ)^((∅:Finset (Fin m)).filter (fun i=>w i≠c)).card := by
    rw [propext (run_fixed hl hlm w),one_pow,mul_one]
  simp_rw [he]
  rw [avg_fixed_weight F ∅ (disjoint_empty_right _),hc]
  simp

theorem base_avg_power {l j : ℕ} {c : Bool} {y : Fin m} (hl : 0<l) (hy : y.val=l+1+j)
    (x : ℝ) :
    avgWord (fun w : Fin m→Bool=>ind (RunPrefix w l c ∧ w y=c) *
      x^(oppIn w c (l+1) y.val).card) = (1/2:ℝ)^(l+2)*((1+x)/2)^j := by
  classical
  have hlm : l<m := by have := y.isLt; omega
  let F := insert y (insert (idx m l) (roots m l))
  let T := interval m (l+1) y.val
  have hc : F.card=l+2 := by
    dsimp [F]
    have hn : idx m l∉roots m l := by simp [mem_roots,idx_val hlm]
    have hy' : y∉insert (idx m l) (roots m l) := by
      intro h
      rcases mem_insert.mp h with he|hr
      · have hh:=congrArg Fin.val he; rw [idx_val hlm] at hh; omega
      · have := mem_roots.mp hr; omega
    rw [Finset.card_insert_of_notMem hy',Finset.card_insert_of_notMem hn,roots_card hlm.le]
  have ht : T.card=j := by
    dsimp [T]
    rw [interval_card (by omega) y.isLt.le,hy]; omega
  have hFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro i hiF hiT
    have hti := mem_interval.mp hiT
    rcases mem_insert.mp hiF with rfl|hiF
    · omega
    · rcases mem_insert.mp hiF with rfl|hr
      · rw [idx_val hlm] at hti; omega
      · have hri:=mem_roots.mp hr; omega
  have he (w : Fin m→Bool) : ind (RunPrefix w l c ∧ w y=c) * x^(oppIn w c (l+1) y.val).card =
      ind (∀ i∈F,w i=if i=idx m l then !c else c) * x^(T.filter (fun i=>w i≠c)).card := by
    rw [propext (base_fixed hl hlm (by omega) w)]
    rfl
  simp_rw [he]
  rw [avg_fixed_weight F T hFT,hc,ht]

theorem gain_avg_power {l k j : ℕ} {c : Bool} {y : Fin m} (hl : 0<l) (hk : 0<k)
    (hy : y.val=l+k+1+j) (x : ℝ) :
    avgWord (fun w : Fin m→Bool=>ind (ReturnPrefix w l k c ∧ w y=c) *
      x^(oppIn w c (l+k+1) y.val).card) = (1/2:ℝ)^(l+k+2)*((1+x)/2)^j := by
  classical
  have hJ : l+k<m := by have := y.isLt; omega
  let R := roots m l
  let A := interval m l (l+k)
  let F := insert y (insert (idx m (l+k)) (R∪A))
  let T := interval m (l+k+1) y.val
  have hRA : Disjoint R A := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h1:=mem_roots.mp hi
    have h2:=mem_interval.mp hj
    omega
  have hidx : (idx m (l+k)).val=l+k := idx_val hJ
  have hc : F.card=l+k+2 := by
    dsimp [F]
    have hn : idx m (l+k)∉R∪A := by simp [R,A,mem_roots,mem_interval,hidx]
    have hYn : y∉insert (idx m (l+k)) (R∪A) := by
      intro h
      rcases mem_insert.mp h with he|hr
      · have hh:=congrArg Fin.val he; rw [hidx] at hh; omega
      · rcases mem_union.mp hr with hr|ha
        · have :=mem_roots.mp hr; omega
        · have :=mem_interval.mp ha; omega
    rw [Finset.card_insert_of_notMem hYn,Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint hRA,roots_card (by omega),interval_card (by omega) hJ.le]
    omega
  have ht : T.card=j := by
    dsimp [T]
    rw [interval_card (by omega) y.isLt.le,hy]; omega
  have hFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro i hiF hiT
    have hti := mem_interval.mp hiT
    rcases mem_insert.mp hiF with rfl|hiF
    · omega
    · rcases mem_insert.mp hiF with rfl|hr
      · rw [hidx] at hti; omega
      · rcases mem_union.mp hr with hr|ha
        · have hri:=mem_roots.mp hr; omega
        · have hri:=mem_interval.mp ha; omega
  have he (w : Fin m→Bool) : ind (ReturnPrefix w l k c ∧ w y=c) * x^(oppIn w c (l+k+1) y.val).card =
      ind (∀ i∈F,w i=if i∈A then !c else c) * x^(T.filter (fun i=>w i≠c)).card := by
    rw [propext (return_fixed hl hk hJ (by omega) w)]
    rfl
  simp_rw [he]
  rw [avg_fixed_weight F T hFT,hc,ht]

/-- Fair-word mean of a single contribution; probabilities reduced to fixed
prefix bits and independent weighted remaining bits. -/
theorem avg_root_term (hm : N+16≤m) (l : Fin 11) (c : Bool) (i : Fin 11) :
    avgWord (fun w : Fin m→Bool=>wordTerm w (.inl (l,c,i):Contrib N)) =
      (if i.val<l.val+1 then (1/2:ℝ)^(l.val+2) else 0) := by
  classical
  by_cases hi : i.val<l.val+1
  · simp only [wordTerm,hi,and_true,if_pos]
    exact avg_run (by omega) (by omega)
  · simp only [wordTerm,hi,and_false,if_neg,ind_false (by tauto : ¬False),avgWord]
    exact exp_const _ _

theorem avg_base_term (hm : N+16≤m) (l : Fin 11) (c : Bool) (j : Fin N) :
    avgWord (fun w : Fin m→Bool=>wordTerm w (.inr (.inl (l,c,j)):Contrib N)) =
      (1/2:ℝ)^(l.val+3)*q (l.val+1)*tbar (l.val+1)^j.val := by
  classical
  let y := dest m (.inr (.inl (l,c,j)):Contrib N)
  have hy : y.val=l.val+2+j.val := dest_val hm _
  have he (w : Fin m→Bool) :
      wordTerm w (.inr (.inl (l,c,j)):Contrib N) =
      q (l.val+1)*(ind (RunPrefix w (l.val+1) c ∧ w y=c)*
      q (l.val+1)^(oppIn w c (l.val+2) y.val).card) := by
    unfold wordTerm
    by_cases h : RunPrefix w (l.val+1) c ∧ w y=c
    · simp [h,ind,y]
    · simp [h,ind,y]
  simp_rw [he]
  change expectation (fairLaw m) _ = _
  rw [exp_mul]
  change q (l.val+1)*avgWord _ = _
  rw [base_avg_power (l:=l.val+1) (j:=j.val) (c:=c) (by omega) (by omega : y.val=l.val+1+1+j.val)]
  simp [tbar]; ring

theorem avg_gain_term (hm : N+16≤m) (l : Fin 5) (k : Fin 4) (c : Bool) (j : Fin N) :
    avgWord (fun w : Fin m→Bool=>wordTerm w (.inr (.inr (l,k,c,j)):Contrib N)) =
      (1/2:ℝ)^(l.val+1+(k.val+1)+2)*p (l.val+1)^(k.val+1)*
        (tbar (l.val+2)^j.val-tbar (l.val+1)^j.val) := by
  classical
  let y := dest m (.inr (.inr (l,k,c,j)):Contrib N)
  let L := l.val+1
  let K := k.val+1
  have hy : y.val=L+K+1+j.val := dest_val hm _
  have he (w : Fin m→Bool) :
      wordTerm w (.inr (.inr (l,k,c,j)):Contrib N) =
      p L^K*(ind (ReturnPrefix w L K c ∧ w y=c)*q (L+1)^(oppIn w c (L+K+1) y.val).card -
      ind (ReturnPrefix w L K c ∧ w y=c)*q L^(oppIn w c (L+K+1) y.val).card) := by
    unfold wordTerm
    by_cases h : ReturnPrefix w L K c ∧ w y=c
    · simp [h,ind,y,L,K]
    · simp [h,ind,y,L,K]
  simp_rw [he]
  change expectation (fairLaw m) _ = _
  rw [exp_mul,exp_sub]
  change p L^K*(avgWord _-avgWord _) = _
  rw [gain_avg_power (l:=L) (k:=K) (j:=j.val) (c:=c) (by dsimp [L]; omega) (by dsimp [K]; omega) hy,
      gain_avg_power (l:=L) (k:=K) (j:=j.val) (c:=c) (by dsimp [L]; omega) (by dsimp [K]; omega) hy]
  simp [tbar,L,K]; ring

end ALS
