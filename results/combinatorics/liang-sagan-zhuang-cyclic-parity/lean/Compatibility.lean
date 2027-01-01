import Bridge

namespace CyclicParity

theorem sum_map_flatMap_zero {α β : Type*} (l : List α) (f : α → List β) (g : β→ℤ)
    (h : ∀ x ∈ l, ((f x).map g).sum=0) :
    ((l.flatMap f).map g).sum=0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem anchor_sign_sum (a : ℕ) (xs v : List ℕ)
    (hx : xs.length%2=1) (hy : v.length%2=1) (h : CrossDistinct xs v) :
    ((anchor a xs v).map linSign).sum=0 := by
  unfold anchor
  apply sum_map_flatMap_zero
  intro r hr
  have R := List.mem_cyclicPermutations_iff.mp hr
  have he : r.length%2=1 := by rw [R.perm.length_eq]; exact hy
  have HD : CrossDistinct xs r := fun x hx y hy => h x hx y (R.mem_iff.mp hy)
  simpa [signSum,List.map_map,Function.comp_def] using (signSum_odd_odd [a] xs r hx he HD)

theorem cycSign_eq_zero_of_even {w : List ℕ} (h : w.length%2=0) :
    cycSign w=0 := by simp [cycSign,h]

theorem cycSign_eq_linSign_of_odd {w : List ℕ} (h : w.length%2=1) :
    cycSign w=linSign w := by simp [cycSign,linSign,h]

theorem linSign_values (w : List ℕ) : linSign w=1 ∨ linSign w=(-1) := by
  unfold linSign; split <;> simp

theorem anchor_even_profile (a : ℕ) (xs v : List ℕ)
    (h : (xs.length+1+v.length)%2=0) :
    (anchor a xs v).map cycSign = List.replicate (anchor a xs v).length 0 := by
  apply List.eq_replicate_iff.mpr
  constructor
  · simp
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact cycSign_eq_zero_of_even ((anchor_word_length hw).symm ▸ h)

theorem anchor_odd_profile (a : ℕ) (xs v : List ℕ)
    (hx : xs.length%2=1) (hy : v.length%2=1) (h : CrossDistinct xs v) :
    (((anchor a xs v).map cycSign).sum=0) ∧
    (∀ z∈(anchor a xs v).map cycSign, z=1 ∨ z=(-1)) := by
  have H (w : List ℕ) (hw : w∈anchor a xs v) : cycSign w=linSign w := by
    apply cycSign_eq_linSign_of_odd
    rw [anchor_word_length hw]
    omega
  have E : (anchor a xs v).map cycSign = (anchor a xs v).map linSign :=
    List.map_congr_left H
  rw [E]
  exact ⟨anchor_sign_sum a xs v hx hy h,fun z hz => by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact linSign_values w⟩

theorem two_value_counts (l : List ℤ) (h : ∀ z∈l, z=1 ∨ z=(-1)) :
    l.length=l.count 1+l.count (-1) ∧ l.sum=(l.count 1 : ℤ)-(l.count (-1) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have I := ih (fun z hz => h z (by simp [hz]))
    rcases h a (by simp) with rfl | rfl
    · simp only [List.length_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (1:ℤ)≠-1),
        List.sum_cons, Int.natCast_succ]
      omega
    · simp only [List.length_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (-1:ℤ)≠1),
        List.sum_cons, Int.natCast_succ]
      omega

theorem balanced_perm {l r : List ℤ} (hlen : l.length=r.length)
    (hl0 : l.sum=0) (hr0 : r.sum=0) (hl : ∀ z∈l, z=1 ∨ z=(-1))
    (hr : ∀ z∈r, z=1 ∨ z=(-1)) : l.Perm r := by
  have Hl := two_value_counts l hl
  have Hr := two_value_counts r hr
  rw [List.perm_iff_count]
  intro z
  by_cases h1 : z=1
  · subst z; omega
  by_cases hm : z=(-1)
  · subst z; omega
  rw [List.count_eq_zero.mpr (fun hz => (hl z hz).elim h1 hm),
    List.count_eq_zero.mpr (fun hz => (hr z hz).elim h1 hm)]

theorem anchor_same_even {a b : ℕ} {xs ys v z : List ℕ}
    (hx : xs.length=ys.length) (hy : v.length=z.length)
    (hv : v≠[]) (hz : z≠[]) (h : (xs.length+1+v.length)%2=0) :
    ((anchor a xs v).map cycSign).Perm ((anchor b ys z).map cycSign) := by
  have H : (ys.length+1+z.length)%2=0 := by omega
  rw [anchor_even_profile _ _ _ h,anchor_even_profile _ _ _ H,anchor_count _ _ _ hv,
    anchor_count _ _ _ hz,hx,hy]

theorem anchor_same_odd {a b : ℕ} {xs ys v z : List ℕ}
    (hx : xs.length=ys.length) (hy : v.length=z.length)
    (hv : v≠[]) (hz : z≠[]) (h1 : xs.length%2=1) (h2 : v.length%2=1)
    (H1 : CrossDistinct xs v) (H2 : CrossDistinct ys z) :
    ((anchor a xs v).map cycSign).Perm ((anchor b ys z).map cycSign) := by
  have P := anchor_odd_profile a xs v h1 h2 H1
  have Q := anchor_odd_profile b ys z (by omega) (by omega) H2
  apply balanced_perm _ P.1 Q.1 P.2 Q.2
  simp only [List.length_map,anchor_count _ _ _ hv,anchor_count _ _ _ hz,hx,hy]

/-- Cyclic statistic: invariant under rotation and under relabelings preserving
    every comparison on the (distinct) letters of the word. -/
def CyclicStatistic {α : Type*} (s : List ℕ→α) : Prop :=
  (∀ u v, u.Nodup → u.IsRotated v → s u=s v) ∧
  (∀ u, u.Nodup → ∀ f : ℕ→ℕ,
    (∀ a∈u,∀ b∈u, f a<f b ↔ a<b) → s (u.map f)=s u)

/-- Shuffle compatibility means equality of the entire output multiset
    for any two disjoint input pairs of equal lengths and statistic values. -/
def Compatible {α : Type*} (s : List ℕ→α) : Prop :=
  ∀ u v u' v', (u++v).Nodup → (u'++v').Nodup →
    u.length=u'.length → v.length=v'.length → s u=s u' → s v=s v' →
    ((outputs u v).map s).Perm ((outputs u' v').map s)

theorem cycSign_statistic : CyclicStatistic cycSign := by
  refine ⟨fun u v hn r => cycSign_isRotated hn r, ?_⟩
  intro u _ f hf
  exact cycSign_order_invariant f u hf

theorem cycSign_compatible : Compatible cycSign := by
  intro u v u' v' H H' hu hv hs ht
  cases u with
  | nil =>
    have E : u'=[] := List.length_eq_zero_iff.mp hu.symm
    subst u'
    simp [outputs,ht]
  | cons a xs =>
    cases u' with
    | nil => simp at hu
    | cons a' xs' =>
      cases v with
      | nil =>
        have E : v'=[] := List.length_eq_zero_iff.mp hv.symm
        subst v'
        simp [outputs,hs]
      | cons b ys =>
        cases v' with
        | nil => simp at hv
        | cons b' ys' =>
          simp only [outputs]
          have ex : xs.length=xs'.length := by simpa using hu
          have ey : ys.length=ys'.length := by simpa using hv
          have hdist : CrossDistinct xs (b::ys) :=
            cross_from_nodup (List.nodup_cons.mp H).2
          have hdist' : CrossDistinct xs' (b'::ys') :=
            cross_from_nodup (List.nodup_cons.mp H').2
          by_cases hcond : (a::xs : List ℕ).length%2=1 ∧ (b::ys : List ℕ).length%2=0
          · have hc' : (a'::xs' : List ℕ).length%2=1 ∧ (b'::ys' : List ℕ).length%2=0 := by
              rwa [←hu,←hv]
            rw [if_pos hcond,if_pos hc']
            have hys : ys.length%2=1 := by
              have H := hcond.2
              simp only [List.length_cons] at H
              omega
            exact anchor_same_odd ey hu (by simp) (by simp) hys hcond.1
              (cross_from_nodup (List.nodup_cons.mp (List.nodup_append_comm.mp H)).2)
              (cross_from_nodup (List.nodup_cons.mp (List.nodup_append_comm.mp H')).2)
          · have hc' : ¬ ((a'::xs' : List ℕ).length%2=1 ∧ (b'::ys' : List ℕ).length%2=0) := by
              rwa [←hu,←hv]
            rw [if_neg hcond,if_neg hc']
            by_cases hEven : (xs.length+1+(b::ys).length)%2=0
            · exact anchor_same_even ex hv (by simp) (by simp) hEven
            · have hxs : xs.length%2=1 := by
                simp only [List.length_cons] at hcond hEven
                omega
              have hv' : (b::ys).length%2=1 := by omega
              exact anchor_same_odd ex hv (by simp) (by simp) hxs hv' hdist hdist'

end CyclicParity
