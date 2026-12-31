import RecordFormula
import Top
import TV
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def topLaw (p : DLaw ℕ) (n j : ℕ) : DLaw (Fin j→ℕ) :=
  push (iid p n) (fun x=>topVector x j)
def conditionedTop (p : DLaw ℕ) (n m j : ℕ) (hm : sumMass p n m≠0) : DLaw (Fin j→ℕ) :=
  push (cond (iid p n) {x | sumValue x=m} hm) (fun x=>topVector x j)

theorem tv_mono {α : Type*} {p q : DLaw α} {ε δ : ℝ≥0∞}
    (h : TVClose p q ε) (he : ε≤δ) : TVClose p q δ := fun A=>
  ⟨(h A).1.trans (add_le_add_right he _),(h A).2.trans (add_le_add_right he _)⟩

theorem bad_reconstruction_bound {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n j : ℕ)
    (P : DLaw (Fin n→ℕ×ℕ))
    (h : P.prob {x | ¬Compatible s.cutoff (recordMap x) (valueMap x)}=0) :
    P.prob {x | ¬(Compatible s.cutoff (recordMap x) (valueMap x) ∧ j≤revealedCount (recordMap x))}
      ≤(push P recordMap).prob {z | revealedCount z<j} := by
  rw [push_prob]
  have E : {x : Fin n→ℕ×ℕ | ¬(Compatible s.cutoff (recordMap x) (valueMap x)∧j≤revealedCount (recordMap x))} =
    {x | ¬Compatible s.cutoff (recordMap x) (valueMap x)} ∪ recordMap ⁻¹' {z | revealedCount z<j} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_preimage,not_le]
      by_cases hc : Compatible s.cutoff (recordMap x) (valueMap x) <;> by_cases hj : j≤revealedCount (recordMap x) <;> simp [hc,hj,lt_of_not_ge]
  rw [E]
  exact (prob_union P _ _).trans (by rw [h,zero_add])

theorem top_from_record {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n m j : ℕ)
    (hm : sumMass p n m≠0) (e : ℝ≥0∞)
    (hrec : TVClose (iid (recLaw a s.lt_one.le s.high) n)
      (push (cond (iid (markedLaw s) n) (sumEvent m) (by rwa [marked_sum_prob])) recordMap) e) :
    TVClose (topLaw p n j) (conditionedTop p n m j hm)
      (e+e+((iid (recLaw a s.lt_one.le s.high) n).prob {z|revealedCount z<j})+
        ((iid (recLaw a s.lt_one.le s.high) n).prob {z|revealedCount z<j})) := by
  let P := iid (markedLaw s) n
  let Q := cond P (sumEvent m) (by change (iid (markedLaw s) n).prob (sumEvent m)≠0; rwa [marked_sum_prob])
  let A := {x : Fin n→ℕ×ℕ | Compatible s.cutoff (recordMap x) (valueMap x) ∧ j≤revealedCount (recordMap x)}
  let f : (Fin n→ℕ×ℕ)→Fin j→ℕ := fun x=>topVector (valueMap x) j
  let g : (Fin n→ℕ×ℕ)→Fin j→ℕ := fun x=>topVector (reconstruct s.cutoff (recordMap x)) j
  let bad := {z : Fin n→ℕ | revealedCount z<j}
  have hagree : ∀ x∈A,f x=g x := fun x hx=>top_reconstruct _ _ hx.1 hx.2
  have P0 : P.prob {x | ¬Compatible s.cutoff (recordMap x) (valueMap x)}=0 := compatible_prob_one s n
  have Q0 : Q.prob {x | ¬Compatible s.cutoff (recordMap x) (valueMap x)}=0 := by
    unfold Q
    rw [cond_prob]
    have H := prob_le P (inter_subset_right (s:=sumEvent m) (t:={x | ¬Compatible s.cutoff (recordMap x) (valueMap x)}))
    rw [P0] at H
    rw [le_zero_iff.mp H]; simp
  have HP := bad_reconstruction_bound s n j P P0
  have HQ := bad_reconstruction_bound s n j Q Q0
  have HP' : P.prob Aᶜ≤(push P recordMap).prob bad := HP
  have HQ' : Q.prob Aᶜ≤(push Q recordMap).prob bad := HQ
  have RP : push P recordMap=iid (recLaw a s.lt_one.le s.high) n := mark_records s n
  have RQ := hrec
  have HQ'' : Q.prob Aᶜ≤(push P recordMap).prob bad+e := HQ'.trans (RP ▸ (hrec bad).2)
  have fP : push P f=topLaw p n j := by
    change push P ((fun x : Fin n→ℕ => topVector x j)∘valueMap)=_
    rw [← push_comp]
    unfold P topLaw
    rw [mark_values]
  have fQ : push Q f=conditionedTop p n m j hm := by
    change push Q ((fun x : Fin n→ℕ => topVector x j)∘valueMap)=_
    rw [← push_comp]
    unfold Q
    have h := push_cond P valueMap {x | sumValue x=m}
      (by change P.prob (sumEvent m)≠0; simpa [P,marked_sum_prob] using hm)
      (by simpa [P,mark_values,sumMass] using hm)
    have h' : push (cond P (sumEvent m) (by change P.prob (sumEvent m)≠0; simpa [P,marked_sum_prob] using hm)) valueMap =
        cond (push P valueMap) {x | sumValue x=m} (by simpa [P,mark_values,sumMass] using hm) := h
    rw [h']
    unfold P conditionedTop
    have H := mark_values s n
    have cond_congr {p q : DLaw (Fin n→ℕ)} (e : p=q) (A : Set (Fin n→ℕ)) (hp : p.prob A≠0) (hq : q.prob A≠0) :
        cond p A hp=cond q A hq := by subst q; rfl
    exact congrArg (fun L : DLaw (Fin n→ℕ)=>push L (fun x=>topVector x j)) (cond_congr H _ _ _)
  have Hpg := tv_mono (tv_if_agree P f g A hagree) HP'
  have Hqg := tv_mono (tv_if_agree Q f g A hagree) HQ''
  have Hg : TVClose (push P g) (push Q g) e := by
    change TVClose (push P ((fun z : Fin n→ℕ=>topVector (reconstruct s.cutoff z) j)∘recordMap))
      (push Q ((fun z : Fin n→ℕ=>topVector (reconstruct s.cutoff z) j)∘recordMap)) e
    rw [← push_comp,← push_comp,RP]
    exact tv_push hrec _
  have H := tv_trans (tv_trans Hpg Hg) (tv_symm Hqg)
  rw [fP,fQ,RP] at H
  convert H using 1
  ac_rfl
end
end Janson

