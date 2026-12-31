import Record
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem recJointSum_formula (a : ℝ≥0∞) (ha : a≤1) (r q : DLaw ℕ) {n : ℕ} (z : Fin n→ℕ) (m : ℕ) :
    recJointSum a r q z m =
      if revealedSum z≤m then iidMass (recLaw a ha r) z * sumMass q (missingCount z) (m-revealedSum z) else 0 := by
  classical
  induction n generalizing m with
  | zero =>
    simp [recJointSum,revealedSum,missingCount,iidMass,sumValue,sumMass_zero,eq_comm]
  | succ n ih =>
    let z0 := z 0
    let zs : Fin n→ℕ := fun i => z i.succ
    have HZ : Fin.cons z0 zs=z := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [z0,zs]
    rw [← HZ,recJointSum_cons,missing_cons,revealed_cons,iidMass_cons]
    let W := revealedSum zs
    let L := missingCount zs
    let R := iidMass (recLaw a ha r) zs
    have E (k : ℕ) : recJointSum a r q zs (m-k)=
        if W≤m-k then R * sumMass q L (m-k-W) else 0 := ih zs (m-k)
    simp_rw [E]
    cases hz0 : z0 with
    | zero =>
      simp only [hz0,zero_tsub,zero_add,if_true,jMass,recLaw,oneRec]
      change (∑' k : ℕ,if k≤m then (1-a)*q k*(if W≤m-k then R*sumMass q L (m-k-W) else 0) else 0)=
        if W≤m then (1-a)*R*sumMass q (1+L) (m-W) else 0
      by_cases hw:W≤m
      · rw [if_pos hw,add_comm 1 L,sumMass_succ,← ENNReal.tsum_mul_left]
        apply tsum_congr; intro k
        by_cases hk:k≤m
        · by_cases hW:W≤m-k
          · have H : k≤m-W := by omega
            rw [if_pos hk,if_pos hW,if_pos H]
            rw [show m-k-W=m-W-k by omega]
            ac_rfl
          · have H : ¬k≤m-W := by omega
            simp [hk,hW,H]
        · have H : ¬k≤m-W := by omega
          simp [hk,H]
      · rw [if_neg hw]
        have H (k : ℕ) : ¬W≤m-k := by omega
        simp [H]
    | succ v =>
      simp only [hz0,Nat.succ_sub_one,Nat.succ_ne_zero,if_false,zero_add,jMass,recLaw,oneRec]
      change (∑' k : ℕ,if k≤m then (if k=v then a*r v else 0)*(if W≤m-k then R*sumMass q L (m-k-W) else 0) else 0)=
        if v+W≤m then a*r v*R*sumMass q L (m-(v+W)) else 0
      rw [tsum_eq_single v]
      · by_cases hv:v≤m
        · by_cases hw:W≤m-v
          · have H : v+W≤m := by omega
            simp only [hv,hw,H,if_true]
            rw [show m-v-W=m-(v+W) by omega]
            ac_rfl
          · have H : ¬v+W≤m := by omega
            simp [hv,hw,H]
        · have H : ¬v+W≤m := by omega
          simp [hv,H]
      · intro k hk; simp [hk]

def rowPairEquiv (n : ℕ) : ((Fin n→ℕ)×(Fin n→ℕ)) ≃ (Fin n→ℕ×ℕ) where
  toFun p := fun i => (p.1 i,p.2 i)
  invFun x := (recordMap x,valueMap x)
  left_inv p := rfl
  right_inv x := by funext i; change ((x i).1,(x i).2)=x i; exact Prod.eta _

theorem marked_joint_prob {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n m : ℕ) (z : Fin n→ℕ) :
    (iid (markedLaw s) n).prob {x | recordMap x=z ∧ sumValue (valueMap x)=m}=
      recJointSum a s.high s.low z m := by
  classical
  unfold DLaw.prob
  rw [← (rowPairEquiv n).tsum_eq,ENNReal.tsum_prod']
  change (∑' u : Fin n→ℕ,∑' v : Fin n→ℕ,@ite ℝ≥0∞ (u=z∧sumValue v=m) (Classical.propDecidable _) (∏ i : Fin n,jMass a s.high s.low (u i) (v i)) 0)=_
  rw [tsum_eq_single z]
  · simp [recJointSum]
  · intro u hu; simp [hu]

def sumEvent {n : ℕ} (m : ℕ) : Set (Fin n→ℕ×ℕ) := {x | sumValue (valueMap x)=m}

theorem marked_sum_prob {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n m : ℕ) :
    (iid (markedLaw s) n).prob (sumEvent m)=sumMass p n m := by
  have H := push_prob (iid (markedLaw s) n) valueMap {x | sumValue x=m}
  rw [mark_values s n] at H
  exact H.symm

theorem marked_cond_record {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n m : ℕ)
    (h : (iid (markedLaw s) n).prob (sumEvent m)≠0) (z : Fin n→ℕ) :
    (push (cond (iid (markedLaw s) n) (sumEvent m) h) recordMap) z=
    if revealedSum z≤m then
      iidMass (recLaw a s.lt_one.le s.high) z * sumMass s.low (missingCount z) (m-revealedSum z) / sumMass p n m
    else 0 := by
  rw [← prob_single _ z,push_prob,cond_prob]
  have H : sumEvent m∩recordMap ⁻¹' ({z} : Set (Fin n→ℕ)) =
    {x | recordMap x=z∧sumValue (valueMap x)=m} := by ext x; simp [sumEvent,and_comm]
  rw [H,marked_joint_prob,marked_sum_prob,recJointSum_formula a s.lt_one.le]
  split_ifs <;> simp

end
end Janson

