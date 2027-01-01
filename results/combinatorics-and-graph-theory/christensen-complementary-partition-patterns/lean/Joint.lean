import Codes

open Finset Function
namespace Christensen

/-- For the last-gap pattern, the other prescribed gap a yields two
    two-outsider hosts; the single additional host exists exactly when
    a is the penultimate gap. -/
def jointCodes {d : ℕ} (a : Fin (d+1)) : Finset (HostCode (d+1)) :=
  if a.succ=(Fin.last d).castSucc then
    {Sum.inl false,Sum.inr (a,false),Sum.inr (a,true)}
  else {Sum.inr (a,false),Sum.inr (a,true)}

theorem jointCodes_count {d : ℕ} (a : Fin (d+1)) :
    (jointCodes a).card = 2 + if a.succ=(Fin.last d).castSucc then 1 else 0 := by
  by_cases he : a.succ=(Fin.last d).castSucc <;> simp [jointCodes,he]

theorem top_host_joint {d : ℕ} (hd : 3≤d) (a : Fin (d+1)) (ha : a≠Fin.last d)
    (c : HostCode (d+1)) :
    Contains (host (Fin.last d) c) (oneOut a) ↔ c∈jointCodes a := by
  cases c with
  | inl b =>
    cases b
    · change Contains (oneOut (Fin.last d).castSucc) (oneOut a) ↔ _
      rw [one_contains_iff (by omega : 4≤d+1)]
      have hn : (Fin.last d).castSucc≠a.castSucc := by
        intro he; exact ha (Fin.castSucc_inj.mp he).symm
      rw [or_iff_right hn]
      by_cases he : a.succ=(Fin.last d).castSucc
      · simp [jointCodes,he]
      · simp [jointCodes,he,Ne.symm he]
    · change Contains (oneOut (Fin.last d).succ) (oneOut a) ↔ _
      rw [one_contains_iff (by omega : 4≤d+1)]
      have hn : (Fin.last d).succ≠a.castSucc := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
        have ha' := a.isLt
        omega
      have hn' : (Fin.last d).succ≠a.succ := by
        intro h; exact ha (Fin.succ_inj.mp h).symm
      simp only [hn,hn',false_or]
      by_cases he : a.succ=(Fin.last d).castSucc <;> simp [jointCodes,he]
  | inr b =>
    change Contains (twoOut (low (Fin.last d) b.1) (high (Fin.last d) b.1) b.2) (oneOut a) ↔ _
    rw [two_contains_iff (by omega : 4≤d+1) (low_lt_high _ _) b.2 a]
    rw [low,high,min_eq_right (Fin.le_last _),max_eq_left (Fin.le_last _)]
    simp only [Fin.castSucc_inj,Fin.succ_inj]
    have hn : Fin.last d≠a := ha.symm
    rw [or_iff_left hn]
    obtain ⟨u,v⟩ := b
    cases v <;> by_cases he : a.succ=(Fin.last d).castSucc <;> simp [jointCodes,he]

theorem top_joint_image {d : ℕ} (hd : 3≤d) (a : Fin (d+1)) (ha : a≠Fin.last d) :
    (hosts (oneOut (Fin.last d)) : Finset (Part (d+2))) ∩ hosts (oneOut a) =
      (jointCodes a).image (host (Fin.last d)) := by
  classical
  ext P
  rw [mem_inter,mem_hosts,mem_hosts,mem_image]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := host_complete (by omega : 4≤d+1) (Fin.last d) P h.1
    refine ⟨c,(top_host_joint hd a ha c).mp ?_,hc⟩
    rw [hc]
    exact h.2
  · rintro ⟨c,hc,rfl⟩
    exact ⟨host_contains (by omega : 4≤d+1) _ _,(top_host_joint hd a ha c).mpr hc⟩

theorem top_joint_count {d : ℕ} (hd : 3≤d) (a : Fin (d+1)) (ha : a≠Fin.last d) :
    ((hosts (oneOut (Fin.last d)) : Finset (Part (d+2))) ∩ hosts (oneOut a)).card =
      2 + if a.succ=(Fin.last d).castSucc then 1 else 0 := by
  classical
  rw [top_joint_image hd a ha,card_image_of_injective _ (host_inj (by omega : 4≤d+1) _),jointCodes_count]

theorem top_avoid_count {d : ℕ} (hd : 3≤d) (a : Fin (d+1)) (ha : a≠Fin.last d) :
    (avoid (oneOut (Fin.last d)) (oneOut a) : Finset (Part (d+2))).card =
      bell (d+2) - (4*(d+1)+2-(if a.succ=(Fin.last d).castSucc then 1 else 0)) := by
  classical
  let P : Finset (Part (d+2)) := hosts (oneOut (Fin.last d))
  let Q : Finset (Part (d+2)) := hosts (oneOut a)
  have hP : P.card=2+2*(d+1) := hosts_count (by omega : 4≤d+1) _
  have hQ : Q.card=2+2*(d+1) := hosts_count (by omega : 4≤d+1) _
  have hI : (P∩Q).card=2+if a.succ=(Fin.last d).castSucc then 1 else 0 := top_joint_count hd a ha
  have hU := card_union_add_card_inter P Q
  have hb : (P∪Q).card ≤ bell (d+2) := card_le_univ _
  rw [avoid_compl,card_compl]
  change bell (d+2)-(P∪Q).card = _
  split_ifs at * <;> omega

/-- Exact positions of the singleton in the three words (zero-based). -/
def top (d : ℕ) : Fin (d+1) := Fin.last d
def penult (d : ℕ) (hd : 3≤d) : Fin (d+1) := ⟨d-1,by omega⟩
def second (d : ℕ) (hd : 3≤d) : Fin (d+1) := ⟨1,by omega⟩

theorem penult_ne_top {d : ℕ} (hd : 3≤d) : penult d hd≠top d := by
  intro h; have hh := congrArg Fin.val h; simp [penult,top] at hh; omega
theorem second_ne_top {d : ℕ} (hd : 3≤d) : second d hd≠top d := by
  intro h; have hh := congrArg Fin.val h; simp [second,top] at hh; omega
theorem second_ne_penult {d : ℕ} (hd : 3≤d) : second d hd≠penult d hd := by
  intro h; have hh := congrArg Fin.val h; simp [second,penult] at hh; omega

theorem penult_succ_eq {d : ℕ} (hd : 3≤d) :
    (penult d hd).succ=(Fin.last d).castSucc := by
  apply Fin.ext
  simp [penult]; omega

theorem second_succ_ne {d : ℕ} (hd : 3≤d) :
    (second d hd).succ≠(Fin.last d).castSucc := by
  intro h; have hh := congrArg Fin.val h; simp [second] at hh; omega

theorem counts {d : ℕ} (hd : 3≤d) :
    (avoid (oneOut (top d)) (oneOut (penult d hd)) : Finset (Part (d+2))).card =
        bell (d+2)-4*(d+1)-1 ∧
    (avoid (oneOut (top d)) (oneOut (second d hd)) : Finset (Part (d+2))).card =
        bell (d+2)-4*(d+1)-2 := by
  have hq := top_avoid_count hd _ (penult_ne_top hd)
  have hr := top_avoid_count hd _ (second_ne_top hd)
  rw [penult_succ_eq hd,if_pos rfl] at hq
  rw [if_neg (second_succ_ne hd)] at hr
  change _ ∧ _
  constructor <;> change _ = _ <;> simp only [top] <;> omega

/-- A cardinality difference of one, including the legitimate lower bound
    on the Bell number that prevents truncated subtraction from hiding it. -/
theorem counts_strict {d : ℕ} (hd : 3≤d) :
    (avoid (oneOut (top d)) (oneOut (penult d hd)) : Finset (Part (d+2))).card =
      (avoid (oneOut (top d)) (oneOut (second d hd)) : Finset (Part (d+2))).card+1 := by
  classical
  let P : Finset (Part (d+2)) := hosts (oneOut (top d))
  let Q : Finset (Part (d+2)) := hosts (oneOut (penult d hd))
  let R : Finset (Part (d+2)) := hosts (oneOut (second d hd))
  have hQ : Q.card=2+2*(d+1) := hosts_count (by omega : 4≤d+1) _
  have hR : R.card=2+2*(d+1) := hosts_count (by omega : 4≤d+1) _
  have hpq : (P∩Q).card=3 := by
    change ((hosts (oneOut (Fin.last d)) : Finset (Part (d+2))) ∩ hosts (oneOut (penult d hd))).card = _
    rw [top_joint_count hd _ (penult_ne_top hd),penult_succ_eq hd]
    norm_num
  have hpr : (P∩R).card=2 := by
    change ((hosts (oneOut (Fin.last d)) : Finset (Part (d+2))) ∩ hosts (oneOut (second d hd))).card = _
    rw [top_joint_count hd _ (second_ne_top hd),if_neg (second_succ_ne hd)] <;> norm_num
  have hU := card_union_add_card_inter P Q
  have hV := card_union_add_card_inter P R
  have hB := card_le_univ (P∪R)
  rw [avoid_compl,avoid_compl,card_compl,card_compl]
  change bell (d+2)-(P∪Q).card = bell (d+2)-(P∪R).card+1
  change (P∪R).card ≤ bell (d+2) at hB
  omega

end Christensen
