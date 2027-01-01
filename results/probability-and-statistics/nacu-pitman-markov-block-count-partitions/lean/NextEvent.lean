import SampleHistory
namespace EPPF

@[simp] theorem observed_castSucc (s : Path) {n : ℕ} (i : Fin n) :
    observedHistory s i.castSucc ↔ observedHistory s i := by
  constructor
  · intro H j hj
    exact H j.castSucc (by simpa using hj)
  · intro H j hj
    obtain ⟨k,rfl⟩ := earlier (hj.trans (Fin.castSucc_lt_last i))
    exact H k (by simpa using hj)

theorem next_event (n k : ℕ) (h : Fin n→Prop) :
    HistEvent (n+1) (k+1) (nextHistory h) =
      HistEvent n k h ∩ {x : Joint | observedHistory x.2 (Fin.last n)} := by
  ext x
  simp only [HistEvent,Set.mem_setOf_eq,Set.mem_inter_iff]
  constructor
  · rintro ⟨H,hh⟩
    have e := (hh (Fin.last n)).mpr (next_last h)
    have E := (history_increment x.2 (Fin.last n)).mp e
    change blocksSeen x.2 (n+1)=blocksSeen x.2 n+1 at E
    refine ⟨⟨by omega,?_⟩,e⟩
    intro i
    simpa using hh i.castSucc
  · rintro ⟨⟨H,hh⟩,e⟩
    have E := (history_increment x.2 (Fin.last n)).mp e
    change blocksSeen x.2 (n+1)=blocksSeen x.2 n+1 at E
    refine ⟨by omega,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa using e
    | cast j => simpa using hh j
end EPPF
