import Board
namespace WQ
open Finset
lemma good_iff_conventional {s w : ℕ} {p : Board} :
    Good s w p ↔
      (∀ r ∈ p, s≤r.1 ∧ r.1≤w ∧ r.2<r.1) ∧
      p.Pairwise (fun r u => u.1≤r.1) ∧ (p.map Prod.snd).Nodup := by
  induction p generalizing w with
  | nil => simp [Good]
  | cons r p ih =>
    constructor
    · rintro ⟨hs,hw,hj,hn,ht⟩
      have ⟨H,K,L⟩ := ih.mp ht
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun u hu => (H u hu).2.1,K⟩,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with he|hu
        · subst u; exact ⟨hs,hw,hj⟩
        · obtain ⟨h1,h2,h3⟩ := H u hu
          exact ⟨h1,h2.trans hw,h3⟩
      · simp only [List.map_cons,List.nodup_cons]
        exact ⟨by simpa [used] using hn,L⟩
    · rintro ⟨H,K,L⟩
      obtain ⟨hs,hw,hj⟩ := H r (by simp)
      obtain ⟨Hpair,Ktail⟩ := List.pairwise_cons.mp K
      simp only [List.map_cons,List.nodup_cons] at L
      exact ⟨hs,hw,hj,by simpa [used] using L.1,
        ih.mpr ⟨fun u hu => ⟨(H u (List.mem_cons_of_mem _ hu)).1,Hpair u hu,
          (H u (List.mem_cons_of_mem _ hu)).2.2⟩,Ktail,L.2⟩⟩
end WQ
