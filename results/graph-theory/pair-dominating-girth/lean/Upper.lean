import Tournament
namespace PDG
open Finset

/-- The Korándi--Sudakov power argument, for every k, with exact integer
size threshold n≤2^(k^r) and actual directed simple cycles. -/
theorem upper_at_size {k n r:ℕ} (hk:2≤k) (hn:k≤n) (hr:0<r)
    (hs:n≤2^(k^r)) {R:Fin n→Fin n→Prop} (H:Sk R k):
    ∃ d, d≤2*r ∧ Cycle R d:=by
  classical
  by_contra C
  have HG:LargeGirth R (2*r):=fun d hd hc=>C ⟨d,hd,hc⟩
  have HW:=girth_iff_no_walk.mp HG
  let P:=Walk R r
  let T:=complete P
  have HT:Tournament T:=complete_tournament (power_oriented hr HW)
  have HD:SmallDom P (k^r):=power_dom (by omega) (sk_small R H (by simpa using hn)) r
  obtain ⟨D,hD,dom⟩:=small_dom_tournament HT (k^r) (Nat.pow_pos (by omega))
    (Finset.univ:Finset (Fin n)) (by simpa using hs)
  let x:Fin n:=⟨0,by omega⟩
  have Dnon:D.Nonempty:=by
    by_cases A:x∈D
    · exact ⟨x,A⟩
    · obtain ⟨v,hv,_⟩:=dom.2 x (Finset.mem_univ _) A
      exact ⟨v,hv⟩
  obtain ⟨u,hu⟩:=HD D Dnon hD
  have huD:u∉D:=fun A=>HT.loopless u (Or.inl (hu u A))
  obtain ⟨v,hv,hvu⟩:=dom.2 u (Finset.mem_univ _) huD
  exact HT.1 u v (Or.inl (hu v hv)) hvu

end PDG
