import Upper
import Mathlib.Order.Lattice.Nat
namespace PDG

/-- Minimum positive simple directed cycle length, with default 0 when
there is no cycle. Every graph used in the theorem has a cycle. -/
noncomputable def girth {V:Type} (R:V→V→Prop):ℕ:=by
  classical
  exact if H:∃d,Cycle R d then Nat.find H else 0

lemma girth_cycle {V:Type} {R:V→V→Prop} (H:∃d,Cycle R d):Cycle R (girth R):=by
  classical
  unfold girth
  rw [dif_pos H]
  exact Nat.find_spec H

lemma girth_le {V:Type} {R:V→V→Prop} {d:ℕ} (H:Cycle R d):girth R≤d:=by
  classical
  have E:∃l,Cycle R l:=⟨d,H⟩
  unfold girth
  rw [dif_pos E]
  exact Nat.find_min' E H

lemma girth_gt {V:Type} {R:V→V→Prop} {h:ℕ} (H:∃d,Cycle R d) (HG:LargeGirth R h):
    h<girth R:=by
  by_contra! C
  exact HG _ C (girth_cycle H)

/-- For `o=true` restrict to oriented graphs; `o=false` permits opposite arcs. -/
def Admissible {n:ℕ} (k:ℕ) (o:Bool) (R:Fin n→Fin n→Prop):Prop:=
  Loopless R ∧ Sk R k ∧ (o=true→Oriented R)

def GirthValues (n k:ℕ) (o:Bool):Set ℕ:=
  {d|∃ R:Fin n→Fin n→Prop,Admissible k o R∧girth R=d}

noncomputable def maxGirth (n k:ℕ) (o:Bool):ℕ:=sSup (GirthValues n k o)

lemma values_upper {k n r:ℕ} (hk:2≤k) (hn:k≤n) (hr:0<r) (hs:n≤2^(k^r)) (o:Bool):
    ∀d∈GirthValues n k o,d≤2*r:=by
  intro d hd
  obtain ⟨R,H,hrd⟩:=hd
  obtain ⟨l,hl,C⟩:=upper_at_size hk hn hr hs H.2.1
  rw [←hrd]
  exact (girth_le C).trans hl

lemma values_bdd {k n r:ℕ} (hk:2≤k) (hn:k≤n) (hr:0<r) (hs:n≤2^(k^r)) (o:Bool):
    BddAbove (GirthValues n k o):=⟨2*r,values_upper hk hn hr hs o⟩

lemma max_attained {n k:ℕ} {o:Bool} (Hne:(GirthValues n k o).Nonempty)
    (Hb:BddAbove (GirthValues n k o)):
    ∃R:Fin n→Fin n→Prop,Admissible k o R∧girth R=maxGirth n k o:=
  Nat.sSup_mem Hne Hb

lemma max_upper {k n r:ℕ} (hk:2≤k) (hn:k≤n) (hr:0<r) (hs:n≤2^(k^r)) (o:Bool)
    (Hne:(GirthValues n k o).Nonempty):maxGirth n k o≤2*r:=
  csSup_le Hne (values_upper hk hn hr hs o)

lemma max_ge {n k:ℕ} {o:Bool} (Hb:BddAbove (GirthValues n k o))
    {R:Fin n→Fin n→Prop} (H:Admissible k o R):girth R≤maxGirth n k o:=
  le_csSup Hb ⟨R,H,rfl⟩

end PDG
