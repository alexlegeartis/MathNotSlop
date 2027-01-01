import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
namespace PDG

/-- The arrow relation is a finite loopless digraph's actual edge relation. -/
def Loopless {V:Type} (R:V→V→Prop):Prop:=∀x,¬R x x
def Oriented {V:Type} (R:V→V→Prop):Prop:=∀x y,R x y→¬R y x

def Sk {V:Type} (R:V→V→Prop) (k:ℕ):Prop:=
  ∀ X:Finset V,X.card=k→∃u:V,u∉X∧∀v∈X,R u v

def SmallDom {V:Type} (R:V→V→Prop) (k:ℕ):Prop:=
  ∀ X:Finset V,X.Nonempty→X.card≤k→∃u:V,∀v∈X,R u v

lemma sk_small {V:Type} [Fintype V] (R:V→V→Prop) {k:ℕ}
    (H:Sk R k) (hk:k≤Fintype.card V):SmallDom R k:=by
  classical
  intro X _ hx
  obtain ⟨Y,hXY,_,hY⟩:=Finset.exists_subsuperset_card_eq
    (t:=Finset.univ) (Finset.subset_univ X) hx (by simpa using hk)
  obtain ⟨u,_,hu⟩:=H Y hY
  exact ⟨u,fun v hv=>hu v (hXY hv)⟩

lemma small_sk {V:Type} (R:V→V→Prop) {k:ℕ} (hk:0<k)
    (H:SmallDom R k) (hl:Loopless R):Sk R k:=by
  intro X hx
  have hn:X.Nonempty:=Finset.card_pos.mp (hx ▸ hk)
  obtain ⟨u,hu⟩:=H X hn hx.le
  exact ⟨u,fun h=>hl u (hu u h),hu⟩

/-- A directed walk is a vertex sequence of the specified length. -/
def Walk {V:Type} (R:V→V→Prop) (n:ℕ) (u v:V):Prop:=
  ∃ f:ℕ→V,f 0=u ∧ f n=v ∧ ∀i<n,R (f i) (f (i+1))
def Closed {V:Type} (R:V→V→Prop) (n:ℕ):Prop:=∃u,Walk R n u u

/-- A directed cycle is a closed walk with distinct vertices before returning. -/
def Cycle {V:Type} (R:V→V→Prop) (n:ℕ):Prop:=
  0<n ∧ ∃ f:ℕ→V,f n=f 0 ∧ (∀i<n,R (f i) (f (i+1))) ∧
    ∀i<n,∀j<n,f i=f j→i=j

def LargeGirth {V:Type} (R:V→V→Prop) (h:ℕ):Prop:=
  ∀n, n≤h→¬Cycle R n

def NoShortWalk {V:Type} (R:V→V→Prop) (h:ℕ):Prop:=
  ∀n,0<n→n≤h→¬Closed R n

lemma walk_zero {V:Type} (R:V→V→Prop) (u:V):Walk R 0 u u:=
  ⟨fun _=>u,rfl,rfl,by omega⟩

lemma walk_one {V:Type} {R:V→V→Prop} {u v:V} (H:R u v):Walk R 1 u v:=by
  refine ⟨fun i=>if i=0 then u else v,by simp,by simp,?_⟩
  intro i hi
  have : i=0:=by omega
  subst i
  simpa using H

lemma walk_append {V:Type} {R:V→V→Prop} {n m:ℕ} {u v w:V}
    (P:Walk R n u v) (Q:Walk R m v w):Walk R (n+m) u w:=by
  obtain ⟨f,hf0,hfn,hf⟩:=P
  obtain ⟨g,hg0,hgm,hg⟩:=Q
  refine ⟨fun i=>if i<n then f i else g (i-n),?_,?_,?_⟩
  · by_cases H:0<n
    · simp [H,hf0]
    · have E:n=0:=by omega
      simp [H,hg0,←hfn,E,hf0]
  · have H:¬n+m<n:=by omega
    simpa [H] using hgm
  · intro i hi
    by_cases A:i<n
    · by_cases B:i+1<n
      · simpa [A,B] using hf i A
      · have E:i+1=n:=by omega
        simp [A,B,E,hg0,←hfn]
        simpa [E] using hf i A
    · have B:¬i+1<n:=by omega
      have E:i+1-n=i-n+1:=by omega
      simpa [A,B,E] using hg (i-n) (by omega)

lemma cycle_closed {V:Type} {R:V→V→Prop} {n:ℕ} (H:Cycle R n):Closed R n:=by
  obtain ⟨_,f,hfn,hf,_⟩:=H
  exact ⟨f 0,f,rfl,hfn,hf⟩

/-- Every positive closed walk contains a simple directed cycle of no greater length. -/
theorem closed_contains_cycle {V:Type} {R:V→V→Prop} {n:ℕ}
    (hn:0<n) (H:Closed R n):∃ d, d≤n ∧ Cycle R d:=by
  classical
  have E:∃ d,0<d∧Closed R d:=⟨n,hn,H⟩
  let d:=Nat.find E
  have Hd:0<d∧Closed R d:=Nat.find_spec E
  have Hle:d≤n:=Nat.find_min' E ⟨hn,H⟩
  obtain ⟨u,f,hf0,hfd,hf⟩:=Hd.2
  refine ⟨d,Hle,Hd.1,f,hfd.trans hf0.symm,hf,?_⟩
  intro i hi j hj hij
  by_contra C
  have aux:∀ a b:ℕ,a<b→b<d→f a=f b→False:=by
    intro a b hab hb he
    have Hpos:0<b-a:=by omega
    have HH:Closed R (b-a):=by
      refine ⟨f a,fun t=>f (a+t),by simp,?_,?_⟩
      · change f (a+(b-a))=f a
        rw [show a+(b-a)=b by omega,←he]
      · intro t ht
        simpa [Nat.add_assoc] using hf (a+t) (by omega)
    exact Nat.not_lt_of_ge (Nat.find_min' E ⟨Hpos,HH⟩) (by omega)
  rcases Nat.lt_or_gt_of_ne C with A|B
  · exact aux i j A hj hij
  · exact aux j i B hi hij.symm

theorem girth_iff_no_walk {V:Type} {R:V→V→Prop} {h:ℕ} :
    LargeGirth R h↔NoShortWalk R h:=by
  constructor
  · intro H n hn hnh Hc
    obtain ⟨d,hd,C⟩:=closed_contains_cycle hn Hc
    exact H d (hd.trans hnh) C
  · intro H n hn C
    exact H n C.1 hn (cycle_closed C)

lemma no_walk_oriented {V:Type} {R:V→V→Prop} {h:ℕ} (hh:2≤h)
    (H:NoShortWalk R h):Oriented R:=by
  intro u v huv hvu
  exact H 2 (by decide) hh ⟨u,walk_append (walk_one huv) (walk_one hvu)⟩

lemma no_walk_loopless {V:Type} {R:V→V→Prop} {h:ℕ} (hh:1≤h)
    (H:NoShortWalk R h):Loopless R:=by
  intro u hu
  exact H 1 (by decide) hh ⟨u,walk_one hu⟩

end PDG
