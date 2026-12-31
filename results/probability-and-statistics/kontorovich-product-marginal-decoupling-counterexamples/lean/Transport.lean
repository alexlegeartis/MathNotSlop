import Histories
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

def transport {X Y : Type*} (e : X≃Y) (w : Weight X) : Weight Y :=
  fun y=>w (e.symm y)

theorem transport_at {X Y : Type*} (e : X≃Y) (w : Weight X) (x : X) :
    transport e w (e x)=w x := by simp [transport]

theorem transport_total {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y) (w : Weight X) :
    ∑y,transport e w y=∑x,w x :=
  (Fintype.sum_equiv e w (transport e w) (fun x=>(transport_at e w x).symm)).symm

theorem transport_full {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y) {w : Weight X}
    (hw : FullSupport w) : FullSupport (transport e w) :=
  ⟨⟨fun y=>hw.1.1 (e.symm y),(transport_total e w).trans hw.1.2⟩,fun y=>hw.2 (e.symm y)⟩

theorem transport_expect {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y)
    (w : Weight X) (f : X→ℝ) : expect (transport e w) (fun y=>f (e.symm y))=expect w f := by
  unfold expect
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [transport]

theorem transport_mass {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y)
    (w : Weight X) (A : Set X) : mass (transport e w) (e.symm ⁻¹' A)=mass w A := by
  classical
  unfold mass
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [transport]

theorem push_equiv {X Y U V : Type*} [Fintype X] [Fintype Y] (e : X≃Y) (d : U≃V)
    (w : Weight X) (f : X→U) (g : Y→V) (hf : ∀x,g (e x)=d (f x)) (z : U) :
    pushWeight (transport e w) g (d z)=pushWeight w f z := by
  classical
  unfold pushWeight mass
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [hf x,transport]

theorem conditional_equiv {X Y U V : Type*} [Fintype X] [Fintype Y] (e : X≃Y)
    (d : U≃V) (w : Weight X) (f : X→U) (g : Y→V) (hf : ∀x,g (e x)=d (f x)) (z : U) :
    conditional (transport e w) g (d z)=transport e (conditional w f z) := by
  classical
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [transport_at,conditional,conditional,push_equiv e d w f g hf]
  simp [restrictWeight,hf x,transport]

theorem transport_tv {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y) (w v : Weight X) :
    tv (transport e w) (transport e v)=tv w v := by
  unfold tv
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [transport]

abbrev FinWord (n : ℕ) := Fin n→Bool
abbrev FinPrefix {n : ℕ} (i : Fin n) := {k : Fin n // k≤i}→Bool
abbrev FinSuffix {n : ℕ} (j : Fin n) := {k : Fin n // j≤k}→Bool

def finPrefixBits {n : ℕ} (i : Fin n) (y : FinWord n) : FinPrefix i :=
  fun k=>y k.val

def finSuffixBits {n : ℕ} (j : Fin n) (y : FinWord n) : FinSuffix j :=
  fun k=>y k.val

def prefixIndexEquiv {m : ℕ} (i : Coord m) :
    {k : Coord m // num k≤num i}≃{k : Fin (2*m) // k≤coordEquiv m i} :=
  (coordEquiv m).subtypeEquiv (fun _=>Iff.rfl)

def suffixIndexEquiv {m : ℕ} (j : Coord m) :
    {k : Coord m // num j≤num k}≃{k : Fin (2*m) // coordEquiv m j≤k} :=
  (coordEquiv m).subtypeEquiv (fun _=>Iff.rfl)

def prefixEquiv {m : ℕ} (i : Coord m) : PrefixWord i≃FinPrefix (coordEquiv m i) :=
  Equiv.arrowCongr (prefixIndexEquiv i) (Equiv.refl Bool)

def suffixEquiv {m : ℕ} (j : Coord m) : SuffixWord j≃FinSuffix (coordEquiv m j) :=
  Equiv.arrowCongr (suffixIndexEquiv j) (Equiv.refl Bool)

theorem prefix_commute {m : ℕ} (i : Coord m) (x : BlockWord m) :
    finPrefixBits (coordEquiv m i) (wordEquiv m x)=prefixEquiv i (prefixBits i x) := by
  funext k
  obtain ⟨r,rfl⟩:=(prefixIndexEquiv i).surjective k
  change wordEquiv m x (coordEquiv m r.val) =
    prefixBits i x ((prefixIndexEquiv i).symm (prefixIndexEquiv i r))
  rw [Equiv.symm_apply_apply,wordEquiv_bit]
  rfl

theorem suffix_commute {m : ℕ} (j : Coord m) (x : BlockWord m) :
    finSuffixBits (coordEquiv m j) (wordEquiv m x)=suffixEquiv j (suffixBits j x) := by
  funext k
  obtain ⟨r,rfl⟩:=(suffixIndexEquiv j).surjective k
  change wordEquiv m x (coordEquiv m r.val) =
    suffixBits j x ((suffixIndexEquiv j).symm (suffixIndexEquiv j r))
  rw [Equiv.symm_apply_apply,wordEquiv_bit]
  rfl

/-- Literal source conditional suffix distribution for binary words in
Fin n, indexed by the original consecutive coordinates. -/
def finSuffixLaw {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) (h : FinWord n) : Weight (FinSuffix j) :=
  pushWeight (conditional w (finPrefixBits i) (finPrefixBits i h)) (finSuffixBits j)

theorem fin_suffix_transport {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h : BlockWord m) :
    finSuffixLaw (transport (wordEquiv m) w) (coordEquiv m i) (coordEquiv m j) (wordEquiv m h)=
      transport (suffixEquiv j) (sourceSuffixLaw w i j h) := by
  unfold finSuffixLaw sourceSuffixLaw
  rw [prefix_commute,conditional_equiv (wordEquiv m) (prefixEquiv i) w _ _ (prefix_commute i)]
  funext z
  obtain ⟨s,rfl⟩ := (suffixEquiv j).surjective z
  rw [transport_at]
  exact push_equiv (wordEquiv m) (suffixEquiv j) _ _ _ (suffix_commute j) s

def finSameBefore {n : ℕ} (i : Fin n) (h k : FinWord n) : Prop :=
  ∀r,i>r→h r=k r

theorem fin_before_equiv {m : ℕ} (i : Coord m) (h k : BlockWord m) :
    finSameBefore (coordEquiv m i) (wordEquiv m h) (wordEquiv m k) ↔ SameBefore i h k := by
  constructor
  · intro H j hj
    have H' := H (coordEquiv m j) hj
    rwa [wordEquiv_bit,wordEquiv_bit] at H'
  · intro H j hj
    obtain ⟨r,rfl⟩ := (coordEquiv m).surjective j
    rw [wordEquiv_bit,wordEquiv_bit]
    exact H r hj

end
end Kontorovich
