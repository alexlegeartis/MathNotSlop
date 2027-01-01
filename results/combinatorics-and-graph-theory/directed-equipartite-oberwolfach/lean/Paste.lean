import Core
open Function
namespace Oberwolfach
noncomputable section
variable {V I W J : Type} {t : ℕ} {E : V → V → Prop} {S : I → V → Prop}

-- The maps on supported paths are forced by the local designs.
def expand (D : Design V I t E S) (v : V → W) (i : I → J)
    (hv : Injective v) (hi : Injective i) :
    Design W J t (fun x y => ∃ a b, v a=x ∧ v b=y ∧ E a b)
      (fun j x => ∃ k a, i k=j ∧ v a=x ∧ S k a) := by
  classical
  let R (j:J) (x y:W) := ∃ k a, i k=j ∧ v a=x ∧ S k a ∧ v (D.next k a)=y
  let f (j:J) (x:W) := if h : ∃ y, R j x y then h.choose else x
  have act (k:I) (a:V) (ha:S k a) : f (i k) (v a) = v (D.next k a) := by
    have H : ∃ y, R (i k) (v a) y := ⟨_, k,a,rfl,rfl,ha,rfl⟩
    unfold f
    rw [dif_pos H]
    obtain ⟨l,b,hl,hb,_,he⟩ := H.choose_spec
    obtain rfl := hi hl
    obtain rfl := hv hb
    exact he.symm
  have it (k:I) (a:V) (ha:S k a) (n:ℕ) :
      (f (i k))^[n] (v a) = v ((D.next k)^[n] a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,act _ _ (iterate_mem D k ha n)]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨k,a,rfl,rfl,ha⟩
    exact ⟨k,_,rfl,(act k a ha).symm,D.closed k a ha⟩
  · rintro _ _ ⟨k,a,rfl,rfl,ha⟩
    exact ⟨a,_,rfl,(act k a ha).symm,D.valid k a ha⟩
  · rintro _ _ ⟨k,a,rfl,rfl,ha⟩
    rw [it k a ha,D.period k a ha]
  · rintro _ _ ⟨k,a,rfl,rfl,ha⟩ n hn ht h
    rw [it k a ha] at h
    exact D.least k a ha n hn ht (hv h)
  · rintro _ _ ⟨a,b,rfl,rfl,hab⟩
    obtain ⟨k,⟨hs,he⟩,hu⟩ := D.cover a b hab
    refine ⟨i k,⟨⟨k,a,rfl,rfl,hs⟩,(act k a hs).trans (congrArg v he)⟩,?_⟩
    rintro _ ⟨⟨l,c,rfl,hc,hl⟩,h⟩
    obtain rfl := hv hc
    exact congrArg i (hu l ⟨hl,hv ((act l _ hl).symm.trans h)⟩)

def paste {Q : Type} {A : Q → V → V → Prop} {B : Q → I → V → Prop}
    (D : ∀ q, Design V I t (A q) (B q))
    (edges : ∀ x y, E x y ↔ ∃ q, A q x y)
    (eu : ∀ x y q r, A q x y → A r x y → q=r)
    (supp : ∀ i x, S i x ↔ ∃ q, B q i x)
    (su : ∀ i x q r, B q i x → B r i x → q=r) :
    Design V I t E S := by
  classical
  let f (i:I) (x:V) := if h : ∃ q, B q i x then (D h.choose).next i x else x
  have act (q:Q) (i:I) (x:V) (h:B q i x) : f i x = (D q).next i x := by
    have H : ∃ q, B q i x := ⟨q,h⟩
    unfold f
    rw [dif_pos H, su i x _ _ H.choose_spec h]
  have it (q:Q) (i:I) (x:V) (h:B q i x) (n:ℕ) :
      (f i)^[n] x = ((D q).next i)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,act q _ _ (iterate_mem (D q) i h n)]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro i x hx
    obtain ⟨q,h⟩ := (supp i x).mp hx
    rw [act q i x h]
    exact (supp _ _).mpr ⟨q,(D q).closed i x h⟩
  · intro i x hx
    obtain ⟨q,h⟩ := (supp i x).mp hx
    rw [act q i x h]
    exact (edges _ _).mpr ⟨q,(D q).valid i x h⟩
  · intro i x hx
    obtain ⟨q,h⟩ := (supp i x).mp hx
    rw [it q i x h,(D q).period i x h]
  · intro i x hx n hn ht
    obtain ⟨q,h⟩ := (supp i x).mp hx
    rw [it q i x h]
    exact (D q).least i x h n hn ht
  · intro x y he
    obtain ⟨q,hq⟩ := (edges x y).mp he
    obtain ⟨i,⟨hs,ha⟩,hu⟩ := (D q).cover x y hq
    refine ⟨i,⟨(supp i x).mpr ⟨q,hs⟩,(act q i x hs).trans ha⟩,?_⟩
    rintro j ⟨hj,h⟩
    obtain ⟨r,hr⟩ := (supp j x).mp hj
    rw [act r j x hr] at h
    have hh := (D r).valid j x hr
    rw [h] at hh
    obtain rfl := eu x y q r hq hh
    exact hu j ⟨hr,h⟩
end
end Oberwolfach
