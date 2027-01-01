import Paste
namespace Oberwolfach
noncomputable section
open scoped Classical
variable {G A W F J K : Type} {t : ℕ}

def localEdge (g₀ g : G) (x y : (A ⊕ W) × F) :=
  if g = g₀ then equip x y else missing x y
def localSupport (g₀ g : G) (i : J ⊕ K) (x : (A ⊕ W) × F) :=
  if g = g₀ then True else inclSupport i x

set_option maxHeartbeats 3000000 in
def assemble (g₀ : G)
    (fr : Design ((G × A) × F) (G × J) t frameEdge frameSupport)
    (D : Design ((A ⊕ W) × F) (J ⊕ K) t missing inclSupport)
    (H : Design ((A ⊕ W) × F) (J ⊕ K) t equip full) :
    Design (((G × A) ⊕ W) × F) ((G × J) ⊕ K) t equip full := by
  let L (g : G) : Design ((A ⊕ W) × F) (J ⊕ K) t (localEdge g₀ g) (localSupport g₀ g) :=
    if e : g = g₀ then
      Oberwolfach.convert H (by intros; simp [localEdge,e]) (by intros; simp [localSupport,e,full])
    else
      Oberwolfach.convert D (by intros; simp [localEdge,e]) (by intros; simp [localSupport,e])
  let v : (G × A) × F → ((G × A) ⊕ W) × F := fun x => (.inl x.1,x.2)
  let i : G × J → (G × J) ⊕ K := Sum.inl
  let w (g:G) : (A ⊕ W) × F → ((G × A) ⊕ W) × F :=
    fun x => (Sum.map (fun a => (g,a)) id x.1,x.2)
  let j (g:G) : J ⊕ K → (G × J) ⊕ K := Sum.map (fun a => (g,a)) id
  have hv : Function.Injective v := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [v] using h
  have hi : Function.Injective i := by intro x y h; simpa [i] using h
  have hw (g:G) : Function.Injective (w g) := by
    rintro ⟨a|a,b⟩ ⟨c|c,d⟩ h <;> simpa [w] using h
  have hj (g:G) : Function.Injective (j g) := by
    rintro (a|a) (c|c) h <;> simpa [j] using h
  let R : Option G → (((G × A) ⊕ W) × F) → (((G × A) ⊕ W) × F) → Prop
    | none => fun x y => ∃ a b, v a=x ∧ v b=y ∧ frameEdge a b
    | some g => fun x y => ∃ a b, w g a=x ∧ w g b=y ∧ localEdge g₀ g a b
  let S : Option G → ((G × J) ⊕ K) → (((G × A) ⊕ W) × F) → Prop
    | none => fun k x => ∃ l a, i l=k ∧ v a=x ∧ frameSupport l a
    | some g => fun k x => ∃ l a, j g l=k ∧ w g a=x ∧ localSupport g₀ g l a
  have d : ∀ q, Design _ _ t (R q) (S q) := by
    intro q; cases q with
    | none => exact expand fr v i hv hi
    | some g => exact expand (L g) (w g) (j g) (hw g) (hj g)
  refine paste (A := R) (B := S) d ?_ ?_ ?_ ?_
  · rintro ⟨(⟨a,b⟩|a),x⟩ ⟨(⟨c,d'⟩|c),y⟩ <;>
      simp [Option.exists,R,v,w,frameEdge,localEdge,missing,equip,Prod.exists,Sum.exists] <;> grind
  · rintro ⟨(⟨a,b⟩|a),x⟩ ⟨(⟨c,d'⟩|c),y⟩ q r <;> cases q <;> cases r <;>
      simp [R,v,w,frameEdge,localEdge,missing,equip,Prod.exists,Sum.exists] <;> grind
  · rintro (⟨a,b⟩|a) ⟨(⟨c,d'⟩|c),y⟩ <;>
      simp [Option.exists,S,i,j,v,w,frameSupport,localSupport,full,inclSupport,Prod.exists,Sum.exists] <;> grind
  · rintro (⟨a,b⟩|a) ⟨(⟨c,d'⟩|c),y⟩ q r <;> cases q <;> cases r <;>
      simp [S,i,j,v,w,frameSupport,localSupport,full,inclSupport,Prod.exists,Sum.exists] <;> grind
end
end Oberwolfach
