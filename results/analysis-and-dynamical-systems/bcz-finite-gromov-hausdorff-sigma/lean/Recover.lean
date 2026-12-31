import Triple
import StrongZ
noncomputable section
open Set Function
namespace BCZ

-- A positive scaled marker of full cardinality in a three-factor metric.
-- Its range is a maximal clique, not merely a separated set.
theorem source_middle {d:ℕ} (a:Cube d) (n:ℕ) (hn:d+2≤n) (s:ℝ) (hs:0<s)
    (A C:Code) (hA:A.D.Separating) (hC:C.D.Separating) :
    ∃ f : Fin n→((Fin A.n×Fin (active a n (by omega) s hs.le).n)×Fin C.n),
      (∀ i j,(PD3 A.D (active a n (by omega) s hs.le).D C.D).d (f i) (f j)=s*markLen a i j) ∧
      MaxClique (PD3 A.D (active a n (by omega) s hs.le).D C.D) (range f) := by
  rw [active_pos a n (by omega) s hs]
  let x : Fin A.n := ⟨0,A.hn⟩
  let z : Fin C.n := ⟨0,C.hn⟩
  let f := fun i:Fin n=>((x,i),z)
  refine ⟨f,?_,?_⟩
  · intro i j
    change (A.D.d x x+s*markLen a i j)+C.D.d z z=_
    rw [A.D.self,C.D.self,zero_add,add_zero]
  · have H : range f={p|p.1.1=x∧p.2=z} := by
      ext p; constructor
      · rintro ⟨i,rfl⟩; exact ⟨rfl,rfl⟩
      · intro hp; exact ⟨p.1.2,by apply Prod.ext; apply Prod.ext; exact hp.1.symm; rfl; exact hp.2.symm⟩
    rw [H]
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i≠j := by intro h; have H:=congrArg Fin.val h; dsimp [i,j] at H; omega
    exact middle_max_clique hA hC (fun i j h=>marker_complete a s hs h) x z hij

theorem source_right {d:ℕ} (a:Cube d) (n:ℕ) (hn:d+2≤n) (s:ℝ) (hs:0<s)
    (A B:Code) (hA:A.D.Separating) (hB:B.D.Separating) :
    ∃ f : Fin n→((Fin A.n×Fin B.n)×Fin (active a n (by omega) s hs.le).n),
      (∀ i j,(PD3 A.D B.D (active a n (by omega) s hs.le).D).d (f i) (f j)=s*markLen a i j) ∧
      MaxClique (PD3 A.D B.D (active a n (by omega) s hs.le).D) (range f) := by
  rw [active_pos a n (by omega) s hs]
  let x : Fin A.n := ⟨0,A.hn⟩
  let y : Fin B.n := ⟨0,B.hn⟩
  let f := fun i:Fin n=>((x,y),i)
  refine ⟨f,?_,?_⟩
  · intro i j
    change (A.D.d x x+B.D.d y y)+s*markLen a i j=_
    rw [A.D.self,B.D.self,zero_add,zero_add]
  · have H : range f={p|p.1=(x,y)} := by
      ext p; constructor
      · rintro ⟨i,rfl⟩; rfl
      · intro hp; exact ⟨p.2,Prod.ext hp.symm rfl⟩
    rw [H]
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i≠j := by intro h; have H:=congrArg Fin.val h; dsimp [i,j] at H; omega
    exact right_max_clique hA hB (fun i j h=>marker_complete a s hs h) (x,y) hij

theorem marker_image {d n:ℕ} (a:Cube d) {s:ℝ} {α β:Type*}
    (D:PD α) (E:PD β) (e:α≃β) (he:∀ x y,E.d (e x) (e y)=D.d x y)
    (f:Fin n→α) (hf:∀ i j,D.d (f i) (f j)=s*markLen a i j)
    (hmax:MaxClique D (range f)) :
    (∀ i j,E.d ((e∘f) i) ((e∘f) j)=s*markLen a i j) ∧ MaxClique E (range (e∘f)) := by
  refine ⟨fun i j=>(he _ _).trans (hf i j),?_⟩
  rw [range_comp]
  exact maxClique_iso e he _ hmax

-- Recover a marker from a large maximal clique in another marked product.
-- The base case is excluded using exactly the compact-family packing bound.
theorem recover_marker {d k m l:ℕ} (a b:Cube d) (hk:d+2≤k) (hm:d+2≤m) (hl:d+2≤l)
    (s t u:ℝ) (hs:0<s) (ht:0≤t) (hu:0≤u) (r:ℝ) (hr:0<r) (hrs:r≤s)
    (Y:GH) (hno:∀ f:Fin k→Fin (Rep Y).n,¬Packing (Rep Y).D r f)
    (f:Fin k→((Fin (Rep Y).n×Fin (active b m (by omega) t ht).n)×Fin (active b l (by omega) u hu).n))
    (hf:∀ i j,(PD3 (Rep Y).D (active b m (by omega) t ht).D (active b l (by omega) u hu).D).d (f i) (f j)=s*markLen a i j)
    (hmax:MaxClique (PD3 (Rep Y).D (active b m (by omega) t ht).D (active b l (by omega) u hu).D) (range f)) :
    a=b := by
  let A := Rep Y
  let B := active b m (by omega) t ht
  let C := active b l (by omega) u hu
  let D := PD3 A.D B.D C.D
  have hD : D.Separating := PD.sumProd_sep (PD.sumProd_sep (Rep_sep Y) (active_sep b m (by omega) t ht)) (active_sep b l (by omega) u hu)
  have hpack : Packing D r f := by
    intro i j hn
    rw [hf]
    have H := mul_le_mul_of_nonneg_left (markLen_bounds a hn).1 hs.le
    linarith
  have hinj := packing_injective hr hpack
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hij : i≠j := by intro h; have H:=congrArg Fin.val h; dsimp [i,j] at H; omega
  have hi : f i∈range f := ⟨i,rfl⟩
  have hj : f j∈range f := ⟨j,rfl⟩
  rcases clique_three hmax.1 hi hj (fun h=>hij (hinj h)) with H|H|H
  · exfalso
    apply hno (fun v=>(f v).1.1)
    intro v w hn
    have Hv := H (f v) ⟨v,rfl⟩
    have Hw := H (f w) ⟨w,rfl⟩
    have HH := hpack v w hn
    change r≤(A.D.d (f v).1.1 (f w).1.1+B.D.d (f v).1.2 (f w).1.2)+C.D.d (f v).2 (f w).2 at HH
    rw [Hv.1,Hw.1,Hv.2,Hw.2,B.D.self,C.D.self,add_zero,add_zero] at HH
    exact HH
  · let T := {p:(Fin A.n×Fin B.n)×Fin C.n|p.1.1=(f i).1.1∧p.2=(f i).2}
    have hT : range f⊆T := H
    have hcl : Clique D T := middle_complete_clique (Rep_sep Y) (active_sep b l (by omega) u hu) (active_complete b m (by omega) t ht) _ _
    have hEq : T⊆range f := hmax.2 T hT hcl
    let g := fun v:Fin k=>(f v).1.2
    have hg : Bijective g := by
      refine ⟨?_,?_⟩
      · intro v w he
        apply hinj
        have Hv := H (f v) ⟨v,rfl⟩
        have Hw := H (f w) ⟨w,rfl⟩
        exact Prod.ext (Prod.ext (Hv.1.trans Hw.1.symm) he) (Hv.2.trans Hw.2.symm)
      · intro z
        have hz : (((f i).1.1,z),(f i).2)∈T := ⟨rfl,rfl⟩
        obtain ⟨v,hv⟩ := hEq hz
        exact ⟨v,congrArg (fun p:(Fin A.n×Fin B.n)×Fin C.n=>p.1.2) hv⟩
    let e := Equiv.ofBijective g hg
    have he : ∀ v w,B.D.d (e v) (e w)=s*markLen a v w := by
      intro v w
      have Hv := H (f v) ⟨v,rfl⟩
      have Hw := H (f w) ⟨w,rfl⟩
      have HH := hf v w
      change (A.D.d (f v).1.1 (f w).1.1+B.D.d (f v).1.2 (f w).1.2)+C.D.d (f v).2 (f w).2=_ at HH
      rw [Hv.1,Hw.1,Hv.2,Hw.2,A.D.self,C.D.self,zero_add,add_zero] at HH
      exact HH
    exact (active_decode a b hk hm s t hs ht e he).2
  · let T := {p:(Fin A.n×Fin B.n)×Fin C.n|p.1=(f i).1}
    have hT : range f⊆T := H
    have hcl : Clique D T := right_complete_clique (Rep_sep Y) (active_sep b m (by omega) t ht) (active_complete b l (by omega) u hu) _
    have hEq : T⊆range f := hmax.2 T hT hcl
    let g := fun v:Fin k=>(f v).2
    have hg : Bijective g := by
      refine ⟨?_,?_⟩
      · intro v w he
        apply hinj
        have Hv := H (f v) ⟨v,rfl⟩
        have Hw := H (f w) ⟨w,rfl⟩
        exact Prod.ext (Hv.trans Hw.symm) he
      · intro z
        have hz : ((f i).1,z)∈T := rfl
        obtain ⟨v,hv⟩ := hEq hz
        exact ⟨v,congrArg Prod.snd hv⟩
    let e := Equiv.ofBijective g hg
    have he : ∀ v w,C.D.d (e v) (e w)=s*markLen a v w := by
      intro v w
      have Hv := H (f v) ⟨v,rfl⟩
      have Hw := H (f w) ⟨w,rfl⟩
      have HH := hf v w
      change (A.D.d (f v).1.1 (f w).1.1+B.D.d (f v).1.2 (f w).1.2)+C.D.d (f v).2 (f w).2=_ at HH
      rw [Hv,Hw,A.D.self,B.D.self,zero_add,zero_add] at HH
      exact HH
    exact (active_decode a b hk hl s u hs hu e he).2

end BCZ
