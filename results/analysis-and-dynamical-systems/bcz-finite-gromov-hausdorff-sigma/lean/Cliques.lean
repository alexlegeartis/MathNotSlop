import Operations
import Marker
noncomputable section
open Set Function
namespace BCZ

def edge {α:Type*} (D:PD α) (x y:α) : Prop :=
  x≠y ∧ ∀ z,z≠x→z≠y→D.d x y ≠ D.d x z+D.d z y

theorem edge_iso {α β:Type*} {D:PD α} {E:PD β} (e:α≃β)
    (he:∀ x y,E.d (e x) (e y)=D.d x y) (x y:α) :
    edge D x y ↔ edge E (e x) (e y) := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨fun h=>hne (e.injective h),?_⟩
    intro z h1 h2 hz
    have H := h (e.symm z) (fun h=>h1 (by rw [← h,Equiv.apply_symm_apply])) (fun h=>h2 (by rw [← h,Equiv.apply_symm_apply]))
    have hh := he (e.symm z) y
    have hh' := he x (e.symm z)
    rw [Equiv.apply_symm_apply] at hh hh'
    rw [he x y,hh,hh'] at hz
    exact H hz
  · rintro ⟨hne,h⟩
    refine ⟨fun h=>hne (congrArg e h),?_⟩
    intro z h1 h2 hz
    exact h (e z) (fun h=>h1 (e.injective h)) (fun h=>h2 (e.injective h)) (by simpa only [he] using hz)

theorem product_edge_one {α β:Type*} {D:PD α} {E:PD β} {x y:α×β}
    (h:edge (D.sumProd E) x y) : x.1=y.1 ∨ x.2=y.2 := by
  by_contra hn
  push Not at hn
  apply h.2 (x.1,y.2)
  · intro h'; exact hn.2 (congrArg Prod.snd h').symm
  · intro h'
    have hh := congrArg (fun p:α×β=>p.1) h'
    exact hn.1 hh
  · simp only [PD.sumProd_dist,D.self,E.self,zero_add,add_zero]
    ring

theorem product_edge_fixed_left {α β:Type*} {D:PD α} {E:PD β}
    (hD:D.Separating) (a:α) (x y:β) (h:edge E x y) :
    edge (D.sumProd E) (a,x) (a,y) := by
  refine ⟨fun h'=>h.1 (congrArg Prod.snd h'),?_⟩
  rintro ⟨b,z⟩ h1 h2 hEq
  simp only [PD.sumProd_dist,D.self,zero_add,D.symm b a] at hEq
  have H := E.tri x z y
  have HD := D.nonneg a b
  have hab : D.d a b=0 := by linarith
  have he := hD a b hab
  subst b
  exact h.2 z (fun he=>h1 (by rw [he])) (fun he=>h2 (by rw [he])) (by simpa only [D.self,zero_add] using hEq)

theorem product_edge_fixed_right {α β:Type*} {D:PD α} {E:PD β}
    (hE:E.Separating) (b:β) (x y:α) (h:edge D x y) :
    edge (D.sumProd E) (x,b) (y,b) := by
  refine ⟨fun h'=>h.1 (congrArg Prod.fst h'),?_⟩
  rintro ⟨z,a⟩ h1 h2 hEq
  simp only [PD.sumProd_dist,E.self,add_zero,E.symm a b] at hEq
  have H := D.tri x z y
  have HE := E.nonneg b a
  have hab : E.d b a=0 := by linarith
  have he := hE b a hab
  subst a
  exact h.2 z (fun he=>h1 (by rw [he])) (fun he=>h2 (by rw [he])) (by simpa only [E.self,add_zero] using hEq)

def Clique {α:Type*} (D:PD α) (S:Set α) : Prop :=
  ∀ x∈S,∀ y∈S,x≠y→edge D x y

def MaxClique {α:Type*} (D:PD α) (S:Set α) : Prop :=
  Clique D S ∧ ∀ T, S⊆T→Clique D T→T⊆S

theorem maxClique_iso {α β:Type*} {D:PD α} {E:PD β}
    (e:α≃β) (he:∀ x y,E.d (e x) (e y)=D.d x y)
    (S:Set α) (h:MaxClique D S) : MaxClique E (e '' S) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    exact (edge_iso e he _ _).mp (h.1 _ hx _ hy (fun h=>hn (congrArg e h)))
  · intro T hST hT b hb
    let T' := e ⁻¹' T
    have hST' : S⊆T' := fun a ha=>hST ⟨a,ha,rfl⟩
    have hT' : Clique D T' := by
      intro x hx y hy hn
      exact (edge_iso e he _ _).mpr (hT _ hx _ hy (fun h=>hn (e.injective h)))
    have HH : T'⊆S := h.2 T' hST' hT'
    exact ⟨e.symm b,HH (show e.symm b ∈ T' by simpa [T'] using hb),e.apply_symm_apply _⟩

theorem clique_product_fiber {α β:Type*} {D:PD α} {E:PD β}
    {S:Set (α×β)} (hS:Clique (D.sumProd E) S)
    {x y:α×β} (hx:x∈S) (hy:y∈S) (hne:x≠y) :
    (∀ z∈S,z.1=x.1) ∨ (∀ z∈S,z.2=x.2) := by
  rcases product_edge_one (hS _ hx _ hy hne) with he|he
  · left
    have hn : x.2≠y.2 := fun h=>hne (Prod.ext he h)
    intro z hz
    by_contra hzx
    have hzy : z.1≠y.1 := by rw [← he]; exact hzx
    have h1 := product_edge_one (hS _ hz _ hx (fun h=>hzx (congrArg Prod.fst h)))
    have h2 := product_edge_one (hS _ hz _ hy (fun h=>hzy (congrArg Prod.fst h)))
    exact hn ((h1.resolve_left hzx).symm.trans (h2.resolve_left hzy))
  · right
    have hn : x.1≠y.1 := fun h=>hne (Prod.ext h he)
    intro z hz
    by_contra hzx
    have hzy : z.2≠y.2 := by rw [← he]; exact hzx
    have h1 := product_edge_one (hS _ hz _ hx (fun h=>hzx (congrArg Prod.snd h)))
    have h2 := product_edge_one (hS _ hz _ hy (fun h=>hzy (congrArg Prod.snd h)))
    exact hn ((h1.resolve_right hzx).symm.trans (h2.resolve_right hzy))

theorem marker_complete {d n:ℕ} (a:Cube d) (s:ℝ) (hs:0<s) {x y:Fin n} (hne:x≠y) :
    edge ((markerPD a).scale s hs.le) x y := by
  refine ⟨hne,?_⟩
  intro z hzx hzy
  have H := mul_lt_mul_of_pos_left (marker_strict a hzx.symm hzy hne) hs
  change s*(markerPD a).d x y ≠ s*(markerPD a).d x z+s*(markerPD a).d z y
  rw [← mul_add]; exact H.ne

-- Complete marker graph gives a full maximal fibre when it has at least two points.
theorem complete_right_fiber {α β:Type*} {D:PD α} {E:PD β}
    (hD:D.Separating) (hc:∀ x y:β,x≠y→edge E x y)
    (a:α) (x y:β) (hne:x≠y) : MaxClique (D.sumProd E) {p|p.1=a} := by
  constructor
  · rintro ⟨b,u⟩ hb ⟨c,v⟩ hc' hn
    change b=a at hb; change c=a at hc'
    subst b c
    exact product_edge_fixed_left hD a u v (hc u v (fun h=>hn (by rw [h])))
  · intro T hT hcl z hz
    have hx : (a,x)∈T := hT rfl
    have hy : (a,y)∈T := hT rfl
    rcases clique_product_fiber hcl hx hy (fun h=>hne (congrArg Prod.snd h)) with H|H
    · exact H _ hz
    · exact False.elim (hne (H _ hy).symm)

theorem complete_left_fiber {α β:Type*} {D:PD α} {E:PD β}
    (hE:E.Separating) (hc:∀ x y:α,x≠y→edge D x y)
    (b:β) (x y:α) (hne:x≠y) : MaxClique (D.sumProd E) {p|p.2=b} := by
  constructor
  · rintro ⟨u,a⟩ ha ⟨v,c⟩ hc' hn
    change a=b at ha; change c=b at hc'
    subst a c
    exact product_edge_fixed_right hE b u v (hc u v (fun h=>hn (by rw [h])))
  · intro T hT hcl z hz
    have hx : (x,b)∈T := hT rfl
    have hy : (y,b)∈T := hT rfl
    rcases clique_product_fiber hcl hx hy (fun h=>hne (congrArg Prod.fst h)) with H|H
    · exact False.elim (hne (H _ hy).symm)
    · exact H _ hz

end BCZ
