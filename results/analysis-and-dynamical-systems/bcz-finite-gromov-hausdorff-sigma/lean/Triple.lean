import Cliques
import Active
noncomputable section
open Set Function
namespace BCZ

abbrev PD3 {α β γ:Type*} (D:PD α) (E:PD β) (F:PD γ) : PD ((α×β)×γ) :=
  (D.sumProd E).sumProd F

theorem edge_project_left {α β:Type*} {D:PD α} {E:PD β} (b:β) (x y:α)
    (h:edge (D.sumProd E) (x,b) (y,b)) : edge D x y := by
  refine ⟨fun h'=>h.1 (by rw [h']),?_⟩
  intro z h1 h2 hz
  apply h.2 (z,b)
  · intro h'; exact h1 (congrArg Prod.fst h')
  · intro h'; exact h2 (congrArg Prod.fst h')
  · simp only [PD.sumProd_dist,E.self,add_zero,hz]

theorem clique_three {α β γ:Type*} {D:PD α} {E:PD β} {F:PD γ}
    {S:Set ((α×β)×γ)} (hS:Clique (PD3 D E F) S)
    {x y:(α×β)×γ} (hx:x∈S) (hy:y∈S) (hne:x≠y) :
    (∀ z∈S,z.1.2=x.1.2∧z.2=x.2) ∨
    (∀ z∈S,z.1.1=x.1.1∧z.2=x.2) ∨
    (∀ z∈S,z.1=x.1) := by
  rcases clique_product_fiber hS hx hy hne with H|H
  · exact Or.inr (Or.inr H)
  · let S' := Prod.fst '' S
    have H' : Clique (D.sumProd E) S' := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ huv
      have hh := hS _ hu _ hv (fun h=>huv (congrArg Prod.fst h))
      have hu' := H u hu
      have hv' := H v hv
      have hU : u=(u.1,x.2) := Prod.ext rfl hu'
      have hV : v=(v.1,x.2) := Prod.ext rfl hv'
      rw [hU,hV] at hh
      exact edge_project_left x.2 _ _ hh
    have hx' : x.1∈S' := ⟨x,hx,rfl⟩
    have hy' : y.1∈S' := ⟨y,hy,rfl⟩
    have hne' : x.1≠y.1 := fun hh=>hne (Prod.ext hh (H y hy).symm)
    rcases clique_product_fiber H' hx' hy' hne' with G|G
    · exact Or.inr (Or.inl (fun z hz=>⟨G _ ⟨z,hz,rfl⟩,H z hz⟩))
    · exact Or.inl (fun z hz=>⟨G _ ⟨z,hz,rfl⟩,H z hz⟩)

theorem middle_complete_clique {α β γ:Type*} {D:PD α} {E:PD β} {F:PD γ}
    (hD:D.Separating) (hF:F.Separating) (hE:∀ x y:β,x≠y→edge E x y)
    (a:α) (c:γ) :
    Clique (PD3 D E F) {p|p.1.1=a∧p.2=c} := by
  rintro ⟨⟨x,u⟩,z⟩ ⟨hx,hz⟩ ⟨⟨y,v⟩,w⟩ ⟨hy,hw⟩ h
  change x=a at hx; change z=c at hz
  change y=a at hy; change w=c at hw
  subst x z y w
  have hn : u≠v := fun he=>h (by rw [he])
  exact product_edge_fixed_right hF _ _ _ (product_edge_fixed_left hD _ _ _ (hE _ _ hn))

theorem right_complete_clique {α β γ:Type*} {D:PD α} {E:PD β} {F:PD γ}
    (hD:D.Separating) (hE:E.Separating) (hF:∀ x y:γ,x≠y→edge F x y)
    (a:α×β) : Clique (PD3 D E F) {p|p.1=a} := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy h
  change x=a at hx; change y=a at hy
  subst x y
  have hn : u≠v := fun he=>h (by rw [he])
  exact product_edge_fixed_left (PD.sumProd_sep hD hE) _ _ _ (hF _ _ hn)

theorem middle_max_clique {α β γ:Type*} {D:PD α} {E:PD β} {F:PD γ}
    (hD:D.Separating) (hF:F.Separating) (hE:∀ x y:β,x≠y→edge E x y)
    (a:α) (c:γ) {u v:β} (huv:u≠v) :
    MaxClique (PD3 D E F) {p|p.1.1=a∧p.2=c} := by
  refine ⟨middle_complete_clique hD hF hE a c,?_⟩
  intro T hT hcl z hz
  have hx : ((a,u),c)∈T := hT ⟨rfl,rfl⟩
  have hy : ((a,v),c)∈T := hT ⟨rfl,rfl⟩
  have hn : ((a,u),c)≠((a,v),c) := by intro h; exact huv (congrArg (fun p:(α×β)×γ=>p.1.2) h)
  rcases clique_three hcl hx hy hn with H|H|H
  · exact False.elim (huv (H _ hy).1.symm)
  · exact H _ hz
  · have HH := H _ hy
    exact False.elim (huv (congrArg Prod.snd HH).symm)

theorem right_max_clique {α β γ:Type*} {D:PD α} {E:PD β} {F:PD γ}
    (hD:D.Separating) (hE:E.Separating) (hF:∀ x y:γ,x≠y→edge F x y)
    (a:α×β) {u v:γ} (huv:u≠v) :
    MaxClique (PD3 D E F) {p|p.1=a} := by
  refine ⟨right_complete_clique hD hE hF a,?_⟩
  intro T hT hcl z hz
  have hx : (a,u)∈T := hT rfl
  have hy : (a,v)∈T := hT rfl
  have hn : (a,u)≠(a,v) := by intro h; exact huv (congrArg Prod.snd h)
  rcases clique_three hcl hx hy hn with H|H|H
  · exact False.elim (huv (H _ hy).2.symm)
  · exact False.elim (huv (H _ hy).2.symm)
  · exact H _ hz

theorem active_complete {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s) :
    ∀ x y:Fin (active a n hn s hs).n,x≠y→edge (active a n hn s hs).D x y := by
  by_cases hp : 0<s
  · rw [active_pos a n hn s hp]
    exact fun x y h=>marker_complete a s hp h
  · have he:s=0 := by linarith
    subst s; rw [active_zero]
    intro x y h
    exact False.elim (h (Subsingleton.elim _ _))

theorem active_decode {d n m:ℕ} (a b:Cube d) (hn:d+2≤n) (hm:d+2≤m)
    (s t:ℝ) (hs:0<s) (ht:0≤t)
    (e:Fin n≃Fin (active b m (by omega) t ht).n)
    (he:∀ x y,(active b m (by omega) t ht).D.d (e x) (e y)=s*markLen a x y) :
    n=m∧a=b := by
  by_cases hp : 0<t
  · revert he e
    rw [active_pos b m (by omega) t hp]
    intro e he
    obtain ⟨_,h1,h2⟩ := marker_similarity_decode a b hn hm s t hs hp e (fun x y=>(he x y).symm)
    exact ⟨h1,h2⟩
  · have h0:t=0 := by linarith
    subst t
    simp only [active,dif_neg (by norm_num : ¬(0:ℝ)<0)] at e
    have H := Fintype.card_congr e
    simp only [Fintype.card_fin] at H
    change n=1 at H
    omega

end BCZ
