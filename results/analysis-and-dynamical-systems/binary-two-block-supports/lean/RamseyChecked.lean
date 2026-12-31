import Approximation
open Set Function
namespace BinaryTwoBlock

def rb : ℕ→ℕ→ℕ
| 0,_=>1
| _,0=>1
| p+1,q+1=>rb p (q+1)+rb (p+1) q+1
termination_by p q=>p+q

theorem rb_pos (p q : ℕ) : 0<rb p q := by
  cases p <;> cases q <;> simp [rb]

def Homogeneous {α : Type*} [LinearOrder α] (c : Graph α) (b : Bool) (s : Finset α) : Prop :=
  ∀ x∈s,∀ y∈s,x<y→c x y=b

theorem ramsey_sizes {α : Type*} [LinearOrder α] (c : Graph α) :
    ∀ p q : ℕ,∀ s : Finset α,rb p q≤s.card→
      (∃ t⊆s,t.card=p ∧ Homogeneous c false t) ∨
      (∃ t⊆s,t.card=q ∧ Homogeneous c true t) := by
  intro p
  induction p with
  | zero=>
    intro q s hs
    exact Or.inl ⟨∅,Finset.empty_subset _,rfl,by simp [Homogeneous]⟩
  | succ p ihp=>
    intro q
    induction q with
    | zero=>
      intro s hs
      exact Or.inr ⟨∅,Finset.empty_subset _,rfl,by simp [Homogeneous]⟩
    | succ q ihq=>
      intro s hs
      rw [rb] at hs
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      let v := s.min' hne
      have hv : v∈s := s.min'_mem hne
      let S := s.erase v
      let A := S.filter (fun x=>c v x=false)
      let B := S.filter (fun x=>¬c v x=false)
      have hA : A⊆S := Finset.filter_subset _ _
      have hB : B⊆S := Finset.filter_subset _ _
      have hS : S⊆s := Finset.erase_subset _ _
      have hab : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
      have hsc : S.card=s.card-1 := Finset.card_erase_of_mem hv
      have hlt : ∀ x∈S,v<x := by
        intro x hx
        have h1 := (Finset.mem_erase.mp hx).1
        exact lt_of_le_of_ne (s.min'_le x (hS hx)) h1.symm
      by_cases ha : rb p (q+1)≤A.card
      · rcases ihp (q+1) A ha with ⟨t,ht,htc,hh⟩|⟨t,ht,htc,hh⟩
        · left
          have hnv : v∉t := fun h=>((Finset.mem_erase.mp (hA (ht h))).1) rfl
          refine ⟨insert v t,?_,by rw [Finset.card_insert_of_notMem hnv,htc],?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact hv
            · exact hS (hA (ht hx))
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl|hx
            · rcases Finset.mem_insert.mp hy with rfl|hy
              · exact False.elim (lt_irrefl _ hxy)
              · exact (Finset.mem_filter.mp (ht hy)).2
            · rcases Finset.mem_insert.mp hy with rfl|hy
              · exact False.elim ((not_lt_of_ge (hlt x (hA (ht hx))).le) hxy)
              · exact hh x hx y hy hxy
        · exact Or.inr ⟨t,ht.trans (hA.trans hS),htc,hh⟩
      · have hb : rb (p+1) q≤B.card := by omega
        rcases ihq B hb with ⟨t,ht,htc,hh⟩|⟨t,ht,htc,hh⟩
        · exact Or.inl ⟨t,ht.trans (hB.trans hS),htc,hh⟩
        · right
          have hnv : v∉t := fun h=>((Finset.mem_erase.mp (hB (ht h))).1) rfl
          refine ⟨insert v t,?_,by rw [Finset.card_insert_of_notMem hnv,htc],?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact hv
            · exact hS (hB (ht hx))
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl|hx
            · rcases Finset.mem_insert.mp hy with rfl|hy
              · exact False.elim (lt_irrefl _ hxy)
              · have hne := (Finset.mem_filter.mp (ht hy)).2
                cases he : c v y <;> simp_all
            · rcases Finset.mem_insert.mp hy with rfl|hy
              · exact False.elim ((not_lt_of_ge (hlt x (hB (ht hx))).le) hxy)
              · exact hh x hx y hy hxy

theorem finiteRamsey_proved : FiniteRamsey := by
  intro k
  refine ⟨rb k k,rb_pos _ _,?_⟩
  intro c
  have hh := ramsey_sizes c k k Finset.univ (by simp)
  rcases hh with ⟨t,_,ht,h⟩|⟨t,_,ht,h⟩
  · let e := t.orderEmbOfFin ht
    exact ⟨e,false,fun i j hij=>h _ (t.orderEmbOfFin_mem ht i) _ (t.orderEmbOfFin_mem ht j) (e.strictMono hij)⟩
  · let e := t.orderEmbOfFin ht
    exact ⟨e,true,fun i j hij=>h _ (t.orderEmbOfFin_mem ht i) _ (t.orderEmbOfFin_mem ht j) (e.strictMono hij)⟩

#print axioms finiteRamsey_proved
end BinaryTwoBlock
