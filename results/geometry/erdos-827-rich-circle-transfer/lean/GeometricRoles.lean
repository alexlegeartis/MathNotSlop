import Radius
import Circles

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

theorem at_most_two_radius_completions (p : Fin n → Point)
    (pinj : Function.Injective p)
    (R : Finset (Fin n) → ℝ)
    (centers : ∀ x a b : Fin n, x ≠ a → x ≠ b → a ≠ b →
      ∃ c, squareDist c (p x) = R {x,a,b} ∧ squareDist c (p a) = R {x,a,b}
        ∧ squareDist c (p b) = R {x,a,b})
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card ≤ 3)
    (a b : Fin n) (r : ℝ) (hab : a ≠ b) :
    (Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ R {z,a,b} = r)).card ≤ 2 := by
  classical
  by_contra! H
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp H
  obtain ⟨_, hxa,hxb,hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hya,hyb,hyr⟩ := Finset.mem_filter.mp hy
  obtain ⟨_, hza,hzb,hzr⟩ := Finset.mem_filter.mp hz
  obtain ⟨c,hcx,hca,hcb⟩ := centers x a b hxa hxb hab
  obtain ⟨d,hdy,hda,hdb⟩ := centers y a b hya hyb hab
  obtain ⟨e,hez,hea,heb⟩ := centers z a b hza hzb hab
  rw [hxr] at hcx hca hcb
  rw [hyr] at hdy hda hdb
  rw [hzr] at hez hea heb
  have separate (w v : Fin n) (q : Point) (hwa : w ≠ a) (hwb : w ≠ b)
      (hva : v ≠ a) (hvb : v ≠ b) (hwv : w ≠ v)
      (hqa : squareDist q (p a) = r) (hqb : squareDist q (p b) = r)
      (hqw : squareDist q (p w) = r) (hqv : squareDist q (p v) = r) : False := by
    have hCard : ({w,v,a,b} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hwv,hwa,hwb]),
          Finset.card_insert_of_notMem (by simp [hva,hvb]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hsub : ({w,v,a,b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => squareDist q (p z) = r) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    have hle := (Finset.card_le_card hsub).trans (noFour q r)
    rw [hCard] at hle
    omega
  have hcd : c ≠ d := by
    intro h
    exact separate x y c hxa hxb hya hyb hxy hca hcb hcx (h ▸ hdy)
  rcases two_centers (p a) (p b) c d e r (pinj.ne hab) hcd hca hcb hda hdb hea heb with he|he
  · exact separate x z c hxa hxb hza hzb hxz hca hcb hcx (he ▸ hez)
  · exact separate y z d hya hyb hza hzb hyz hda hdb hdy (he ▸ hez)

theorem geometric_six_roles (p : Fin n → Point)
    (pinj : Function.Injective p) (R : Finset (Fin n) → ℝ)
    (centers : ∀ x a b : Fin n, x ≠ a → x ≠ b → a ≠ b →
      ∃ c, squareDist c (p x) = R {x,a,b} ∧ squareDist c (p a) = R {x,a,b}
        ∧ squareDist c (p b) = R {x,a,b})
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card ≤ 3)
    (S : Finset (Fin 6 → Fin n)) (H : ∀ x ∈ S, hasDisjointRadiusCollision R x)
    (I : Finset (Fin 6)) (k : Fin 6) (hk : k ∉ I) (a : Fin 6 → Fin n)
    (fixed : ∀ x ∈ S, ∀ i ∈ I, x i = a i) :
    S.card ≤ 2*n^(6-(I.card+1)) :=
  six_roles_fixed R (at_most_two_radius_completions p pinj R centers noFour) S H I k hk a fixed

#print axioms at_most_two_radius_completions
#print axioms geometric_six_roles
end
end OSP.Erdos827
