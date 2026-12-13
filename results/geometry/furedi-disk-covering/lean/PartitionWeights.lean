import BudgetSplit

namespace OSP.Furedi

theorem lift_partition {α β : Type} (f : α → β) (packs : List (List β)) (rs : List α)
    (h : packs.flatten = rs.map f) :
    ∃ qs : List (List α), qs.map (List.map f) = packs ∧ qs.flatten = rs := by
  induction packs generalizing rs with
  | nil =>
    have e : rs = [] := by simpa using h.symm
    subst rs
    exact ⟨[],rfl,rfl⟩
  | cons p tail ih =>
    change p ++ tail.flatten = rs.map f at h
    have hp : (rs.take p.length).map f = p := by
      have hh := congrArg (List.take p.length) h.symm
      simpa [List.map_take,List.take_append_length] using hh
    have ht : tail.flatten = (rs.drop p.length).map f := by
      have hh := congrArg (List.drop p.length) h
      simpa [List.map_drop,List.drop_append_length] using hh
    obtain ⟨qs,hq,hflat⟩ := ih _ ht
    exact ⟨rs.take p.length::qs, by simp [hp,hq], by simp [hflat]⟩

theorem split_radii (rs : List ℝ) (n : ℕ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hxs : ∀ a ∈ rs, a^2 ≤ c)
    (ht : (n+1 : ℝ)*b+n*c ≤ (rs.map (·^2)).sum) :
    ∃ packs : List (List ℝ), packs.length = n+1 ∧ packs.flatten = rs ∧
      ∀ p ∈ packs, b ≤ (p.map (·^2)).sum ∧ ∀ r ∈ p, r ∈ rs := by
  obtain ⟨ps,hl,hf,hb⟩ := split_budgets (rs.map (·^2)) n b c hb hc
    (by intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact hxs x hx) ht
  obtain ⟨qs,hq,hf⟩ := lift_partition (fun r : ℝ => r^2) ps rs hf
  have hh := congrArg List.length hq
  rw [List.length_map] at hh
  refine ⟨qs,hh.trans hl,hf,?_⟩
  intro p hp
  constructor
  · apply hb
    rw [← hq]
    exact List.mem_map_of_mem hp
  · intro r hr
    rw [← hf]
    exact List.mem_flatten.mpr ⟨p,hp,hr⟩

#print axioms split_radii
end OSP.Furedi
