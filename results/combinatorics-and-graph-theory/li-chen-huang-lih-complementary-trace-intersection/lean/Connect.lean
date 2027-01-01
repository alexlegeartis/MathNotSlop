import Layers
open Finset
namespace Trace
variable {n d : ℕ}
theorem distinct_stars_disjoint {s b : ℕ} (hb : 0<b) (hs : 2*b≤s)
    (i j : Fin s) (hij : i≠j) :
    ∃ U ∈ star (k:=b) i, ∃ V ∈ star (k:=b) j, Disjoint U.val V.val := by
  let R : Finset (Fin s) := ({j}ᶜ : Finset (Fin s))
  obtain ⟨U,hUI,hUR,hU⟩ := exists_subsuperset_card_eq
    (s:={i}) (t:=R) (n:=b) (by simp [R,hij.symm]) (by simpa) (by simp [R,card_compl]; omega)
  let u : Layer s b := ⟨U,hU⟩
  have hj : j ∉ U := by intro h; simpa [R] using hUR h
  obtain ⟨V,hVJ,hVU,hV⟩ := exists_subsuperset_card_eq
    (s:={j}) (t:=Uᶜ) (n:=b) (by simpa using hj) (by simpa) (by simp [card_compl,hU]; omega)
  let v : Layer s b := ⟨V,hV⟩
  exact ⟨u,mem_star _ _ |>.mpr (hUI (mem_singleton_self _)),
    v,mem_star _ _ |>.mpr (hVJ (mem_singleton_self _)),(disjoint_iff_compl.mpr hVU).symm⟩
theorem connected_disj {α : Type*} (hn : 2*d<n) (f : Layer n d → α)
    (hf : ∀ U V, Disjoint U.val V.val → f U=f V) : ∀ U V, f U=f V := by
  intro U V
  suffices H : ∀ m : ℕ, ∀ U : Layer n d, (U.val \ V.val).card=m → f U=f V from H _ _ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU
    by_cases h : U=V
    · rw [h]
    have hs : ¬ U.val ⊆ V.val := fun H => h (Subtype.ext (eq_of_subset_of_card_le H (by simp [U.property,V.property])))
    have hs' : ¬ V.val ⊆ U.val := fun H => h (Subtype.ext (eq_of_subset_of_card_le H (by simp [U.property,V.property])).symm)
    obtain ⟨i,hiU,hiV⟩ := not_subset.mp hs
    obtain ⟨j,hjV,hjU⟩ := not_subset.mp hs'
    let W := insert j (U.val.erase i)
    have hW : W.card=d := by
      have hj' : j ∉ U.val.erase i := fun H => hjU (mem_erase.mp H).2
      rw [show W = insert j (U.val.erase i) from rfl,card_insert_of_notMem hj',card_erase_of_mem hiU,U.property]
      have hd : 0<d := by rw [← U.property]; exact card_pos.mpr ⟨i,hiU⟩
      omega
    let w : Layer n d := ⟨W,hW⟩
    have Hunion : (U.val ∪ W).card ≤ d+1 := by
      have S : U.val ∪ W ⊆ insert j U.val := by
        intro x hx
        simp only [mem_union,W,mem_insert,mem_erase] at hx ⊢
        tauto
      calc
        _ ≤ _ := card_le_card S
        _ = _ := by rw [card_insert_of_notMem hjU,U.property]
    have Hcomp : d ≤ (U.val∪W)ᶜ.card := by
      simp only [card_compl,Fintype.card_fin]; omega
    obtain ⟨Z,hZ,hZc⟩ := exists_subset_card_eq Hcomp
    let z : Layer n d := ⟨Z,hZc⟩
    have hUZ : Disjoint U.val z.val := by
      apply Finset.disjoint_left.mpr
      intro x hx hz
      have H := hZ hz
      simp only [mem_compl,mem_union] at H
      exact H (Or.inl hx)
    have hWZ : Disjoint w.val z.val := by
      apply Finset.disjoint_left.mpr
      intro x hx hz
      have H := hZ hz
      simp only [mem_compl,mem_union] at H
      exact H (Or.inr hx)
    have E : W \ V.val = (U.val \ V.val).erase i := by
      ext x
      simp only [W,mem_sdiff,mem_insert,mem_erase]
      constructor
      · rintro ⟨h,hxV⟩
        rcases h with rfl|⟨hxi,hxU⟩
        · exact (hxV hjV).elim
        · exact ⟨hxi,hxU,hxV⟩
      · rintro ⟨hxi,hxU,hxV⟩
        exact ⟨Or.inr ⟨hxi,hxU⟩,hxV⟩
    have Hcard : (w.val\V.val).card < m := by
      change (W\V.val).card<m
      rw [E,card_erase_of_mem (mem_sdiff.mpr ⟨hiU,hiV⟩),hU]
      have HP := card_pos.mpr (show (U.val\V.val).Nonempty from ⟨i,mem_sdiff.mpr ⟨hiU,hiV⟩⟩)
      omega
    exact (hf U z hUZ).trans ((hf w z hWZ).symm.trans (ih _ Hcard w rfl))
end Trace
