import Model
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A]

lemma at_inside {q r w:List A} {a b:ℕ} (h:At q w a) (g:At r w b)
    (ha:a≤b) (hb:b+r.length≤a+q.length) : At r q (b-a) := by
  refine ⟨by omega,?_⟩
  intro j hj
  rw [←h.2 (b-a+j) (by omega),show a+(b-a+j)=b+j by omega,g.2 j hj]

/-- A matched, marked coordinate records exactly the observed letter. -/
lemma fit_obs_coord {m:Model A} {r:Bool} {v u:List A}
    (h: Fits (u.map some) (m.template r v)) {i:ℕ}
    (hi:i<u.length) (hm:m.mark r v i) : u[i]?=v[i]? := by
  have hlen:=h.1
  simp only [List.length_map,template_length] at hlen
  have hiv:i<v.length:=hi.trans_le hlen
  obtain ⟨a,ha⟩ : ∃ a:A,v[i]?=some a := ⟨v[i],List.getElem?_eq_getElem hiv⟩
  have hs : (m.template r v)[i]?=some (some a):=template_spec.mpr ⟨hm,ha⟩
  have hh:=h.2 i (by simpa using hi) a hs
  rw [List.getElem?_map] at hh
  cases hu:u[i]? with
  | none => simp [hu] at hh
  | some b => simpa [hu,ha] using hh

/-- The observed prefix of a marked copy is itself an actual occurrence. -/
lemma transfer_prefix {m:Model A} {r:Bool} {v u q:List A}
    (h: Fits (u.map some) (m.template r v)) {a k:ℕ}
    (hq:At q v a) (hk:k≤q.length) (hu:a+k≤u.length)
    (hm:∀ j, j<k → m.mark r v (a+j)) : At (q.take k) u a := by
  refine ⟨by simpa [List.length_take_of_le hk] using hu,?_⟩
  intro j hj
  rw [List.length_take_of_le hk] at hj
  rw [fit_obs_coord h (by omega) (hm j hj),hq.2 j (hj.trans_le hk),List.getElem?_take_of_lt hj]

lemma transfer_P {m:Model A} {r:Bool} {v u:List A}
    (h: Fits (u.map some) (m.template r v)) {a k:ℕ}
    (hq:At m.P v a) (hk:k≤m.P.length) (hu:a+k≤u.length) : At (m.P.take k) u a :=
  transfer_prefix h hq hk hu (fun j hj => Or.inl ⟨a,hq,by omega,by omega⟩)

/-- A fully matched team is an actual motif, not merely a relaxed word. -/
lemma full_match_motif {m:Model A} {r:Bool} {v u:List A}
    (hv:m.motif v) (h: Fits (u.map some) (m.template r v)) (hlen:u.length=v.length) : m.motif u := by
  have hP:=transfer_P h hv.2.2.1 (le_refl m.P.length) (by have := motif_P_le hv; omega)
  rw [List.take_length] at hP
  have hS : At (m.S.take m.S.length) u (v.length-m.S.length) :=
    transfer_prefix h hv.2.2.2 le_rfl (by have := motif_S_le hv; omega)
      (fun j hj => Or.inr (Or.inl (by omega)))
  rw [List.take_length] at hS
  exact ⟨by rw [hlen]; exact hv.1,by rw [hlen]; exact hv.2.1,hP,by rwa [hlen]⟩

/-- The complete match of a representative transfers every marked coordinate
to the matched word (for both source marking variants). -/
lemma full_match_mark {m:Model A} {r:Bool} {v u:List A}
    (h:Fits (u.map some) (m.template r v)) (hlen:u.length=v.length)
    {i:ℕ} (hi:i<v.length) (hm:m.mark r v i) : m.mark r u i := by
  rcases hm with ⟨a,hP,ha,hiP⟩ | he | ⟨hr,k,hk,hkv,hq,hiS⟩
  · have hlenP:=hP.1
    have H:=transfer_P h hP (le_refl m.P.length) (by omega)
    rw [List.take_length] at H
    exact Or.inl ⟨a,H,ha,hiP⟩
  · exact Or.inr (Or.inl (by omega))
  · have hl:(m.P.take k).length=k:=List.length_take_of_le hk
    have H:=transfer_prefix h hq (le_refl (m.P.take k).length) (by omega)
      (fun j hj=>Or.inr (Or.inr ⟨hr,k,hk,hkv,hq,by omega⟩))
    rw [List.take_length] at H
    exact Or.inr (Or.inr ⟨hr,k,hk,by omega,by rwa [hlen],by omega⟩)

/-- The permitted marking styles: the original Assumption 1, or §7 refinement. -/
def Model.allowed (m:Model A) (r:Bool) : Prop := r=true ∨ ∀ a, ¬At m.S m.P a

/-- At time of stopping, every observed marked coordinate of a matched team
prefix is retained in the terminal motif's marking. -/
theorem terminal_mark {m:Model A} {r:Bool} (hr:m.allowed r) {E v:List A}
    (hE:m.motif E) (hv:m.motif v) {a:ℕ} (ha:a≤E.length)
    (h:Fits ((E.drop a).map some) (m.template r v))
    {i:ℕ} (hi:i<(E.drop a).length) (hm:m.mark r v i) : m.mark r E (a+i) := by
  let u:=E.drop a
  have hu:u.length=E.length-a:=List.length_drop
  change i<u.length at hi
  have hlen:=h.1
  simp only [List.length_map,template_length] at hlen
  change u.length≤v.length at hlen
  have hS:=motif_S_le hE
  rcases hm with ⟨b,hP,hbi,hiP⟩ | hterminal | ⟨href,k,hk,hkv,hq,hki⟩
  · by_cases hb:b+m.P.length≤u.length
    · have hfull:=transfer_P h hP (le_refl m.P.length) hb
      rw [List.take_length] at hfull
      exact Or.inl ⟨a+b,at_trans hfull (at_drop_self E a ha),by omega,by omega⟩
    · let k:=u.length-b
      have hk:k≤m.P.length:=by dsimp [k]; omega
      have hb':b+k=u.length:=by dsimp [k]; omega
      have H:=transfer_P h hP hk hb'.le
      have atE:At (m.P.take k) E (a+b):=at_trans H (at_drop_self E a ha)
      have e:a+b=E.length-k:=by omega
      rw [e] at atE
      rcases hr with htrue|hno
      · exact Or.inr (Or.inr ⟨htrue,k,hk,by omega,atE,by omega⟩)
      · by_cases hs:k≤m.S.length
        · exact Or.inr (Or.inl (by omega))
        · have hl:(m.P.take k).length=k := List.length_take_of_le hk
          have contradictionAt:=at_inside atE hE.2.2.2 (by omega) (by omega)
          exact False.elim (hno _ (at_trans contradictionAt (at_take_self m.P k hk)))
  · exact Or.inr (Or.inl (by have:=motif_S_le hv; omega))
  · let b:=v.length-k
    let j:=u.length-b
    have hb:b≤i:=hki
    have hj:j≤k:=by dsimp [j,b]; omega
    have hjlen:j≤(m.P.take k).length:=by rw [List.length_take_of_le hk]; exact hj
    have he:b+j=u.length:=by dsimp [j]; omega
    have H:=transfer_prefix h hq hjlen he.le
      (fun c hc=>Or.inr (Or.inr ⟨href,k,hk,hkv,hq,by omega⟩))
    rw [List.take_take,Nat.min_eq_left hj] at H
    have hAt:=at_trans H (at_drop_self E a ha)
    have e:a+b=E.length-j:=by omega
    change At (m.P.take j) E (a+b) at hAt
    rw [e] at hAt
    exact Or.inr (Or.inr ⟨href,j,hj.trans hk,by omega,hAt,by omega⟩)

end
end Poz
