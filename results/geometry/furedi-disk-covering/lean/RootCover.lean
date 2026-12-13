import DispatchBox
namespace OSP.Furedi

theorem pack_bound {b : ℤ} {r : ℝ} {rs : List ℝ}
    (h : 0≤r) (g : (N:ℝ)*r≤(b:ℝ)) (hs : radiiBound rs r) : Bounded b (r::rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · subst x; exact ⟨h,g⟩
  · obtain ⟨x0,hx⟩ := hs x e
    exact ⟨x0,(mul_le_mul_of_nonneg_left hx gridNpos.le).trans g⟩

theorem stack_bound {r s : ℝ} {rs : List ℝ} (hs : 0≤s) (hrs : s≤r) (h : radiiBound rs s) :
    radiiBound (s::rs) r := by
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · subst x; exact ⟨hs,hrs⟩
  · exact ⟨(h x e).1,(h x e).2.trans hrs⟩

set_option maxHeartbeats 1500000 in
theorem sorted_four_cover (rects : RectangleSources) (two : TwoCapSource) (fekete : FeketeSmallRect)
    (r s t u : ℝ) (rs : List ℝ)
    (h1 : r≤1) (h01 : s≤r) (h12 : t≤s) (h23 : u≤t) (h0 : 0≤u)
    (hr : radiiBound rs u)
    (total : certifiedMass≤weights (r::s::t::u::rs)) :
    Coverable (r::s::t::u::rs) unitDisk := by
  have t0 := h0.trans h23
  have s0 := t0.trans h12
  have r0 := s0.trans h01
  let x : Point 4 := fun i => (N:ℝ)*![r,s,t,u] i
  have hbox : InBox packedLo.read packedHi.read x := by
    intro i
    have bd (z : ℝ) (hz : 0≤z) (hz' : z≤1) : 0≤(N:ℝ)*z ∧ (N:ℝ)*z≤(N:ℝ) :=
      ⟨mul_nonneg gridNpos.le hz, by simpa using mul_le_mul_of_nonneg_left hz' gridNpos.le⟩
    fin_cases i <;> simp [x,packedLo,packedHi,B4.read,B4.readNat] <;> apply bd <;> linarith
  have ho : After x := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ gridNpos.le
    have hj : i.val ≤ j.val := hij
    clear hij
    fin_cases i <;> fin_cases j <;> first | omega | (simp <;> linarith)
  refine paidRootCovers5 (P:=fun z => z=x → Coverable (r::s::t::u::rs) unitDisk) ?_ x hbox ho rfl
  intro l' v' hp y hy _ ey
  subst y
  let l := B4.make l'
  let v := B4.make v'
  have e0 : ((max 0 l.a:ℤ):ℝ)≤(N:ℝ)*r := by
    push_cast
    exact max_le (mul_nonneg gridNpos.le r0) (hy 0).1
  have e1 : ((max 0 l.b:ℤ):ℝ)≤(N:ℝ)*s := by
    push_cast
    exact max_le (mul_nonneg gridNpos.le s0) (hy 1).1
  have e2 : ((max 0 l.c:ℤ):ℝ)≤(N:ℝ)*t := by
    push_cast
    exact max_le (mul_nonneg gridNpos.le t0) (hy 2).1
  have e3 : ((max 0 l.d:ℤ):ℝ)≤(N:ℝ)*u := by
    push_cast
    exact max_le (mul_nonneg gridNpos.le h0) (hy 3).1
  have b0 : (N:ℝ)*r≤(v.a:ℝ) := (hy 0).2
  have b1 : (N:ℝ)*s≤(v.b:ℝ) := (hy 1).2
  have b2 : (N:ℝ)*t≤(v.c:ℝ) := (hy 2).2
  have b3 : (N:ℝ)*u≤(v.d:ℝ) := (hy 3).2
  have hbu := stack_bound h0 h23 hr
  have hbt := stack_bound t0 h12 hbu
  have hbs := stack_bound s0 h01 hbt
  change leaf5 l v = true at hp
  simp only [leaf5, Bool.or_eq_true] at hp
  rcases hp with ann|cap
  · exact rounded_annular_leaf fekete r s (s::t::u::rs) (max 0 l.a) v.a v.b
      r0 h1 s0 e0 b0 b1 (stack_bound s0 le_rfl hbt) ann (by simpa [weights] using total)
  · exact caps5_sound rects two _ _ _ _ _ _ _ _ r s t u rs
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      e0 e1 e2 e3 h1 (h01.trans h1) (h12.trans (h01.trans h1)) (h23.trans (h12.trans (h01.trans h1)))
      (pack_bound r0 b0 hbs) (pack_bound s0 b1 hbt) (pack_bound t0 b2 hbu) (pack_bound h0 b3 hr) total cap

#print axioms sorted_four_cover
end OSP.Furedi
