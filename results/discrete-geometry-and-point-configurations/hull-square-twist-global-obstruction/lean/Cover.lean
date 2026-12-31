import Data

namespace SquareTwist

/-- The actual sheet, in the unscaled real coordinates. -/
def Paper (p : P) : Prop := 0≤p.1 ∧ p.1≤20 ∧ 0≤p.2 ∧ p.2≤20

def VClosed (q : Quad) (p : ZP) : Prop := ∀ i : Fin 4,0≤cz (q i) (q (i+1)) p
instance instVClosedDec (q : Quad) (p : ZP) : Decidable (VClosed q p) :=
  inferInstanceAs (Decidable (∀ i : Fin 4,0≤cz (q i) (q (i+1)) p))
lemma VClosed_real {q : Quad} {p : ZP} (h : VClosed q p) : closedQ q (rp p) := by
  intro i; rw [←cz_cast]; exact_mod_cast h i

def interp (a b : ℤ) (t : ℝ) : ℝ := (1-t)*(a:ℝ)+t*(b:ℝ)
lemma interp_mono {a b c d : ℤ} {t : ℝ} (h1 : a≤c) (h2 : b≤d) (ht : 0≤t) (ht1 : t≤1) :
    interp a b t ≤ interp c d t := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (sub_nonneg.mpr ht1)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) ht

lemma interp_pair (x0 x1 y0 y1 : ℤ) (t : ℝ) :
    (interp x0 x1 t,interp y0 y1 t) = mix (rp (x0,y0)) (rp (x1,y1)) t := rfl

lemma horizontal_between {q : Quad} {L R x y : ℝ} (hL : closedQ q (L,y)) (hR : closedQ q (R,y))
    (hl : L≤x) (hr : x≤R) : closedQ q (x,y) := by
  by_cases he : L=R
  · have hx : x=L := by linarith
    rwa [hx]
  · have hpos : 0<R-L := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) he)
    let t := (x-L)/(R-L)
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hl) hpos.le
    have ht1 : t≤1 := (div_le_one hpos).mpr (by linarith)
    have hp : (x,y) = mix (L,y) (R,y) t := by
      apply Prod.ext
      · simp only [mix,t]; field_simp [hpos.ne']; ring
      · simp only [mix]; ring
    rw [hp]; exact closed_mix hL hR ht ht1

/-- Bottom and top right endpoints of a strip, with the polygon containing it. -/
structure Strip where
  r0 : ℤ
  r1 : ℤ
  face : Face

def Chain (lo hi : ℤ) (x0 x1 : ℤ) : List Strip → Prop
  | [] => x0=20 ∧ x1=20
  | s::rest => x0≤s.r0 ∧ x1≤s.r1 ∧
      VClosed (faceQuad s.face) (x0,lo) ∧ VClosed (faceQuad s.face) (x1,hi) ∧
      VClosed (faceQuad s.face) (s.r0,lo) ∧ VClosed (faceQuad s.face) (s.r1,hi) ∧
      Chain lo hi s.r0 s.r1 rest

instance instChainDec (lo hi x0 x1 : ℤ) (S : List Strip) : Decidable (Chain lo hi x0 x1 S) := by
  induction S generalizing x0 x1 with
  | nil => unfold Chain; infer_instance
  | cons s rest ih => unfold Chain; letI := ih s.r0 s.r1; infer_instance

lemma chain_covers {lo hi : ℤ} (S : List Strip) {x0 x1 : ℤ} (h : Chain lo hi x0 x1 S)
    {t x : ℝ} (ht : 0≤t) (ht1 : t≤1) (hl : interp x0 x1 t≤x) (hr : x≤20)
    (hn : S≠[]) : ∃ f : Face, closedQ (faceQuad f) (x,interp lo hi t) := by
  induction S generalizing x0 x1 with
  | nil => contradiction
  | cons s rest ih =>
    obtain ⟨hb0,hb1,hL0,hL1,hR0,hR1,hrest⟩ := h
    have hL : closedQ (faceQuad s.face) (interp x0 x1 t,interp lo hi t) := by
      rw [interp_pair]; exact closed_mix (VClosed_real hL0) (VClosed_real hL1) ht ht1
    have hR : closedQ (faceQuad s.face) (interp s.r0 s.r1 t,interp lo hi t) := by
      rw [interp_pair]; exact closed_mix (VClosed_real hR0) (VClosed_real hR1) ht ht1
    by_cases hright : x≤interp s.r0 s.r1 t
    · exact ⟨s.face,horizontal_between hL hR hl hright⟩
    · have hne : rest≠[] := by
        intro he; subst rest
        have hs : s.r0=20 ∧ s.r1=20 := hrest
        rw [hs.1,hs.2] at hright
        simp [interp] at hright
        linarith
      exact ih hrest (le_of_not_ge hright) hne

lemma band_cover {lo hi : ℤ} (S : List Strip) (h : Chain lo hi 0 0 S) (hne : S≠[])
    (hband : lo<hi) {x y : ℝ} (hx : 0≤x) (hx20 : x≤20) (hy0 : (lo:ℝ)≤y) (hy1 : y≤(hi:ℝ)) :
    ∃ f : Face, closedQ (faceQuad f) (x,y) := by
  have hpos : 0<(hi:ℝ)-(lo:ℝ) := sub_pos.mpr (by exact_mod_cast hband)
  let t := (y-(lo:ℝ))/((hi:ℝ)-(lo:ℝ))
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hy0) hpos.le
  have ht1 : t≤1 := (div_le_one hpos).mpr (by linarith)
  have hty : interp lo hi t = y := by unfold interp t; field_simp [hpos.ne']; ring
  have h0 : interp 0 0 t≤x := by simpa [interp] using hx
  rw [←hty]
  exact chain_covers S h ht ht1 h0 hx20 hne

def strip0 : List Strip := [⟨1,1,0⟩, ⟨5,5,5⟩, ⟨15,15,9⟩, ⟨19,19,18⟩, ⟨20,20,23⟩]
lemma chain0 : Chain 0 1 0 0 strip0 := by decide

def strip1 : List Strip := [⟨1,1,0⟩, ⟨5,1,5⟩, ⟨5,9,6⟩, ⟨15,11,10⟩, ⟨15,19,16⟩, ⟨19,19,18⟩, ⟨20,20,23⟩]
lemma chain1 : Chain 1 5 0 0 strip1 := by decide

def strip2 : List Strip := [⟨1,5,1⟩, ⟨9,5,6⟩, ⟨9,9,11⟩, ⟨11,11,14⟩, ⟨11,15,15⟩, ⟨19,15,16⟩, ⟨20,20,20⟩]
lemma chain2 : Chain 5 9 0 0 strip2 := by decide

def strip3 : List Strip := [⟨5,5,2⟩, ⟨9,9,11⟩, ⟨11,11,14⟩, ⟨15,15,15⟩, ⟨20,20,19⟩]
lemma chain3 : Chain 9 11 0 0 strip3 := by decide

def strip4 : List Strip := [⟨5,1,3⟩, ⟨5,9,8⟩, ⟨9,9,11⟩, ⟨11,11,14⟩, ⟨15,11,15⟩, ⟨15,19,17⟩, ⟨20,20,21⟩]
lemma chain4 : Chain 11 15 0 0 strip4 := by decide

def strip5 : List Strip := [⟨1,1,4⟩, ⟨1,5,7⟩, ⟨9,5,8⟩, ⟨11,15,13⟩, ⟨19,15,17⟩, ⟨19,19,22⟩, ⟨20,20,24⟩]
lemma chain5 : Chain 15 19 0 0 strip5 := by decide

def strip6 : List Strip := [⟨1,1,4⟩, ⟨5,5,7⟩, ⟨15,15,12⟩, ⟨19,19,22⟩, ⟨20,20,24⟩]
lemma chain6 : Chain 19 20 0 0 strip6 := by decide

/-- The explicitly certified horizontal strips cover the whole square, including
all boundary heights (the zero-width strips cause no exception). -/
theorem paper_covered {p : P} (hp : Paper p) : ∃ f : Face, closedQ (faceQuad f) p := by
  obtain ⟨hx,hx20,hy,hy20⟩ := hp
  change ∃ f : Face, closedQ (faceQuad f) (p.1,p.2)
  by_cases h0 : p.2≤1
  · exact band_cover strip0 chain0 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  by_cases h1 : p.2≤5
  · exact band_cover strip1 chain1 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  by_cases h2 : p.2≤9
  · exact band_cover strip2 chain2 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  by_cases h3 : p.2≤11
  · exact band_cover strip3 chain3 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  by_cases h4 : p.2≤15
  · exact band_cover strip4 chain4 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  by_cases h5 : p.2≤19
  · exact band_cover strip5 chain5 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)
  exact band_cover strip6 chain6 (by decide) (by decide) hx hx20 (by push_cast; linarith) (by push_cast; linarith)

lemma vertex_in_paper (f : Face) (i : Fin 4) : Paper (rp (faceQuad f i)) := by
  fin_cases f <;> fin_cases i <;> norm_num [Paper,rp,faceQuad,Matrix.cons_val_zero,Matrix.cons_val_one]

lemma closed_face_in_paper {f : Face} {p : P} (h : closedQ (faceQuad f) p) : Paper p := by
  have h1 := quad_cross_nonpos (face_strict f) h (u := (0,0)) (v := (0,1)) (fun j => by
    have hj := (vertex_in_paper f j).1; simp [cross] at *; linarith)
  have h2 := quad_cross_nonpos (face_strict f) h (u := (20,1)) (v := (20,0)) (fun j=>by
    have hj := (vertex_in_paper f j).2.1; simp [cross] at *; linarith)
  have h3 := quad_cross_nonpos (face_strict f) h (u := (1,0)) (v := (0,0)) (fun j=>by
    have hj := (vertex_in_paper f j).2.2.1; simp [cross] at *; linarith)
  have h4 := quad_cross_nonpos (face_strict f) h (u := (0,20)) (v := (1,20)) (fun j=>by
    have hj := (vertex_in_paper f j).2.2.2; simp [cross] at *; linarith)
  simp [cross] at h1 h2 h3 h4
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end SquareTwist
