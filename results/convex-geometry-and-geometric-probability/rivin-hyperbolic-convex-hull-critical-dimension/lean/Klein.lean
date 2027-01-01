import Stereo

namespace RH
open Set

def dotH {m:ℕ} (a b:H m) : ℝ := dot a.1 b.1+a.2*b.2
def qnorm {m:ℕ} (p:H m) : ℝ := sqX p.1+p.2^2
noncomputable def klein {m:ℕ} (p:H m) : H m :=
  ((2/(1+qnorm p)) • p.1,(qnorm p-1)/(1+qnorm p))
noncomputable def kleinInv {m:ℕ} (z:H m) : H m :=
  ((1/(1-z.2)) • z.1, Real.sqrt (1-sphereSq z)/(1-z.2))
def openBallK (m:ℕ) : Set (H m) := {z|sphereSq z<1}

/-- Euclidean closed-support halfspace hull, restricted to the open Klein
    ball. This equals the usual closed convex hull intersected with the
    ball by Euclidean separation. -/
def kleinHull {m:ℕ} (S:Set (H m)) : Set (H m) :=
  {z|z∈openBallK m ∧ ∀ (w:H m) (b:ℝ),
    (∀ s∈S,dotH w s≤b)→dotH w z≤b}

def idealCoords {m:ℕ} (F:Set (V m)) : Set (H m) := insert (north m) (stereo '' finiteIdeal F)

lemma dot_smul_right {m:ℕ} (r:ℝ) (x y:X m) : dot x (r • y)=r*dot x y:=by
  simpa only [one_smul,one_mul] using dot_smul 1 r x y
lemma qnorm_nonneg {m:ℕ} (p:H m) : 0≤qnorm p:=add_nonneg (sqX_nonneg _) (_root_.sq_nonneg _)
lemma klein_den_pos {m:ℕ} (p:H m) : 0<1+qnorm p:=by linarith [qnorm_nonneg p]
lemma stereo_eq_klein {m:ℕ} (x:X m) : stereo x=klein (x,0):=by simp [klein,stereo,qnorm]
theorem klein_sq {m:ℕ} (p:H m) :
    sphereSq (klein p)=1-4*p.2^2/(1+qnorm p)^2:=by
  unfold klein sphereSq
  dsimp only
  rw [sqX_smul]
  field_simp [(klein_den_pos p).ne']
  unfold qnorm
  ring
theorem klein_open {m:ℕ} {p:H m} (hp:0<p.2) : klein p∈openBallK m:=by
  change sphereSq (klein p)<1
  rw [klein_sq]
  have H:0<4*p.2^2/(1+qnorm p)^2:=div_pos (by positivity) (pow_pos (klein_den_pos p) _)
  linarith

lemma ball_last {m:ℕ} {z:H m} (hz:z∈openBallK m) : z.2<1:=by
  have H:sqX z.1+z.2^2<1:=hz
  nlinarith [sqX_nonneg z.1]

theorem kleinInv_pos {m:ℕ} {z:H m} (hz:z∈openBallK m) : 0<(kleinInv z).2:=by
  unfold kleinInv
  dsimp only
  have H:0<1-sphereSq z:=sub_pos.mpr hz
  exact div_pos (Real.sqrt_pos.mpr H) (sub_pos.mpr (ball_last hz))

/-- The upper half-space and Klein coordinates are genuinely inverse;
    no identification of a larger or smaller hull is assumed. -/
theorem klein_kleinInv {m:ℕ} {z:H m} (hz:z∈openBallK m) :
    klein (kleinInv z)=z:=by
  let S:=sqX z.1
  let t:=z.2
  have ht:0<1-t:=sub_pos.mpr (ball_last hz)
  have hS:0≤S:=sqX_nonneg _
  have hsph:0≤1-sphereSq z:=(sub_pos.mpr hz).le
  have qeq:qnorm (kleinInv z)=(1+t)/(1-t):=by
    unfold qnorm kleinInv
    dsimp only
    rw [sqX_smul,div_pow,div_pow,Real.sq_sqrt hsph,one_pow]
    change (1/(1-t)^2)*S+(1-(S+t^2))/(1-t)^2=_
    field_simp
    ring
  have H1:2/(1+qnorm (kleinInv z))*(1/(1-t))=1:=by
    rw [qeq]
    field_simp <;> ring
  have H2:(qnorm (kleinInv z)-1)/(1+qnorm (kleinInv z))=t:=by
    rw [qeq]
    field_simp
    ring
  apply Prod.ext
  · change (2/(1+qnorm (kleinInv z))) • ((1/(1-t)) • z.1)=z.1
    rw [smul_smul,H1,one_smul]
  · exact H2

theorem kleinInv_klein {m:ℕ} {p:H m} (hp:0<p.2) : kleinInv (klein p)=p:=by
  have hq:=klein_den_pos p
  have hDen:1-(klein p).2=2/(1+qnorm p):=by
    change 1-(qnorm p-1)/(1+qnorm p)=_
    field_simp
    ring
  have Hsqrt: Real.sqrt (1-sphereSq (klein p))=2*p.2/(1+qnorm p):=by
    rw [klein_sq]
    have E:1-(1-4*p.2^2/(1+qnorm p)^2)=(2*p.2/(1+qnorm p))^2:=by field_simp; ring
    rw [E,Real.sqrt_sq (by positivity)]
  have H1:(1/(2/(1+qnorm p)))*(2/(1+qnorm p))=1:=by field_simp
  apply Prod.ext
  · change (1/(1-(klein p).2)) • ((2/(1+qnorm p)) • p.1)=p.1
    rw [hDen,smul_smul,H1,one_smul]
  · change Real.sqrt (1-sphereSq (klein p))/(1-(klein p).2)=p.2
    rw [hDen,Hsqrt]
    field_simp

def rawIneq {m:ℕ} (w:H m) (b:ℝ) (p:H m) : Prop :=
  2*dot w.1 p.1 ≤ (b-w.2)*qnorm p+b+w.2

lemma klein_linear_iff {m:ℕ} (w p:H m) (b:ℝ) :
    dotH w (klein p)≤b ↔ rawIneq w b p:=by
  unfold dotH klein rawIneq
  dsimp only
  rw [dot_smul_right]
  have E:2/(1+qnorm p)*dot w.1 p.1+w.2*((qnorm p-1)/(1+qnorm p))=
      (2*dot w.1 p.1+w.2*(qnorm p-1))/(1+qnorm p):=by
    field_simp
  rw [E,div_le_iff₀ (klein_den_pos p)]
  constructor <;> intro H <;> linarith

lemma north_linear {m:ℕ} (w:H m) : dotH w (north m)=w.2:=by simp [dotH,north,dot_zero_right]
lemma raw_vertical_iff {m:ℕ} (w p:H m) (b:ℝ) (h:b=w.2) :
    rawIneq w b p↔dot w.1 p.1≤b:=by
  unfold rawIneq
  rw [h,sub_self,zero_mul,zero_add]
  constructor <;> intro H <;> linarith

lemma raw_exterior_iff {m:ℕ} (w p:H m) (b:ℝ) (hk:0<b-w.2) :
    rawIneq w b p ↔
      sqX ((1/(b-w.2)) • w.1)-(b+w.2)/(b-w.2)≤
        sd p.1 ((1/(b-w.2)) • w.1)+p.2^2:=by
  let k:=b-w.2
  have hk':0<k:=hk
  have Hdot:dot p.1 ((1/k) • w.1)=dot w.1 p.1/k:=by rw [dot_smul_right,dot_symm]; ring
  unfold rawIneq
  change 2*dot w.1 p.1≤k*qnorm p+b+w.2 ↔
    sqX ((1/k) • w.1)-(b+w.2)/k≤sd p.1 ((1/k) • w.1)+p.2^2
  rw [sd_expand,Hdot]
  have H : (2*dot w.1 p.1-(b+w.2))/k≤qnorm p ↔
     sqX ((1/k) • w.1)-(b+w.2)/k≤
       sqX p.1-2*(dot w.1 p.1/k)+sqX ((1/k) • w.1)+p.2^2:=by
    rw [sub_div,mul_div_assoc]
    unfold qnorm
    constructor <;> intro Hh <;> linarith
  rw [←H,div_le_iff₀ hk']
  constructor <;> intro Hh <;> linarith

/-- All halfspaces in Klein coordinates containing north are precisely
    vertical halfspaces and exterior hemispheres in upper half-space
    coordinates (or vacuous inequalities). This exact equivalence also
    justifies the model used for volume. -/
theorem klein_hull_iff {m:ℕ} {F:Set (V m)} {p:H m} (ht:0<p.2) :
    p∈hull F ↔ klein p∈kleinHull (idealCoords F):=by
  constructor
  · intro hp
    refine ⟨klein_open ht,?_⟩
    intro w b h
    have Hb:w.2≤b:=by simpa [north_linear] using h (north m) (mem_insert _ _)
    have Hs:∀ s∈finiteIdeal F,rawIneq w b (s,0):=by
      intro s hs
      have hh:=h (stereo s) (mem_insert_of_mem _ ⟨s,hs,rfl⟩)
      rw [stereo_eq_klein,klein_linear_iff] at hh
      exact hh
    apply (klein_linear_iff w p b).mpr
    rcases Hb.eq_or_lt with he|hk
    · have hB:b=w.2:=he.symm
      apply (raw_vertical_iff w p b hB).mpr
      exact hp.2.1 w.1 b (fun s hs=>(raw_vertical_iff w (s,0) b hB).mp (Hs s hs))
    · have hk':0<b-w.2:=sub_pos.mpr hk
      apply (raw_exterior_iff w p b hk').mpr
      let c:X m:=(1/(b-w.2)) • w.1
      let R:=sqX c-(b+w.2)/(b-w.2)
      change R≤sd p.1 c+p.2^2
      by_cases hR:0<R
      · let r:=Real.sqrt R
        have hr:0≤r:=Real.sqrt_nonneg _
        have hr2:r^2=R:=Real.sq_sqrt hR.le
        rw [←hr2]
        apply hp.2.2 c r hr
        intro s hs
        have H: R≤sd s c+0^2:=(raw_exterior_iff w (s,0) b hk').mp (Hs s hs)
        rw [hr2]
        simpa using H
      · linarith [sd_nonneg p.1 c,_root_.sq_nonneg p.2]
  · intro hp
    refine ⟨ht,?_,?_⟩
    · intro w b H
      let W:RH.H m:=(w,b)
      have hB:b=W.2:=rfl
      have hS:∀ s∈idealCoords F,dotH W s≤b:=by
        intro s hs
        rcases hs with rfl|⟨x,hx,rfl⟩
        · rw [north_linear]
        · rw [stereo_eq_klein,klein_linear_iff,raw_vertical_iff _ _ _ hB]
          exact H x hx
      exact (raw_vertical_iff W p b hB).mp ((klein_linear_iff W p b).mp (hp.2 W b hS))
    · intro c r hr H
      let W:RH.H m:=(c,(sqX c-r^2-1)/2)
      let b:ℝ:=(sqX c-r^2+1)/2
      have Hk:b-W.2=1:=by dsimp [b,W];ring
      have Hb:0<b-W.2:=by rw [Hk];norm_num
      have HR:sqX ((1/(b-W.2)) • W.1)-(b+W.2)/(b-W.2)=r^2:=by
        rw [Hk];dsimp [W,b];simp;ring
      have HC:(1/(b-W.2)) • W.1=c:=by rw [Hk];simp [W]
      have hS:∀ s∈idealCoords F,dotH W s≤b:=by
        intro s hs
        rcases hs with rfl|⟨x,hx,rfl⟩
        · rw [north_linear]; linarith
        · rw [stereo_eq_klein,klein_linear_iff,raw_exterior_iff _ _ _ Hb,HR,HC]
          simpa using H x hx
      have HH:=(raw_exterior_iff W p b Hb).mp ((klein_linear_iff W p b).mp (hp.2 W b hS))
      rwa [HR,HC] at HH

end RH
