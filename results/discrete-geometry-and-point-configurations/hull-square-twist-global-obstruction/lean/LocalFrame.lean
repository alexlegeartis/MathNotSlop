import Neighborhood

namespace SquareTwist

structure ZAffine where
  xx : ℤ
  xy : ℤ
  yx : ℤ
  yy : ℤ
  tx : ℤ
  ty : ℤ

def ZAffine.eval (f : ZAffine) (v : ZP) : ZP := (f.xx*v.1+f.xy*v.2+f.tx,f.yx*v.1+f.yy*v.2+f.ty)
def ZAffine.det (f : ZAffine) : ℤ := f.xx*f.yy-f.xy*f.yx
def ZAffine.aff (f : ZAffine) : Affine := ⟨f.xx,f.xy,f.yx,f.yy,f.tx,f.ty⟩
def ZOrtho (f : ZAffine) : Prop := f.xx*f.xx+f.yx*f.yx=1 ∧ f.xy*f.xy+f.yy*f.yy=1 ∧ f.xx*f.xy+f.yx*f.yy=0
instance instZOrthoDec (f : ZAffine) : Decidable (ZOrtho f) := by unfold ZOrtho; infer_instance

lemma zEval_cast (f : ZAffine) (v : ZP) : f.aff.eval (rp v)=rp (f.eval v) := by
  apply Prod.ext <;> simp [Affine.eval,ZAffine.aff,ZAffine.eval,rp]
lemma zdet_cast (f : ZAffine) : f.aff.det=(f.det:ℝ) := by simp [Affine.det,ZAffine.aff,ZAffine.det]

lemma rigid_of_ortho (f : Affine) (h1 : f.xx*f.xx+f.yx*f.yx=1) (h2 : f.xy*f.xy+f.yy*f.yy=1)
    (h3 : f.xx*f.xy+f.yx*f.yy=0) : Rigid f := by
  intro a b p
  calc
   _ = (f.xx*f.xx+f.yx*f.yx)*(b.1-a.1)*(p.1-a.1) + (f.xy*f.xy+f.yy*f.yy)*(b.2-a.2)*(p.2-a.2) +
       (f.xx*f.xy+f.yx*f.yy)*((b.1-a.1)*(p.2-a.2)+(b.2-a.2)*(p.1-a.1)) := by unfold dotDiff Affine.eval; simp; ring
   _ = _ := by rw [h1,h2,h3]; unfold dotDiff; ring

lemma zRigid (f : ZAffine) (h : ZOrtho f) : Rigid f.aff := by
  obtain ⟨h1,h2,h3⟩ := h
  apply rigid_of_ortho f.aff <;> dsimp [ZAffine.aff] <;> exact_mod_cast ‹_›

/-- The actual local radial and tangent coordinate frame: radial is E and
assigned valley tangent is N, for either chirality. -/
def zFrame (p i : Fin 4) : ZAffine :=
  let r:=radial i; let t:=tangent p i; let v:=diamondVertex p i
  ⟨r.1,r.2,t.1,t.2,-(r.1*v.1+r.2*v.2),-(t.1*v.1+t.2*v.2)⟩

def frame (p i : Fin 4) : Affine := (zFrame p i).aff
lemma frame_rigid (p i : Fin 4) : Rigid (frame p i) := by
  apply zRigid; fin_cases p <;> fin_cases i <;> decide
lemma frame_origin (p i : Fin 4) : (frame p i).eval (rp (diamondVertex p i))=(0,0) := by
  have hz : (zFrame p i).eval (diamondVertex p i)=(0,0) := by fin_cases p <;> fin_cases i <;> decide
  rw [frame,zEval_cast,hz]; norm_num [rp]

def baseDir (r : Fin 4) : ZP := octant (rayBase r)
lemma frame_ray_unit (p i : Fin 4) : ∀ r : Fin 4, (frame p i).eval (rp (addZ (diamondVertex p i) (rayDir p i r)))=rp (baseDir r) := by
  have hz : ∀ r : Fin 4, (zFrame p i).eval (addZ (diamondVertex p i) (rayDir p i r))=baseDir r := by
    fin_cases p <;> fin_cases i <;> decide
  intro r; rw [frame,zEval_cast,hz r]

lemma frame_det (p i : Fin 4) : (frame p i).det = if ccw p then (1:ℝ) else -1 := by
  have hz : (zFrame p i).det=if ccw p then (1:ℤ) else -1 := by fin_cases p <;> fin_cases i <;> decide
  rw [frame,zdet_cast,hz]; split <;> norm_num

/-- The canonical actual 2D rotations/reflections on the four sectors.
The target rays have directions E, NE, SE, N, i.e. the exact angular positions
0,1,−1,2. Unlike an abstract angle rank, these are real affine isometries. -/
def zSectorMap : Fin 4 → ZAffine := ![
  ⟨0,1,-1,0,0,0⟩,⟨-1,0,0,1,0,0⟩,⟨0,-1,1,0,0,0⟩,⟨0,1,1,0,0,0⟩]
def sectorMap (r : Fin 4) : Affine := (zSectorMap r).aff

def targetDir : Fin 4 → ZP := ![(1,0),(1,1),(1,-1),(0,1)]
lemma sectorMap_rigid (r : Fin 4) : Rigid (sectorMap r) := by apply zRigid; fin_cases r <;> decide
lemma sectorMap_origin (r : Fin 4) : (sectorMap r).eval (rp (0,0))=(0,0) := by
  have hz : (zSectorMap r).eval (0,0)=(0,0) := by fin_cases r <;> decide
  rw [sectorMap,zEval_cast,hz]; norm_num [rp]
lemma sectorMap_ray (r : Fin 4) : (sectorMap r).eval (rp (baseDir r))=rp (targetDir r) ∧
    (sectorMap r).eval (rp (baseDir (r+1)))=rp (targetDir (r+1)) := by
  have hz : (zSectorMap r).eval (baseDir r)=targetDir r ∧ (zSectorMap r).eval (baseDir (r+1))=targetDir (r+1) := by
    fin_cases r <;> decide
  rw [sectorMap,zEval_cast,zEval_cast,hz.1,hz.2]; exact ⟨rfl,rfl⟩
lemma sectorMap_det (r : Fin 4) : (sectorMap r).det=if r=0 ∨ r=2 then (1:ℝ) else -1 := by
  have hz : (zSectorMap r).det=if r=0 ∨ r=2 then (1:ℤ) else -1 := by fin_cases r <;> decide
  rw [sectorMap,zdet_cast,hz]; split <;> norm_num

/-- Actual point in a sector, as positive linear combination of its boundary
rays around the vertex. -/
def conePoint (v a b : P) (s t : ℝ) : P := (v.1+s*a.1+t*b.1,v.2+s*a.2+t*b.2)
def OpenCone (v a b : P) (x : P) : Prop := ∃ s t : ℝ, 0<s ∧ 0<t ∧ x=conePoint v a b s t

def delta (v w : P) : P := (v.1-w.1,v.2-w.2)

lemma affine_cone (f : Affine) (v a b : P) (s t : ℝ) :
    f.eval (conePoint v a b s t)=conePoint (f.eval v)
      (delta (f.eval (conePoint v a b 1 0)) (f.eval v))
      (delta (f.eval (conePoint v a b 0 1)) (f.eval v)) s t := by
  apply Prod.ext <;> simp [Affine.eval,conePoint,delta] <;> ring

lemma frame_cone (p i r : Fin 4) (s t : ℝ) :
    (frame p i).eval (conePoint (rp (diamondVertex p i)) (rp (rayDir p i r)) (rp (rayDir p i (r+1))) s t)=
    conePoint (0,0) (rp (baseDir r)) (rp (baseDir (r+1))) s t := by
  have ha : conePoint (rp (diamondVertex p i)) (rp (rayDir p i r)) (rp (rayDir p i (r+1))) 1 0=rp (addZ (diamondVertex p i) (rayDir p i r)) := by
    apply Prod.ext <;> simp [conePoint,rp,addZ]
  have hb : conePoint (rp (diamondVertex p i)) (rp (rayDir p i r)) (rp (rayDir p i (r+1))) 0 1=rp (addZ (diamondVertex p i) (rayDir p i (r+1))) := by
    apply Prod.ext <;> simp [conePoint,rp,addZ]
  rw [affine_cone,ha,hb,frame_origin,frame_ray_unit,frame_ray_unit]
  simp [delta,conePoint]

lemma sector_cone (r : Fin 4) (s t : ℝ) :
    (sectorMap r).eval (conePoint (0,0) (rp (baseDir r)) (rp (baseDir (r+1))) s t)=
    conePoint (0,0) (rp (targetDir r)) (rp (targetDir (r+1))) s t := by
  have h0 : (sectorMap r).eval (0,0)=(0,0) := by simpa [rp] using sectorMap_origin r
  have ha : conePoint (0,0) (rp (baseDir r)) (rp (baseDir (r+1))) 1 0=rp (baseDir r) := by apply Prod.ext <;> simp [conePoint]
  have hb : conePoint (0,0) (rp (baseDir r)) (rp (baseDir (r+1))) 0 1=rp (baseDir (r+1)) := by apply Prod.ext <;> simp [conePoint]
  rw [affine_cone,ha,hb,h0,(sectorMap_ray r).1,(sectorMap_ray r).2]
  simp [delta,conePoint]

def localMap (p i r : Fin 4) : Affine := (sectorMap r).comp (frame p i)
lemma localMap_rigid (p i r : Fin 4) : Rigid (localMap p i r) := (sectorMap_rigid r).comp (frame_rigid p i)
lemma localMap_cone (p i r : Fin 4) (s t : ℝ) :
    (localMap p i r).eval (conePoint (rp (diamondVertex p i)) (rp (rayDir p i r)) (rp (rayDir p i (r+1))) s t)=
    conePoint (0,0) (rp (targetDir r)) (rp (targetDir (r+1))) s t := by
  rw [localMap,Affine.eval_comp,frame_cone,sector_cone]

lemma localMap_ray_current (p i r : Fin 4) (s : ℝ) :
    (localMap p i r).eval (rayPoint (diamondVertex p i) (rayDir p i r) s)=rayPoint (0,0) (targetDir r) s := by
  have h := localMap_cone p i r s 0
  simpa [conePoint,rayPoint,rp] using h

lemma localMap_ray_prev (p i r : Fin 4) (s : ℝ) :
    (localMap p i (r+3)).eval (rayPoint (diamondVertex p i) (rayDir p i r) s)=rayPoint (0,0) (targetDir r) s := by
  have h := localMap_cone p i (r+3) 0 s
  have he : r+3+1=r := by fin_cases r <;> decide
  rw [he] at h
  simpa [conePoint,rayPoint,rp] using h

lemma localMap_join (p i r : Fin 4) {x : P} (hx : OnRay (diamondVertex p i) (rayDir p i r) x) :
    (localMap p i r).eval x=(localMap p i (r+3)).eval x := by
  obtain ⟨s,_,rfl⟩ := hx
  rw [localMap_ray_current,localMap_ray_prev]

lemma localMap_det (p i r : Fin 4) : (localMap p i r).det=(if r=0 ∨ r=2 then (1:ℝ) else -1)*(if ccw p then 1 else -1) := by
  rw [localMap,Affine.det_comp,sectorMap_det,frame_det]

end SquareTwist
