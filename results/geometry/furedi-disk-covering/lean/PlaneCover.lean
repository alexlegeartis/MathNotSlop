import AnnularBox
import BudgetSplit

namespace OSP.Furedi

abbrev XY := ℝ × ℝ

def sqdist (x y : XY) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2

structure Disk where
  center : XY
  radius : ℝ

def CoveredBy (ds : List Disk) (S : XY → Prop) : Prop :=
  ∀ x, S x → ∃ d ∈ ds, sqdist x d.center ≤ d.radius^2

def Coverable (rs : List ℝ) (S : XY → Prop) : Prop :=
  ∃ ds : List Disk, ds.map Disk.radius = rs ∧ CoveredBy ds S

theorem Coverable.mono {rs S T} (h : Coverable rs S) (hst : ∀ x, T x → S x) :
    Coverable rs T := by
  obtain ⟨ds,hds,hc⟩ := h
  exact ⟨ds,hds,fun x hx => hc x (hst x hx)⟩

theorem Coverable.or {rs ts S T} (h : Coverable rs S) (k : Coverable ts T) :
    Coverable (rs++ts) (fun x => S x ∨ T x) := by
  obtain ⟨ds,hds,hc⟩ := h
  obtain ⟨es,hes,he⟩ := k
  refine ⟨ds++es,by simp [hds,hes],?_⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨d,hd,hx⟩ := hc x hx
    exact ⟨d,List.mem_append_left _ hd,hx⟩
  · obtain ⟨d,hd,hx⟩ := he x hx
    exact ⟨d,List.mem_append_right _ hd,hx⟩

def tr (c s : ℝ) (sw i j : Bool) (x : XY) : XY :=
  let a := flip i (if sw then x.2 else x.1)
  let b := flip j (if sw then x.1 else x.2)
  (c*a+s*b,c*b-s*a)
def invTr (c s : ℝ) (sw i j : Bool) (x : XY) : XY :=
  let a := flip i (c*x.1-s*x.2)
  let b := flip j (s*x.1+c*x.2)
  if sw then (b,a) else (a,b)

theorem tr_dist (c s : ℝ) (sw i j : Bool) (x y : XY) (ht : c*c+s*s=1) :
    sqdist (tr c s sw i j x) y = sqdist x (invTr c s sw i j y) := by
  have ht' : c^2+s^2=1 := by nlinarith
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  cases sw <;> cases i <;> cases j <;>
    simp [sqdist,tr,invTr,flip] <;>
    nlinarith only [congrArg (fun q : ℝ => q*x₁^2) ht',
      congrArg (fun q : ℝ => q*x₂^2) ht',
      congrArg (fun q : ℝ => q*y₁^2) ht',
      congrArg (fun q : ℝ => q*y₂^2) ht']

theorem Coverable.pull_rect {rs S} (h : Coverable rs S)
    (c s : ℝ) (sw i j : Bool) (ht : c*c+s*s=1) :
    Coverable rs (fun x => S (tr c s sw i j x)) := by
  obtain ⟨ds,heq,hh⟩ := h
  let f : Disk → Disk := fun d => {d with center := invTr c s sw i j d.center}
  refine ⟨ds.map f,by simpa [f,List.map_map,Function.comp_def] using heq,?_⟩
  intro x hx
  obtain ⟨d,hd,hx⟩ := hh _ hx
  exact ⟨f d,List.mem_map_of_mem hd, by simpa [f,tr_dist c s sw i j x d.center ht] using hx⟩

def rectShape (w h : ℝ) (z : XY) : Prop :=
  1-h ≤ z.1 ∧ z.1 ≤ 1 ∧ -w/2 ≤ z.2 ∧ z.2 ≤ w/2

theorem annular_from_boxes (r0 w h : ℝ) (h0 : 0 ≤ r0)
    (hw : (23:ℝ)/30 ≤ w) (hh : 1-(12:ℝ)/13*r0 ≤ h)
    (cut : Bool → Bool → Bool → List ℝ)
    (boxes : ∀ a b d : Bool, Coverable (cut a b d) (rectShape w h)) :
    Coverable ([(false,false,false),(false,false,true),(false,true,false),(false,true,true),
      (true,false,false),(true,false,true),(true,true,false),(true,true,true)].flatMap
      (fun t => cut t.1 t.2.1 t.2.2))
      (fun z => r0^2 ≤ z.1^2+z.2^2 ∧ z.1^2+z.2^2 ≤ 1) := by
  obtain ⟨c,s,hs,hs23,hc,ht,hex⟩ := eight_rectangles r0 h0
  have lead : 1-h ≤ r0*c := by
    have e := mul_le_mul_of_nonneg_right hc h0
    nlinarith
  let q := fun a b d : Bool => (boxes a b d).pull_rect c s a b d ht
  have full := (q false false false).or ((q false false true).or ((q false true false).or
    ((q false true true).or ((q true false false).or ((q true false true).or
    ((q true true false).or (q true true true)))))))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply full.mono
  intro z hz
  let rad := Real.sqrt (z.1^2 + z.2^2)
  have he : rad^2 = z.1^2+z.2^2 := Real.sq_sqrt (by positivity)
  have hr : r0 ≤ rad := by nlinarith [Real.sqrt_nonneg (z.1^2+z.2^2),hz.1]
  have hr1 : rad ≤ 1 := by nlinarith [Real.sqrt_nonneg (z.1^2+z.2^2),hz.2]
  obtain ⟨a,b,d,hbox⟩ := hex z.1 z.2 rad (by nlinarith) hr hr1
  change r0*c ≤ (tr c s a b d z).1 ∧ (tr c s a b d z).1 ≤ 1 ∧
    -s ≤ (tr c s a b d z).2 ∧ (tr c s a b d z).2 ≤ s at hbox
  have box : rectShape w h (tr c s a b d z) := by
    exact ⟨lead.trans hbox.1,hbox.2.1,by linarith [hbox.2.2.1],by linarith [hbox.2.2.2]⟩
  cases a <;> cases b <;> cases d <;> tauto

#print axioms annular_from_boxes
end OSP.Furedi
