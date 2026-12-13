import SingleSideSymmetry
import AdjacentRealization
import ParallelRealization
import BoxTransport
import Mathlib.Data.Fin.VecNotation
import BoxTips
import UnitSupports
import DepthFromBox
import FinalReductionSplit

/- BranchAdapters -/


namespace OSP.Kuperberg
open MeasureTheory Set

theorem max_side_eq (α : ℝ) : max α (1-α) = 1/2+|α-1/2| := by
  by_cases q : α≤1/2
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring

theorem normalized_parallel_supports {K : Set XY} {dE dW dN dS α β γ ζ a b c e : ℝ}
    (hE : k≤dE) (hW : k≤dW) (hN : k≤dN) (hS : k≤dS)
    (uE : |α-1/2|≤D) (uW : |β-1/2|≤D) (uN : |γ-1/2|≤D) (uS : |ζ-1/2|≤D)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (E : RightSlope K dE α a) (W : LeftSlope K dW β b)
    (N : TopSlope K dN γ c) (S : BottomSlope K dS ζ e) :
    ∃ a₁ a₂ a₃ a₄ : XY, K⊆convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY) ∧
      volume (convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY))≤
        ENNReal.ofReal (1-parallelGain+(a+b+c+e)+(a+b+c+e)^2/4) := by
  have ab (x y : ℝ) (hx : |x-1/2|≤D) (hy : |y-1/2|≤D) : |x-y|≤2*D := by
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_le.mp hy).1,(abs_le.mp hy).2]
  have H' : ∀ s : ℝ, |s|=k/(1/2+D) →
      ∃ L₁ L₂ : ℝ, ∀ p ∈ K,
        (L₁≤p.1+s*p.2 ∧ p.1+s*p.2≤L₁+(1+(a+b)+s*(α-β))) ∧
        (L₂≤p.2-s*p.1 ∧ p.2-s*p.1≤L₂+(1+(c+e)-s*(γ-ζ))) := by
    intro s hs
    refine ⟨s*β-b,(-s)*ζ-e,?_⟩
    have H (v : ℝ) (hv : |v-1/2|≤D) : |s| * max v (1-v)≤k := by
      rw [max_side_eq,hs]
      have hp : 0<1/2+D := by norm_num [D]
      calc
        _ ≤ k/(1/2+D)*(1/2+D) :=
          mul_le_mul_of_nonneg_left (by linarith only [hv]) (by norm_num [k,D])
        _ = k := div_mul_cancel₀ _ hp.ne'
    intro p hp
    have h₁ := E s ((H α uE).trans hE) p hp
    have h₂ := W (-s) (by rw [abs_neg]; exact (H β uW).trans hW) p hp
    have h₃ := N (-s) (by rw [abs_neg]; exact (H γ uN).trans hN) p hp
    have h₄ := S s ((H ζ uS).trans hS) p hp
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [h₁,h₂,h₃,h₄]
  obtain ⟨p,q,r,t,hst,hvol⟩ := parallel_branch_quad (K:=K) (a:=a+b) (b:=c+e)
    (u:=α-β) (v:=γ-ζ) (by linarith) (by linarith) (ab α β uE uW) (ab γ ζ uN uS) H'
  exact ⟨p,q,r,t,hst,by simpa only [add_assoc] using hvol⟩

theorem normalized_adjacent_supports {K : Set XY} {dE dN α γ a c : ℝ}
    (hdE : 0≤dE) (hdN : 0≤dN) (hdE' : dE≤37/100) (hdN' : dN≤37/100)
    (ha : 0≤a) (ha' : a≤1/50) (hc : 0≤c) (hc' : c≤1/50)
    (uE : |α-1/2|≤δ) (uN : |γ-1/2|≤δ) (hbox : InUnitBox K)
    (E : RightSlope K dE α a) (N : TopSlope K dN γ c) :
    ∃ a₁ a₂ a₃ a₄ : XY, K⊆convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY) ∧
      volume (convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY))≤
        ENNReal.ofReal (1-adjGain dE dN+(a+c)+(a+c)^2/4) := by
  let den : ℝ := 1/2+δ
  have hd : 0<den := by norm_num [den,δ]
  have den₀ : (1:ℝ)/2+δ ≠ 0 := hd.ne'
  let p := dE/den
  let q := dN/den
  have pp : 0≤p := div_nonneg hdE hd.le
  have qq : 0≤q := div_nonneg hdN hd.le
  have pp' : p≤2/3 := by apply (div_le_iff₀ hd).mpr; norm_num [den,δ] <;> linarith
  have qq' : q≤2/3 := by apply (div_le_iff₀ hd).mpr; norm_num [den,δ] <;> linarith
  have hgain : (p*q/(1+p*q))*(1/2-δ)^2=adjGain dE dN := by
    have h₁ : 0<1+p*q := by positivity
    have h₂ : 0<den^2+dE*dN := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hdE hdN)
    unfold adjGain
    change p*q/(1+p*q)*(1/2-δ)^2 = dE*dN*(1/2-δ)^2/(den^2+dE*dN)
    have he : den^2*(p*q)=dE*dN := by dsimp [p,q]; field_simp [hd.ne']
    have hex : p*q/(1+p*q) = (dE*dN)/(den^2+dE*dN) := by
      apply (div_eq_div_iff h₁.ne' h₂.ne').mpr
      linear_combination he
    rw [hex]
    ring
  rw [←hgain]
  apply adjacent_branch_quad pp pp' qq qq' ha ha' hc hc' uE uN
  intro s hs u hu
  have hs₁ : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  have mk (d v : ℝ) (hd₀ : 0≤d) (hv : |v-1/2|≤δ) : d/den*max v (1-v)≤d := by
    rw [max_side_eq]
    calc
      _ ≤ d/den*den := mul_le_mul_of_nonneg_left (by unfold den; linarith) (div_nonneg hd₀ hd.le)
      _ = _ := div_mul_cancel₀ _ hd.ne'
  have e₁ : |s*p| * max α (1-α)≤dE := by rw [abs_mul,hs₁,abs_of_nonneg pp,one_mul]; exact mk dE α hdE uE
  have e₂ : |(-s)*q| * max γ (1-γ)≤dN := by rw [abs_mul,abs_neg,hs₁,abs_of_nonneg qq,one_mul]; exact mk dN γ hdN uN
  refine ⟨(hbox u hu).1,(hbox u hu).2.2.1,E _ e₁ u hu,?_⟩
  have ee := N ((-s)*q) (by simpa only [neg_mul] using e₂) u hu
  nlinarith only [ee]

#print axioms normalized_parallel_supports
#print axioms normalized_adjacent_supports
end OSP.Kuperberg

/- PaidDispatch -/


namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

theorem paid_dispatch {K : Set XY} {x y dE dW dN dS α β γ ζ a b c e : ℝ}
    (hx : 0<x) (hy : 0<y) (hxy : 8≤x*y)
    (hE : 0≤dE) (hW : 0≤dW) (hN : 0≤dN) (hS : 0≤dS)
    (hE' : dE≤37/100) (hN' : dN≤37/100)
    (hR : dW≤dE) (hT : dS≤dN)
    (huE : 0≤α ∧ α≤1) (huW : 0≤β ∧ β≤1) (huN : 0≤γ ∧ γ≤1) (huS : 0≤ζ ∧ ζ≤1)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (hxD : h≤(dE+dW)/2) (hyD : h≤(dN+dS)/2)
    (hs : S≤(dE+dW)/2+(dN+dS)/2) (hp : P≤((dE+dW)/2)*((dN+dS)/2))
    (hcost : (x*y-8)/(x*y)+(a+b+c+e)+(a+b+c+e)^2/4<7/500)
    (hbox : InUnitBox K) (E : RightSlope K dE α a) (W : LeftSlope K dW β b)
    (N : TopSlope K dN γ c) (S' : BottomSlope K dS ζ e) :
    ∃ a₁ a₂ a₃ a₄ : XY, K⊆convexHull ℝ ({a₁,a₂,a₃,a₄} : Set XY) ∧
      quadArea a₁ a₂ a₃ a₄<8/(x*y) := by
  let d : Fin 4 → ℝ := ![dE,dW,dN,dS]
  let o : Fin 4 → ℝ := ![|α-1/2|,|β-1/2|,|γ-1/2|,|ζ-1/2|]
  let A := a+b+c+e
  have hc' : (x*y-8)/(x*y)+A+A^2/4<7/500 := hcost
  have hAA : A+A^2/4 < 7/500 := by
    have B : 0≤(x*y-8)/(x*y) := div_nonneg (by linarith) (mul_pos hx hy).le
    linarith only [hc',B]
  have hA : A < 1/50 := by nlinarith only [hAA,sq_nonneg A]
  have hsum : a+c≤A := by dsimp [A]; linarith
  have move (g Z : ℝ)
      (hg : 7/500<g) (hz : Z≤1-g+A+A^2/4)
      (H : ∃ v₁ v₂ v₃ v₄ : XY, K⊆convexHull ℝ ({v₁,v₂,v₃,v₄} : Set XY) ∧
         volume (convexHull ℝ ({v₁,v₂,v₃,v₄} : Set XY))≤ENNReal.ofReal Z) :
      ∃ v₁ v₂ v₃ v₄ : XY, K⊆convexHull ℝ ({v₁,v₂,v₃,v₄} : Set XY) ∧
         quadArea v₁ v₂ v₃ v₄<8/(x*y) := by
    obtain ⟨v₁,v₂,v₃,v₄,hsub,hvol⟩ := H
    refine ⟨v₁,v₂,v₃,v₄,hsub,?_⟩
    have uz := area_saving_contradiction hx hy hc' hg hz
    rw [volume_quad_formula] at hvol
    have u := hvol.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr uz)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp u
  have single (d₀ u a₀ : ℝ) (hh : 7/500<singleGain d₀ |u-1/2|) (hA₀ : a₀≤A)
      (H : HasQuadVolume K (1-singleGain d₀ |u-1/2|+a₀)) :
      ∃ v₁ v₂ v₃ v₄ : XY, K⊆convexHull ℝ ({v₁,v₂,v₃,v₄} : Set XY) ∧
         quadArea v₁ v₂ v₃ v₄<8/(x*y) := by
    apply move (singleGain d₀ |u-1/2|) (1-singleGain d₀ |u-1/2|+a₀) hh
    · nlinarith only [hA₀,sq_nonneg A]
    · obtain ⟨v₁,v₂,v₃,v₄,hsub,hvol⟩ := H
      exact ⟨v₁,v₂,v₃,v₄,hsub,hvol.le⟩
  rcases depth_saving_choice d o (by simpa [d] using hR) (by simpa [d] using hT)
      rfl rfl hxD hyD hs hp with ⟨i,hi⟩|⟨hd,ho,hg⟩|⟨uE,uN,hg⟩
  · fin_cases i
    · exact single dE α a (by simpa [d,o] using hi) (by dsimp [A]; linarith)
        (right_side_branch hE (by linarith) ha huE.1 huE.2 hbox E)
    · exact single dW β b (by simpa [d,o] using hi) (by dsimp [A]; linarith)
        (left_side_branch hW (by linarith) hb huW.1 huW.2 hbox W)
    · exact single dN γ c (by simpa [d,o] using hi) (by dsimp [A]; linarith)
        (top_side_branch hN (by linarith) hc huN.1 huN.2 hbox N)
    · exact single dS ζ e (by simpa [d,o] using hi) (by dsimp [A]; linarith)
        (bottom_side_branch hS (by linarith) he huS.1 huS.2 hbox S')
  · exact move parallelGain (1-parallelGain+A+A^2/4) hg le_rfl
      (normalized_parallel_supports (by simpa [d] using hd 0) (by simpa [d] using hd 1)
        (by simpa [d] using hd 2) (by simpa [d] using hd 3) (by simpa [o] using ho 0)
        (by simpa [o] using ho 1) (by simpa [o] using ho 2) (by simpa [o] using ho 3)
        ha hb hc he E W N S')
  · have hGain : 7/500<adjGain dE dN := by simpa [d] using hg
    apply move (adjGain dE dN) (1-adjGain dE dN+(a+c)+(a+c)^2/4) hGain
    · have hsq := pow_le_pow_left₀ (by linarith : 0≤a+c) hsum 2
      linarith only [hsum,hsq]
    · exact normalized_adjacent_supports hE hN hE' hN' ha (by linarith)
        hc (by linarith) (by simpa [o] using uE) (by simpa [o] using uN) hbox E N

#print axioms paid_dispatch
end OSP.Kuperberg

/- OrderedBox -/


namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

theorem ordered_box_contradiction {K : Set XY} {l r b t E W N S₀ : ℝ}
    (hK : IsPlanarConvexBody K) (hbox : unitSquare ⊆ K)
    (hcross : ∀ p ∈ K, |p.1|≤1 ∨ |p.2|≤1)
    (hmin : ∀ a b c d : XY,
      K⊆convexHull ℝ ({a,b,c,d}:Set XY) → 8≤quadArea a b c d)
    (hsmall : (volume K).toReal ≤ M)
    (hl : 1≤l) (hr : 1≤r) (hb : 1≤b) (ht : 1≤t)
    (hLR : l≤r) (hBT : b≤t)
    (hE : |E|≤1) (hW : |W|≤1) (hN : |N|≤1) (hS : |S₀|≤1)
    (hEr : ((r,E):XY)∈K) (hWl : ((-l,W):XY)∈K)
    (hNt : ((N,t):XY)∈K) (hSb : ((S₀,-b):XY)∈K)
    (hbound : ∀ p∈K, -l≤p.1 ∧ p.1≤r ∧ -b≤p.2 ∧ p.2≤t) : False := by
  let x := l+r
  let y := b+t
  have hx : 0<x := by dsimp [x]; linarith
  have hy : 0<y := by dsimp [y]; linarith
  have Hrect : K⊆convexHull ℝ ({(-l,-b),(-l,t),(r,t),(r,-b)} : Set XY) := by
    have H := osp_rect_eq_convexHull_corners (show -l≤r by linarith) (show -b≤t by linarith)
    have hset : ({(-l,-b),(-l,t),(r,t),(r,-b)} : Set XY) =
        ({(-l,-b),(r,-b),(r,t),(-l,t)} : Set XY) := by
      ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto
    rw [hset,←H]
    intro p hp
    obtain ⟨hlp,hrp,hbp,htp⟩ := hbound p hp
    exact ⟨⟨hlp,hrp⟩,⟨hbp,htp⟩⟩
  have hxy : 8≤x*y := by
    have vv := hmin _ _ _ _ Hrect
    have ev := volume_quad_formula (-l,-b) (-l,t) (r,t) (r,-b)
    have ww : volume (convexHull ℝ ({(-l,-b),(-l,t),(r,t),(r,-b)} : Set XY))=ENNReal.ofReal (x*y) := by
      rw [show ({(-l,-b),(-l,t),(r,t),(r,-b)} : Set XY) =
        ({(-l,-b),(r,-b),(r,t),(-l,t)} : Set XY) by
          ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto,
        ←osp_rect_eq_convexHull_corners (by linarith : -l≤r) (by linarith : -b≤t),
        volume_rect (by linarith : -l≤r)]
      congr 1 <;> dsimp [x,y] <;> ring
    rw [ww] at ev
    have j := ENNReal.ofReal_le_ofReal vv
    rw [←ev] at j
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx.le hy.le)).mp j
  have hKf : volume K≠⊤ := ne_of_lt hK.2.1.measure_lt_top
  let A₁ := (volume (strip K Prod.fst)).toReal - (r-1)
  let A₂ := (volume (strip K fun p => -p.1)).toReal - (l-1)
  let A₃ := (volume (strip K Prod.snd)).toReal - (t-1)
  let A₄ := (volume (strip K fun p => -p.2)).toReal - (b-1)
  have memo := exact_strip_cost hK.2.1.measurableSet hKf hK.1 hbox hcross hr hl ht hb hEr hWl hNt hSb hxy hsmall
  change 0≤A₁ ∧ 0≤A₂ ∧ 0≤A₃ ∧ 0≤A₄ ∧ _ at memo
  let a := 2*A₁/x
  let b₁ := 2*A₂/x
  let c := 2*A₃/y
  let e := 2*A₄/y
  obtain ⟨ha,hb₁,hc,he,hcost⟩ := memo
  change (x*y-8)/(x*y)+(a+b₁+c+e)+(a+b₁+c+e)^2/4<7/500 at hcost
  have wsum := sum_of_strip_excesses hK.2.1.measurableSet hKf hbox hcross
  have sumE : x+y+(A₁+A₂+A₃+A₄)=(volume K).toReal := by
    dsimp [x,y,A₁,A₂,A₃,A₄]; linarith only [wsum]
  have hxyM : x+y≤M := by linarith only [sumE,hsmall,ha,hb₁,hc,he]
  obtain ⟨ah,bh,sh,ph⟩ := depth_hypotheses_from_box hx hy hxy hxyM
  let dE := (r-1)/x
  let dW := (l-1)/x
  let dN := (t-1)/y
  let dS := (b-1)/y
  have hmeanX : (dE+dW)/2=1/2-1/x := by dsimp [dE,dW,x]; field_simp [show l+r≠0 by linarith]; ring
  have hmeanY : (dN+dS)/2=1/2-1/y := by dsimp [dN,dS,y]; field_simp [show b+t≠0 by linarith]; ring
  have hxB : x≤M-L := by
    have yh := width_lower hy hx (by rwa [mul_comm]) (by linarith only [hxyM])
    linarith only [hxyM,yh]
  have hyB : y≤M-L := by
    have xh := width_lower hx hy hxy hxyM
    linarith only [hxyM,xh]
  have hE' : dE≤37/100 := by
    apply (div_le_iff₀ hx).mpr
    norm_num [M,L] at hxB
    dsimp [x] at hxB ⊢
    linarith only [hxB,hl]
  have hN' : dN≤37/100 := by
    apply (div_le_iff₀ hy).mpr
    norm_num [M,L] at hyB
    dsimp [y] at hyB ⊢
    linarith only [hyB,hb]
  let α := (E+b)/y
  let β := (W+b)/y
  let γ := (N+l)/x
  let ζ := (S₀+l)/x
  have ini {v u w : ℝ} (hv : |v|≤1) (hu : 1≤u) (hw : 1≤w) :
      0≤(v+u)/(u+w) ∧ (v+u)/(u+w)≤1 := by
    have hh : 0<u+w := by linarith
    exact ⟨div_nonneg (by linarith [(abs_le.mp hv).1]) hh.le,
      (div_le_one hh).mpr (by linarith [(abs_le.mp hv).2])⟩
  let B : XY→XY := fun p => ((p.1+l)/x,(p.2+b)/y)
  let K' := B '' K
  have hK' : InUnitBox K' := by
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨hpl,hpr,hpb,hpt⟩ := hbound p hp
    exact ⟨div_nonneg (by linarith) hx.le,(div_le_one hx).mpr (by dsimp [x]; linarith),
      div_nonneg (by linarith) hy.le,(div_le_one hy).mpr (by dsimp [y]; linarith)⟩
  obtain ⟨hR,hL,hT,hB⟩ := all_unit_support_inequalities hK.1 hr hl ht hb hE hW hN hS
    hEr hWl hNt hSb hbound hbox hKf (by dsimp [A₁] at ha; linarith)
      (by dsimp [A₂] at hb₁; linarith) (by dsimp [A₃] at hc; linarith) (by dsimp [A₄] at he; linarith)
  have RR : RightSlope K' dE α a := by
    intro s hs z hz
    rcases hz with ⟨p,hp,rfl⟩
    exact hR s hs p hp
  have LL : LeftSlope K' dW β b₁ := by
    intro s hs z hz
    rcases hz with ⟨p,hp,rfl⟩
    exact hL s hs p hp
  have TT : TopSlope K' dN γ c := by
    intro s hs z hz
    rcases hz with ⟨p,hp,rfl⟩
    exact hT s hs p hp
  have BB : BottomSlope K' dS ζ e := by
    intro s hs z hz
    rcases hz with ⟨p,hp,rfl⟩
    exact hB s hs p hp
  obtain ⟨v₁,v₂,v₃,v₄,hh,hh'⟩ := paid_dispatch
    (K:=K') (dE:=dE) (dW:=dW) (dN:=dN) (dS:=dS) (α:=α) (β:=β) (γ:=γ) (ζ:=ζ)
    (a:=a) (b:=b₁) (c:=c) (e:=e) hx hy hxy
    (div_nonneg (by linarith) hx.le) (div_nonneg (by linarith) hx.le)
    (div_nonneg (by linarith) hy.le) (div_nonneg (by linarith) hy.le)
    hE' hN' (div_le_div_of_nonneg_right (by linarith) hx.le)
    (div_le_div_of_nonneg_right (by linarith) hy.le)
    (ini hE hb ht) (ini hW hb ht) (ini hN hl hr) (ini hS hl hr)
    (div_nonneg (by positivity) hx.le) (div_nonneg (by positivity) hx.le)
    (div_nonneg (by positivity) hy.le) (div_nonneg (by positivity) hy.le)
    (by rwa [hmeanX]) (by rwa [hmeanY]) (by rwa [hmeanX,hmeanY]) (by rwa [hmeanX,hmeanY])
    hcost hK' RR LL TT BB
  exact upper_from_unit_quad hx hy hmin (fun p hp => hh ⟨p,hp,rfl⟩) hh'

#print axioms ordered_box_contradiction
end OSP.Kuperberg

/- NormalizedClosure -/


namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def signB (x : Bool) : ℝ := if x then -1 else 1

def boxReflect (x y : Bool) : Aff2 where
  p₀ := (0,0)
  u := (signB x,0)
  v := (0,signB y)
  hdet := by cases x <;> cases y <;> norm_num [det2,signB]

@[simp] theorem boxReflect_apply (x y : Bool) (p : XY) :
    (boxReflect x y).apply p = (signB x*p.1, signB y*p.2) := by
  ext <;> simp [boxReflect,Aff2.apply,mkLin2_apply,mul_comm]

theorem boxReflect_det_abs (x y : Bool) :
    |det2 (boxReflect x y).u (boxReflect x y).v|=1 := by
  cases x <;> cases y <;> norm_num [boxReflect,det2,signB]

theorem boxReflect_invol (x y : Bool) (p : XY) :
    (boxReflect x y).apply ((boxReflect x y).apply p)=p := by
  cases x <;> cases y <;> ext <;> simp [signB]

theorem quad_min_reflect {K : Set XY} (x y : Bool)
    (H : ∀ a b c d : XY,
      K⊆convexHull ℝ ({a,b,c,d}:Set XY) → 8≤quadArea a b c d) :
    ∀ a b c d : XY, (boxReflect x y).apply '' K ⊆ convexHull ℝ ({a,b,c,d}:Set XY) →
      8≤quadArea a b c d := by
  let f := boxReflect x y
  intro a b c d h
  have eq : f.apply '' convexHull ℝ ({a,b,c,d}:Set XY) =
      convexHull ℝ ({f.apply a,f.apply b,f.apply c,f.apply d}:Set XY) := by
    rw [Aff2.image_convexHull]
    congr 1
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hq ⊢
      rcases hq with rfl|rfl|rfl|rfl <;> simp
    · intro hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ⟨a,by simp,rfl⟩
      · exact ⟨b,by simp,rfl⟩
      · exact ⟨c,by simp,rfl⟩
      · exact ⟨d,by simp,rfl⟩
  have inc : K⊆convexHull ℝ ({f.apply a,f.apply b,f.apply c,f.apply d}:Set XY) := by
    intro p hp
    rw [←eq]
    exact ⟨f.apply p,h ⟨p,hp,rfl⟩,boxReflect_invol x y p⟩
  have h8 := H _ _ _ _ inc
  rw [Aff2.quadArea_map,show |det2 f.u f.v|=1 from boxReflect_det_abs x y,one_mul] at h8
  exact h8

theorem normalized_bound_complete : NormalizedBound := by
  intro K hK hbox hcross hmin
  by_contra! hsmall
  obtain ⟨l,r,b,t,E,W,N,S₀,hl,hr,hb,ht,aE,aW,aN,aS,mE,mW,mN,mS,hm⟩ :=
    normalized_box_tips hK.2.1 hbox hcross
  have core (x y : Bool) :
      let f := boxReflect x y
      let Q := f.apply '' K
      IsPlanarConvexBody Q ∧ unitSquare⊆Q ∧
        (∀ p∈Q, |p.1|≤1 ∨ |p.2|≤1) ∧
        (∀ a b c d : XY, Q⊆convexHull ℝ ({a,b,c,d}:Set XY) → 8≤quadArea a b c d) ∧
        (volume Q).toReal≤M := by
    dsimp only
    refine ⟨(boxReflect x y).body_image hK,?_,?_,quad_min_reflect x y hmin,?_⟩
    · intro p hp
      refine ⟨(boxReflect x y).apply p,hbox ?_,boxReflect_invol x y p⟩
      change (-1≤p.1 ∧ p.1≤1) ∧ (-1≤p.2 ∧ p.2≤1) at hp
      rcases hp with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      change ((-1≤((boxReflect x y).apply p).1) ∧ ((boxReflect x y).apply p).1≤1) ∧
        ((-1≤((boxReflect x y).apply p).2) ∧ ((boxReflect x y).apply p).2≤1)
      cases x <;> cases y <;> simp [signB] <;>
        exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
    · rintro p ⟨q,hq,rfl⟩
      cases x <;> cases y <;> simpa [signB,abs_neg] using hcross q hq
    · rw [Aff2.volume_image,boxReflect_det_abs]; simpa using hsmall
  by_cases hLR : l≤r <;> by_cases hBT : b≤t
  · exact ordered_box_contradiction hK hbox hcross hmin hsmall hl hr hb ht hLR hBT
      aE aW aN aS mE mW mN mS hm
  · obtain ⟨Q₁,Q₂,Q₃,Q₄,Q₅⟩ := core false true
    let Q := (boxReflect false true).apply '' K
    have H (p : XY) (hp : p∈K) : (p.1,-p.2)∈Q := by
      exact ⟨p,hp,by simp [signB]⟩
    apply ordered_box_contradiction (K:=Q) Q₁ Q₂ Q₃ Q₄ Q₅ hl hr ht hb hLR
      (le_of_not_ge hBT) (E:= -E) (W:= -W) (N:=S₀) (S₀:=N)
      (by simpa using aE) (by simpa using aW) aS aN
      (H _ mE) (H _ mW) (by simpa using H _ mS) (H _ mN)
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm p hp
    simp [signB]; exact ⟨h₁,h₂,by linarith,by linarith⟩
  · obtain ⟨Q₁,Q₂,Q₃,Q₄,Q₅⟩ := core true false
    let Q := (boxReflect true false).apply '' K
    have H (p : XY) (hp : p∈K) : (-p.1,p.2)∈Q := by
      exact ⟨p,hp,by simp [signB]⟩
    apply ordered_box_contradiction (K:=Q) Q₁ Q₂ Q₃ Q₄ Q₅ hr hl hb ht
      (le_of_not_ge hLR) hBT (E:=W) (W:=E) (N:= -N) (S₀:= -S₀)
      aW aE (by simpa using aN) (by simpa using aS)
      (by simpa using H _ mW) (H _ mE) (H _ mN) (H _ mS)
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm p hp
    simp [signB]; exact ⟨by linarith,by linarith,h₃,h₄⟩
  · obtain ⟨Q₁,Q₂,Q₃,Q₄,Q₅⟩ := core true true
    let Q := (boxReflect true true).apply '' K
    have H (p : XY) (hp : p∈K) : (-p.1,-p.2)∈Q := by
      exact ⟨p,hp,by simp [signB]⟩
    apply ordered_box_contradiction (K:=Q) Q₁ Q₂ Q₃ Q₄ Q₅ hr hl ht hb
      (le_of_not_ge hLR) (le_of_not_ge hBT) (E:= -W) (W:= -E) (N:= -S₀) (S₀:= -N)
      (by simpa using aW) (by simpa using aE) (by simpa using aS) (by simpa using aN)
      (by simpa using H _ mW) (H _ mE) (by simpa using H _ mS) (H _ mN)
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm p hp
    simp [signB]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem kuperberg_quadrilateral_complete {K : Set XY} (hK : IsPlanarConvexBody K) :
    ∃ a b c d : XY, K ⊆ convexHull ℝ ({a,b,c,d}:Set XY) ∧
      volume (convexHull ℝ ({a,b,c,d}:Set XY)) < ENNReal.ofReal (320/227)*volume K :=
  kuperberg_from_normalized normalized_bound_complete hK

#print axioms kuperberg_quadrilateral_complete
end OSP.Kuperberg
