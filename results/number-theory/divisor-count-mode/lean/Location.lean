import Exclude
import Adjacent
import ModeIneq

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode
lemma ratio_displacement {l k:ℝ} (hl:0<l) : |k/l-1|=|k-l|/l :=by
  calc
    _=|(k-l)/l|:=congrArg abs (by field_simp [hl.ne'] <;> ring)
    _=_:=by rw [abs_div,abs_of_pos hl]

-- Uniform among ALL maximizers, with no choice of tie-break.
theorem locate_modes (sd:SelbergPrior) (st:StirlingPrior) (hq:SquarefreePrior)
    (ha:Differentiable ℂ A) (hf:Differentiable ℂ F) : ∃ K:ℝ,0<K ∧
    ∀ᶠ x:ℕ in atTop,∀ d:ℕ,Mode x d→powTwo d ∧
      lam x+c-1-K/lam x≤(val d:ℝ) ∧ (val d:ℝ)≤lam x+c+K/lam x :=by
  have hC:0<C:=by linarith [C_gt_half sd hq]
  let G:=realF (deriv F) 1
  have hc:c=G/C:=c_real sd
  obtain ⟨D,δ,hD,hδ,hδmax,H⟩:=local_coeff_estimates hf (real_sd_F sd st hf)
  obtain ⟨ρ,hρ,hρmax,Hρ⟩:=ratio_near_one hf (real_sd_F sd st hf) (show 0<C/2 by positivity)
  let e:=min δ ρ/2
  have he:0<e:=by unfold e; positivity
  have heδ:2*e≤δ:=by unfold e; linarith [min_le_left δ ρ]
  have heρ:2*e≤ρ:=by unfold e; linarith [min_le_right δ ρ]
  let J:=|G|+2*D
  let K0:=2*J/C+1
  let E:=D*(K0+2)
  let K:=(K0+2)*E/C+1
  have hJ:0≤J:=by unfold J; positivity
  have hK0:0≤K0:=by unfold K0; positivity
  have hE:0≤E:=by unfold E; positivity
  have hK:0<K:=by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [H,Hρ,mode_near_one sd st hq hf he,all_modes_power sd st hq ha hf,
    eventually_gt_atTop (0:ℕ),lam_tendsto.eventually (eventually_gt_atTop (max 1 (1/e)))] with x hext hpos hnear hpow hx hl
  intro d hd
  let k:=val d
  let l:=lam x
  have hl1:1<l:=(le_max_left _ _).trans_lt hl
  have hl0:0<l:=by linarith
  have h1l:1/l<e:=by
    have H0:1/e<l:=(le_max_right _ _).trans_lt hl
    apply (div_lt_iff₀ hl0).mpr
    have H1:1<l*e:=(div_lt_iff₀ he).mp H0
    linarith [mul_comm l e]
  have hkr:|(k:ℝ)/l-1|<e:=hnear d hd
  have he1:e<1:=by linarith [heδ,hδmax]
  have hk:0<k:=Nat.pos_of_ne_zero (fun hh=>by simp [hh] at hkr; linarith)
  let j:=k-1
  have hj:j+1=k:=Nat.sub_add_cancel hk
  have hcast:(j:ℝ)+1=(k:ℝ):=by exact_mod_cast hj
  have hkrj:|(j:ℝ)/l-1|<2*e:=by
    have H0:=abs_add_le ((k:ℝ)/l-1) (-(1/l))
    rw [abs_neg,abs_of_pos (show 0<1/l by positivity),show (k:ℝ)/l-1+ -(1/l)=(j:ℝ)/l-1 by rw [←hcast]; ring] at H0
    linarith
  have hkrnext:|((k+1:ℕ):ℝ)/l-1|<2*e:=by
    have H0:=abs_add_le ((k:ℝ)/l-1) (1/l)
    rw [abs_of_pos (show 0<1/l by positivity),show (k:ℝ)/l-1+1/l=((k+1:ℕ):ℝ)/l-1 by push_cast; ring] at H0
    linarith
  have hdk:powTwo d:=hpow d hd
  have hcmp (i:ℕ):Fc x i≤Fc x k:=by
    change freq x (2^i)≤freq x (2^k)
    have heq:d=2^k:=hdk
    rw [←heq]; exact hd _
  let a:=ratioCount Fc x j; let b:=ratioCount Fc x k
  let u:=l*(b-a); let v:=l*(ratioCount Fc x (k+1)-b)
  have Hleft:(k-l)*a≤u:=by
    have HH:=left_compare (N:=Fc) hx hl0 (show Fc x j≤Fc x (j+1) by rw [hj]; exact hcmp j)
    rw [hj,hcast] at HH; exact HH
  have Hright:v≤((k:ℝ)+1-l)*b:=right_compare hx hl0 (hcmp (k+1))
  have Ha:C/2≤a:=by
    have HH:=hpos j (hkrj.trans_le heρ)
    change |a-C|≤C/2 at HH
    linarith [(abs_le.mp HH).1]
  have Hb:C/2≤b:=by
    have HH:=hpos k (hkr.trans (by linarith [heρ]))
    change |b-C|≤C/2 at HH
    linarith [(abs_le.mp HH).1]
  have Hk:=hext k (hkr.trans (by linarith [heδ]))
  have Hj:=hext j (hkrj.trans_le heδ)
  have Huer:|u-G|≤D*(|(j:ℝ)/l-1|+1/l):=by
    have HH:=Hj.2 (by rw [hj]; exact hkr.trans (by linarith [heδ]))
    rw [hj] at HH; exact HH
  have Hver:|v-G|≤D*(|(k:ℝ)/l-1|+1/l):=Hk.2 (hkrnext.trans_le heδ)
  have H1:1/l≤1:= (div_le_one hl0).mpr hl1.le
  have Hup:|u-G|≤2*D:=Huer.trans (by nlinarith [mul_le_mul_of_nonneg_left (show |(j:ℝ)/l-1|+1/l≤2 by linarith [hkrj,heδ,hδmax]) hD])
  have Hvp:|v-G|≤2*D:=Hver.trans (by nlinarith [mul_le_mul_of_nonneg_left (show |(k:ℝ)/l-1|+1/l≤2 by linarith [hkr,he1]) hD])
  have Hu:|u|≤J:=by
    have H0:=abs_add_le (u-G) G; rw [sub_add_cancel] at H0; unfold J; linarith
  have Hv:|v|≤J:=by
    have H0:=abs_add_le (v-G) G; rw [sub_add_cancel] at H0; unfold J; linarith
  have Hoff:|(k:ℝ)-l|≤K0:=mode_bounds_scalar hC Ha Hb Hleft Hright Hu Hv hJ
  have Hoffj:|(j:ℝ)-l|≤K0+1:=by
    have H0:=abs_add_le ((k:ℝ)-l) (-1); rw [show (k:ℝ)-l+ -1=(j:ℝ)-l by linarith,abs_neg,abs_one] at H0
    linarith
  rw [ratio_displacement hl0] at Huer Hver
  have hkj:|(j:ℝ)-l|/l≤(K0+1)/l:=div_le_div_of_nonneg_right Hoffj hl0.le
  have hkk:|(k:ℝ)-l|/l≤(K0+1)/l:=div_le_div_of_nonneg_right (Hoff.trans (by linarith)) hl0.le
  have HDer (r:ℝ) (hr:r≤(K0+1)/l):D*(r+1/l)≤E/l:=by
    have Hm:=mul_le_mul_of_nonneg_left (add_le_add hr (le_refl (1/l))) hD
    exact Hm.trans_eq (by unfold E; ring)
  have HA:|a-C|≤E/l:=by
    have HH:=Hj.1
    change |a-C|≤D*(|(j:ℝ)/l-1|+1/l) at HH
    rw [ratio_displacement hl0] at HH; exact HH.trans (HDer _ hkj)
  have HB:|b-C|≤E/l:=by
    have HH:=Hk.1
    change |b-C|≤D*(|(k:ℝ)/l-1|+1/l) at HH
    rw [ratio_displacement hl0] at HH; exact HH.trans (HDer _ hkk)
  have HU:=Huer.trans (HDer _ hkj)
  have HV:=Hver.trans (HDer _ hkk)
  obtain ⟨Hlow,Hhigh⟩:=refine_scalar hl0 hC hK0 hE Hoff HA HB HU HV Hleft Hright
  have Hbig:(K0+2)*E/C/l≤K/l:=div_le_div_of_nonneg_right (by unfold K; linarith) hl0.le
  refine ⟨hdk,?_,?_⟩
  · rw [hc]; change l+G/C-1-K/l≤(k:ℝ); linarith
  · rw [hc]; change (k:ℝ)≤l+G/C+K/l; linarith
end DivisorMode
