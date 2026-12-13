import CapRound

namespace OSP.Furedi

theorem Coverable.scaleUp {rs S} (c : Coverable rs S) (N₀ : ℝ) (hn : 0 < N₀) :
    Coverable (rs.map (N₀*·)) (fun x => S (x.1/N₀,x.2/N₀)) := by
  obtain ⟨ds,heq,hc⟩ := c
  let f : Disk → Disk := fun d => ⟨(N₀*d.center.1,N₀*d.center.2),N₀*d.radius⟩
  refine ⟨ds.map f,by simp [f,List.map_map,Function.comp_def,← heq],?_⟩
  intro x hx
  obtain ⟨d,hd,h⟩ := hc _ hx
  refine ⟨f d,List.mem_map_of_mem hd,?_⟩
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg N₀)
  dsimp [sqdist,f] at h2 ⊢
  field_simp [ne_of_gt hn] at h2
  nlinarith only [h2]

theorem Coverable.scaleDown {rs S} (N₀ : ℝ) (hn : 0 < N₀)
    (c : Coverable (rs.map (N₀*·)) (fun x => S (x.1/N₀,x.2/N₀))) :
    Coverable rs S := by
  obtain ⟨ds,heq,hc⟩ := c
  let f : Disk → Disk := fun d => ⟨(d.center.1/N₀,d.center.2/N₀),d.radius/N₀⟩
  refine ⟨ds.map f,?_,?_⟩
  · have h' := congrArg (List.map (· / N₀)) heq
    simpa [f,List.map_map,Function.comp_def,ne_of_gt hn] using h'
  · intro x hx
    have H : S ((N₀*x.1)/N₀,(N₀*x.2)/N₀) := by simpa [ne_of_gt hn] using hx
    obtain ⟨d,hd,h⟩ := hc (N₀*x.1,N₀*x.2) H
    refine ⟨f d,List.mem_map_of_mem hd,?_⟩
    dsimp [sqdist,f] at h ⊢
    have h3 : (x.1-d.center.1/N₀)^2+(x.2-d.center.2/N₀)^2 =
       ((N₀*x.1-d.center.1)^2+(N₀*x.2-d.center.2)^2)/N₀^2 := by
      field_simp [ne_of_gt hn]
      <;> ring
    rw [h3, div_pow]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem weight_scale (rs : List ℝ) (z : ℝ) :
    weights (rs.map (z*·)) = z^2 * weights rs := by
  induction rs with
  | nil => simp [weights]
  | cons a rs ih =>
    simp only [weights, List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem min_width_pos {a b : ℤ} (ha : a≤N) (hb : b≤N) (hab : 0<a+b) :
    0 < 2 * ucos (max 0 (max (-a) (-b))) := by
  let y := max (0:ℤ) (max (-a) (-b))
  have N0 : (0:ℤ)<N := by norm_num [N]
  have hy : 0≤y := le_max_left _ _
  have hyn : y<N := by
    unfold y; simp only [max_lt_iff]
    omega
  have hr : 0<N2-y*y := by
    unfold N2
    have h := mul_pos (sub_pos.mpr hyn) (show 0<N+y by omega)
    nlinarith
  obtain ⟨h0,h1,h2⟩ := fsqrt_sq_bounds (N2-y*y) hr.le
  unfold ucos csqrt
  change 0<2*(if fsqrt (N2-y*y)*fsqrt (N2-y*y)=N2-y*y then fsqrt (N2-y*y) else fsqrt (N2-y*y)+1)
  split
  · rename_i e; by_contra! h; have z : fsqrt (N2-y*y)=0 := by omega
    rw [z,mul_zero] at e
    omega
  · omega

theorem grid_width_bounds {a b : ℤ} (ha : a≤N) (hb : b≤N) (hab : 0<a+b) :
    let inner := max (0:ℤ) (max (-a) (-b))
    let W := 2*ucos inner
    0<W ∧ 1-(max 0 (max (-(a:ℝ)/(N:ℝ)) (-(b:ℝ)/(N:ℝ))))^2
      ≤ ((W:ℝ)/(N:ℝ)/2)^2 := by
  dsimp
  let y := max (0:ℤ) (max (-a) (-b))
  have N0i : 0<N := by norm_num [N]
  have hy : 0≤y := le_max_left _ _
  have hyn : y<N := by
    unfold y; simp only [max_lt_iff]
    omega
  have hr : 0≤N2-y*y := by
    unfold N2
    nlinarith [mul_nonneg (sub_nonneg.mpr hyn.le) (show 0≤N+y by omega)]
  have hu := (rounded_sqrt (N2-y*y) hr).2
  have hn : 0<(N:ℝ) := by exact_mod_cast N0i
  have hyp : (0:ℝ)≤((N2-y*y:ℤ):ℝ) := by exact_mod_cast hr
  have rr := Real.sq_sqrt hyp
  have s0 := Real.sqrt_nonneg ((N2-y*y:ℤ):ℝ)
  have ss := mul_nonneg (sub_nonneg.mpr hu) (show 0≤(csqrt (N2-y*y):ℝ)+Real.sqrt ↑(N2-y*y) by linarith)
  have u2 : (N:ℝ)^2-(y:ℝ)^2≤(ucos y:ℝ)^2 := by
    unfold N2 at rr ss
    push_cast at rr ss
    unfold ucos
    unfold N2
    push_cast
    nlinarith
  constructor
  · exact min_width_pos ha hb hab
  · have ey : max (0:ℝ) (max (-(a:ℝ)/(N:ℝ)) (-(b:ℝ)/(N:ℝ))) = (y:ℝ)/(N:ℝ) := by
      unfold y
      push_cast
      calc
        max (0:ℝ) (max (-(a:ℝ)/(N:ℝ)) (-(b:ℝ)/(N:ℝ))) =
          max ((0:ℝ)/(N:ℝ)) (max (-(a:ℝ)/(N:ℝ)) (-(b:ℝ)/(N:ℝ))) := by simp
        _ = max (0:ℝ) (max (-(a:ℝ)) (-(b:ℝ)))/(N:ℝ) := by
          rw [max_div_div_right hn.le, max_div_div_right hn.le]
    change 1-(max 0 (max (-(a:ℝ)/↑N) (-(b:ℝ)/↑N)))^2 ≤
      (((2*ucos y:ℤ):ℝ)/(N:ℝ)/2)^2
    rw [ey]
    push_cast
    field_simp
    nlinarith only [u2]

#print axioms Coverable.scaleDown
#print axioms grid_width_bounds
end OSP.Furedi
