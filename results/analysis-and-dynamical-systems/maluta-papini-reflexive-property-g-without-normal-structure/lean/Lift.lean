import Ultra
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {U : Ultrafilter ℕ} (T : HilbertUltra U H K)
variable {e : ℕ→H} (he : Orthonormal ℝ e)
def repIndex (z : UI T (e:=e)) : ℕ→ℕ := Classical.choose z.property
lemma repIndex_spec (z : UI T (e:=e)) : UE T (e:=e) (repIndex T z) = z.val :=
  Classical.choose_spec z.property
include he
lemma lift_list {m : ℕ} (v : Fin m ↪ UI T (e:=e)) :
    ∃ f : ℕ→(Fin m ↪ ℕ), ∀ᶠ n in U, ∀ r : Fin m, f n r = repIndex T (v r) n := by
  classical
  have H (r s : Fin m) : ∀ᶠ n in U,
      repIndex T (v r) n=repIndex T (v s) n → r=s := by
    by_cases h : r=s
    · exact Eventually.of_forall (fun n _ => h)
    · have hne : ¬ ∀ᶠ n in U, repIndex T (v r) n=repIndex T (v s) n := by
        intro heq
        have eq := (UE_eq_iff T he).mpr heq
        rw [repIndex_spec,repIndex_spec] at eq
        exact h (v.injective (Subtype.ext eq))
      filter_upwards [U.eventually_not.mpr hne] with n hn
      exact fun heq => False.elim (hn heq)
  have HI : ∀ᶠ n in U, Function.Injective (fun r : Fin m => repIndex T (v r) n) :=
    eventually_all.2 fun r => eventually_all.2 fun s => H r s
  let f (n : ℕ) : Fin m ↪ ℕ := if h : Function.Injective (fun r : Fin m => repIndex T (v r) n)
    then ⟨fun r => repIndex T (v r) n,h⟩ else Fin.valEmbedding
  refine ⟨f,?_⟩
  filter_upwards [HI] with n hn
  intro r; simp [f,hn]
lemma F_lim_lift {m : ℕ} (v : Fin m ↪ UI T (e:=e)) (x : ℕ→H) (hx : BSeq x) :
    ∃ f : ℕ→(Fin m ↪ ℕ), Tendsto (fun n => F e (f n) (x n)) U
      (𝓝 (F (eUltra T (e:=e)) v (T.point x))) := by
  obtain ⟨f,hf⟩ := lift_list T he v
  refine ⟨f,?_⟩
  unfold F
  apply tendsto_finsetSum
  intro r _
  have B := (T.inner_lim x _ hx (seq_e_bdd he (repIndex T (v r)))).const_mul (weight r.val)
  have E : T.point (fun n => e (repIndex T (v r) n)) = eUltra T (e:=e) (v r) :=
    repIndex_spec T (v r)
  rw [E] at B
  exact B.congr' (by filter_upwards [hf] with n hn; simp [coord,hn r])
lemma lower_list {m : ℕ} (f : ℕ→(Fin m ↪ ℕ)) :
    ∃ v : Fin m ↪ UI T (e:=e), ∀ r, (v r).val=UE T (e:=e) (fun n => f n r) := by
  let z : Fin m → UI T (e:=e) :=
    fun r => ⟨UE T (e:=e) (fun n => f n r),⟨fun n => f n r,rfl⟩⟩
  have hz : Function.Injective z := by
    intro r s h
    have H := (UE_eq_iff T he).mp (congrArg Subtype.val h)
    obtain ⟨n,hn⟩ := H.exists
    exact (f n).injective hn
  exact ⟨⟨z,hz⟩,fun _ => rfl⟩
lemma F_lim_lower {m : ℕ} (f : ℕ→(Fin m ↪ ℕ)) (x : ℕ→H) (hx : BSeq x) :
    ∃ v : Fin m ↪ UI T (e:=e), Tendsto (fun n => F e (f n) (x n)) U
      (𝓝 (F (eUltra T (e:=e)) v (T.point x))) := by
  obtain ⟨v,hv⟩ := lower_list T he f
  refine ⟨v,?_⟩
  unfold F
  apply tendsto_finsetSum
  intro r _
  have B := (T.inner_lim x _ hx (seq_e_bdd he (fun n => f n r))).const_mul (weight r.val)
  simp only [coord,eUltra,hv]
  exact B
lemma W_bdd {x : ℕ→H} (hx : BSeq x) : BSeq (fun n => Wt e (x n)) := by
  obtain ⟨M,hM⟩ := hx
  refine ⟨2*M,?_⟩
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (W_nonneg he _)]
  linarith [W_bound he (x n),hM n]
lemma W_lim (x : ℕ→H) (hx : BSeq x) :
    Tendsto (fun n => Wt e (x n)) U (𝓝 (Wt (eUltra T (e:=e)) (T.point x))) := by
  classical
  let y := uLim U (fun n => Wt e (x n))
  have hy : Tendsto (fun n => Wt e (x n)) U (𝓝 y) := uLim_tendsto U (W_bdd he hx)
  let Z := Wt (eUltra T (e:=e)) (T.point x)
  have hZ : Z=y := by
    apply le_antisymm
    · apply W_le
      intro m v
      obtain ⟨f,hf⟩ := F_lim_lift T he v x hx
      exact le_of_tendsto_of_tendsto hf hy (Eventually.of_forall (fun n => F_le_W he (f n) (x n)))
    · by_contra! h
      obtain ⟨M,hM⟩ := hx
      let s := (Z+y)/2
      have hs : Z<s := by dsimp [s]; linarith
      have hsy : s<y := by dsimp [s]; linarith
      have hlim : Tendsto (fun q => s+weight q*(2*M)) atTop (𝓝 s) := by
        simpa using (weight_tendsto.mul_const (2*M)).const_add s
      obtain ⟨q,hq⟩ := (hlim.eventually (gt_mem_nhds hsy)).exists
      have hH : ∀ᶠ n in U,s+weight q*(2*‖x n‖)<Wt e (x n) := by
        filter_upwards [hy.eventually (lt_mem_nhds hq)] with n hn
        have B := mul_le_mul_of_nonneg_left (show 2*‖x n‖≤2*M by linarith [hM n]) (weight_pos q).le
        linarith
      let f (n : ℕ) : Fin q ↪ ℕ :=
        if hh : s+weight q*(2*‖x n‖)<Wt e (x n) then Classical.choose (truncated_gt he (x n) q hh)
        else Fin.valEmbedding
      have hf : ∀ᶠ n in U,s<F e (f n) (x n) := by
        filter_upwards [hH] with n hn
        simp only [f,dif_pos hn]
        exact Classical.choose_spec (truncated_gt he (x n) q hn)
      obtain ⟨v,hv⟩ := F_lim_lower T he f x ⟨M,hM⟩
      have B := ge_of_tendsto hv (hf.mono (fun _ h => h.le))
      exact (not_lt_of_ge (B.trans (F_le_W (ultra_orthonormal T he) v (T.point x)))) hs
  rw [← hZ] at hy
  exact hy
end MP
