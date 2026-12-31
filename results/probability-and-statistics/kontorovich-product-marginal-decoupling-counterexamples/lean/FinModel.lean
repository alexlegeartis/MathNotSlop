import Transport
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

def finEtaRaw {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) (h k : FinWord n) : ℝ :=
  tv (finSuffixLaw w i j h) (finSuffixLaw w i j k)

theorem fin_eta_raw {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h k : BlockWord m) :
    finEtaRaw (transport (wordEquiv m) w) (coordEquiv m i) (coordEquiv m j)
      (wordEquiv m h) (wordEquiv m k)=sourceEtaRaw w i j h k := by
  rw [finEtaRaw,fin_suffix_transport,fin_suffix_transport,transport_tv]
  rfl

def finEtaValues {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun hk : FinWord n×FinWord n=>finSameBefore i hk.1 hk.2)).image
      (fun hk=>finEtaRaw w i j hk.1 hk.2)

theorem fin_eta_mem {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) (t : ℝ) :
    t∈finEtaValues w i j↔∃h k,finSameBefore i h k∧finEtaRaw w i j h k=t := by
  classical
  simp [finEtaValues,Finset.mem_image]

theorem fin_eta_values_nonempty {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) :
    (finEtaValues w i j).Nonempty := by
  let h : FinWord n:=fun _=>false
  exact ⟨finEtaRaw w i j h h,(fin_eta_mem _ _ _ _).mpr ⟨h,h,fun _ _=>rfl,rfl⟩⟩

def finEtaBar {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) : ℝ :=
  (finEtaValues w i j).max' (fin_eta_values_nonempty w i j)

theorem fin_eta_values {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    finEtaValues (transport (wordEquiv m) w) (coordEquiv m i) (coordEquiv m j)=etaValues w i j := by
  ext t
  rw [fin_eta_mem,eta_mem]
  constructor
  · rintro ⟨h,k,H,he⟩
    obtain ⟨h',rfl⟩ := (wordEquiv m).surjective h
    obtain ⟨k',rfl⟩ := (wordEquiv m).surjective k
    exact ⟨h',k',(fin_before_equiv i h' k').mp H,(fin_eta_raw w i j h' k').symm.trans he⟩
  · rintro ⟨h,k,H,he⟩
    exact ⟨wordEquiv m h,wordEquiv m k,(fin_before_equiv i h k).mpr H,(fin_eta_raw w i j h k).trans he⟩

theorem fin_eta_bar {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    finEtaBar (transport (wordEquiv m) w) (coordEquiv m i) (coordEquiv m j)=etaBar w i j := by
  simp [finEtaBar,etaBar,fin_eta_values]

def finDelta {n : ℕ} (w : Weight (FinWord n)) (i j : Fin n) : ℝ :=
  if i=j then 1 else if i<j then finEtaBar w i j else 0

def finRowSum {n : ℕ} (w : Weight (FinWord n)) (i : Fin n) : ℝ :=
  ∑j,finDelta w i j

def finRows {n : ℕ} (w : Weight (FinWord n)) : Finset ℝ := by
  classical
  exact insert 1 (Finset.univ.image (finRowSum w))

def finMixNorm {n : ℕ} (w : Weight (FinWord n)) : ℝ :=
  (finRows w).max' (by simp [finRows])

theorem fin_delta_transport {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    finDelta (transport (wordEquiv m) w) (coordEquiv m i) (coordEquiv m j)=delta w i j := by
  simp only [finDelta,delta,(coordEquiv m).injective.eq_iff]
  change (if i=j then 1 else if num i<num j then _ else 0) = _
  rw [fin_eta_bar]

theorem fin_row_transport {m : ℕ} (w : Weight (BlockWord m)) (i : Coord m) :
    finRowSum (transport (wordEquiv m) w) (coordEquiv m i)=rowSum w i := by
  unfold finRowSum rowSum
  symm
  apply Fintype.sum_equiv (coordEquiv m)
  intro j
  exact (fin_delta_transport w i j).symm

theorem fin_rows_transport {m : ℕ} (w : Weight (BlockWord m)) :
    finRows (transport (wordEquiv m) w)=rows w := by
  classical
  ext t
  simp only [finRows,rows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (h|⟨i,hi⟩)
    · exact Or.inl h
    · obtain ⟨j,rfl⟩:=(coordEquiv m).surjective i
      exact Or.inr ⟨j,(fin_row_transport w j).symm.trans hi⟩
  · rintro (h|⟨i,hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨coordEquiv m i,(fin_row_transport w i).trans hi⟩

theorem fin_norm_transport {m : ℕ} (w : Weight (BlockWord m)) :
    finMixNorm (transport (wordEquiv m) w)=mixNorm w := by
  simp [finMixNorm,mixNorm,fin_rows_transport]

/-- At every positive length the dummy inserted row value 1 is already
a genuine row (the final one). Thus the definition is the source's max. -/
theorem fin_rows_exact {n : ℕ} (w : Weight (FinWord n)) (hn : 0<n) :
    finRows w=Finset.univ.image (finRowSum w) := by
  classical
  let i : Fin n:=⟨n-1,by omega⟩
  have H : finRowSum w i=1 := by
    unfold finRowSum
    rw [Finset.sum_eq_single i]
    · simp [finDelta]
    · intro j hj hji
      have hlt : ¬i<j := by
        have h := j.isLt
        change ¬n-1<j.val
        omega
      simp [finDelta,hji.symm,hlt]
    · simp
  unfold finRows
  apply Finset.insert_eq_of_mem
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,H⟩

def finProductMarginal {n : ℕ} (w : Weight (FinWord n)) (y : FinWord n) : ℝ :=
  ∏i : Fin n,pushWeight w (fun z=>z i) (y i)

theorem fin_marginal_transport {m : ℕ} (w : Weight (BlockWord m)) (i : Coord m) (b : Bool) :
    pushWeight (transport (wordEquiv m) w) (fun z=>z (coordEquiv m i)) b=
      pushWeight w (fun x=>bit x i) b :=
  push_equiv (wordEquiv m) (Equiv.refl Bool) w _ _ (fun x=>wordEquiv_bit x i) b

theorem fin_product_marginal_transport {m : ℕ} (w : Weight (BlockWord m)) :
    finProductMarginal (transport (wordEquiv m) w)=transport (wordEquiv m) (productMarginal w) := by
  funext y
  obtain ⟨x,rfl⟩ := (wordEquiv m).surjective y
  rw [transport_at]
  unfold finProductMarginal productMarginal
  symm
  apply Fintype.prod_equiv (coordEquiv m)
  intro i
  rw [wordEquiv_bit,fin_marginal_transport]

def finHamming {n : ℕ} (y z : FinWord n) : ℝ :=
  ∑i,if y i=z i then 0 else 1

theorem fin_hamming_transport {m : ℕ} (x y : BlockWord m) :
    finHamming (wordEquiv m x) (wordEquiv m y)=hamming x y :=
  (hamming_original x y).symm

abbrev finMu (m : ℕ) : Weight (FinWord (2*m)) := transport (wordEquiv m) (mu m)
abbrev finNu (m : ℕ) : Weight (FinWord (2*m)) := transport (wordEquiv m) (nu m)
abbrev finPhi {m : ℕ} (y : FinWord (2*m)) : ℝ := phi ((wordEquiv m).symm y)
abbrev finEvent (m : ℕ) : Set (FinWord (2*m)) := (wordEquiv m).symm ⁻¹' event m

theorem fin_mu_full (m : ℕ) : FullSupport (finMu m) := transport_full _ (mu_full m)
theorem fin_nu_full (m : ℕ) : FullSupport (finNu m) := transport_full _ (nu_full m)

theorem fin_marginals_fair (m : ℕ) (i : Fin (2*m)) (b : Bool) :
    pushWeight (finMu m) (fun y=>y i) b=1/2 := by
  obtain ⟨i',rfl⟩:=(coordEquiv m).surjective i
  rw [fin_marginal_transport]
  exact coord_marginal m (by norm_num) (by norm_num) i' b

theorem fin_nu_product (m : ℕ) : finProductMarginal (finMu m)=finNu m := by
  rw [fin_product_marginal_transport,nu_is_productMarginal]

theorem fin_norm (m : ℕ) (hm : 0<m) : finMixNorm (finMu m)=3/2 := by
  rw [fin_norm_transport,mixing_norm m hm]

theorem fin_phi_nonneg {m : ℕ} (y : FinWord (2*m)) : 0≤finPhi (m:=m) y := phi_nonneg _

theorem fin_phi_lip {m : ℕ} (y z : FinWord (2*m)) :
    |finPhi (m:=m) y-finPhi (m:=m) z|≤finHamming y z := by
  obtain ⟨y',rfl⟩ := (wordEquiv m).surjective y
  obtain ⟨z',rfl⟩ := (wordEquiv m).surjective z
  rw [fin_hamming_transport]
  simpa only [finPhi,Equiv.symm_apply_apply] using phi_lip y' z'

theorem fin_mu_expect (m : ℕ) : expect (finMu m) (finPhi (m:=m))=expect (mu m) phi :=
  transport_expect _ _ _

theorem fin_nu_expect (m : ℕ) : expect (finNu m) (finPhi (m:=m))=expect (nu m) phi :=
  transport_expect _ _ _

theorem fin_mu_mass (m : ℕ) : mass (finMu m) (finEvent m)=mass (mu m) (event m) :=
  transport_mass _ _ _

theorem fin_nu_mass (m : ℕ) : mass (finNu m) (finEvent m)=mass (nu m) (event m) :=
  transport_mass _ _ _

end
end Kontorovich
