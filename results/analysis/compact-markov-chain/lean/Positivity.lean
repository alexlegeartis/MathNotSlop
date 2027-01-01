import Bounds
namespace CompactChain
open scoped BigOperators
noncomputable section

lemma abs_noise_coef (i:Color) (l:ℕ) (u:Layer l) (x:Point l) :
  |amp l*wordSign i u*char u x|=amp l := by rw [abs_mul,abs_mul,abs_of_nonneg (amp_nonneg _),abs_wordSign,abs_char,mul_one,mul_one]

lemma root_noise_generic (B:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i j:Color) (s:Option Data)
    (h0:∀ u:Layer 0,dot (rootVec i) (B j 0 u)=(if group i=other j ∧ root i=u then sign (pol i) else 0))
    (hh:∀ l (u:Layer (l+1)),dot (rootVec i) (B j (l+1) u)=0) :
    dot (rootVec i) (noise B j s)=match s with
      | none=>0
      | some ⟨0,x⟩=>if active j 0 ∧ group i=other j then amp 0*wordSign j (root i)*char (root i) x*sign (pol i) else 0
      | some ⟨_+1,_⟩=>0 := by
  classical
  rcases s with _|⟨l,x⟩
  · simp [noise]
  cases l with
  | zero=>
    by_cases h:active j 0
    · simp [noise,h,dot_sum_right,dot_smul_right,h0]
      by_cases hg:group i=other j
      · simp only [hg,true_and,if_true]
        rw [Finset.sum_eq_single (root i)]
        · simp
        · intro u _ hu;simp [Ne.symm hu]
        · simp
      · simp [hg]
    · simp [noise,h]
  | succ l=>
    by_cases h:active j (l+1) <;> simp [noise,h,dot_sum_right,dot_smul_right,hh]
lemma root_noiseU (i j:Color) (s:Option Data) : dot (rootVec i) (noise U j s)=match s with
      | none=>0
      | some ⟨0,x⟩=>if active j 0 ∧ group i=other j then amp 0*wordSign j (root i)*char (root i) x*sign (pol i) else 0
      | some ⟨_+1,_⟩=>0 :=
    root_noise_generic U i j s (fun u=>(dot_root_layer0 i j u).1) (fun l u=>(dot_root_higher i j l u).1)
lemma root_noiseV (i j:Color) (s:Option Data) : dot (rootVec i) (noise V j s)=match s with
      | none=>0
      | some ⟨0,x⟩=>if active j 0 ∧ group i=other j then amp 0*wordSign j (root i)*char (root i) x*sign (pol i) else 0
      | some ⟨_+1,_⟩=>0 :=
    root_noise_generic V i j s (fun u=>(dot_root_layer0 i j u).2) (fun l u=>(dot_root_higher i j l u).2)
lemma root_noise_group_generic (B:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i j:Color) (s:Option Data)
    (h:∀ l u,dot (rootVec i) (B j l u)=0) : dot (rootVec i) (noise B j s)=0 := by
  rcases s with _|⟨l,x⟩
  · simp [noise]
  by_cases hi:active j l <;> simp [noise,hi,dot_sum_right,dot_smul_right,h]
lemma root_noiseU_samegroup (i j:Color) (s:Option Data) (h:group i=group j) : dot (rootVec i) (noise U j s)=0 := by
  apply root_noise_group_generic
  intro l u
  exact (dot_root_i i j l u (fun he=>group_ne_other j (h.symm.trans he))).1
lemma root_noiseV_samegroup (i j:Color) (s:Option Data) (h:group i=group j) : dot (rootVec i) (noise V j s)=0 := by
  apply root_noise_group_generic
  intro l u
  exact (dot_root_i i j l u (fun he=>group_ne_other j (h.symm.trans he))).2
lemma root_noiseU_bound (i j:Color) (s:Option Data) : |dot (rootVec i) (noise U j s)|≤amp 0 := by
  rw [root_noiseU];rcases s with _|⟨l,x⟩
  · simp [amp_nonneg]
  cases l with
  | zero=>
    change |(if active j 0 ∧ group i=other j then amp 0*wordSign j (root i)*char (root i) x*sign (pol i) else 0)| ≤ amp 0
    split <;> simp [abs_mul,abs_of_nonneg (amp_nonneg 0),abs_wordSign,abs_char,abs_sign,amp_nonneg]
  | succ l=>simp [amp_nonneg]
lemma root_noiseV_bound (i j:Color) (s:Option Data) : |dot (rootVec i) (noise V j s)|≤amp 0 := by
  rw [root_noiseV];rcases s with _|⟨l,x⟩
  · simp [amp_nonneg]
  cases l with
  | zero=>
    change |(if active j 0 ∧ group i=other j then amp 0*wordSign j (root i)*char (root i) x*sign (pol i) else 0)| ≤ amp 0
    split <;> simp [abs_mul,abs_of_nonneg (amp_nonneg 0),abs_wordSign,abs_char,abs_sign,amp_nonneg]
  | succ l=>simp [amp_nonneg]
lemma noise_group (i j:Color) (s t:Option Data) (h:group i≠group j) : dot (noise U i s) (noise V j t)=0 := by
  rcases s with _|⟨l,x⟩ <;> rcases t with _|⟨k,y⟩ <;> try solve | simp [noise]
  exact dot_noise_group i j l k x y h

lemma density_expand (i j:Color) (s t:Option Data) : p (i,s) (j,t)=
  1-dot (rootVec i) (rootVec j)+dot (rootVec i) (noise V j t)-dot (rootVec j) (noise U i s)+dot (noise U i s) (noise V j t) := by
  simp [p,density,F,G,dot_add_left,dot_add_right,dot_neg_right,dot_swap (noise U i s) (rootVec j)];ring
lemma p_same_color (i:Color) (s t:Option Data) : p (i,s) (i,t)=0 := by
  rw [density_expand,dot_root_same,root_noiseV_samegroup _ _ _ rfl,root_noiseU_samegroup _ _ _ rfl,noise_type_zero _ _ _ _ rfl ⟨rfl,rfl,rfl⟩];ring
lemma sign_ne (a b:Bit) (h:a≠b) : sign a*sign b= -1 := by
  have H : ∀ a:Bit,a=0∨a=1 := by decide +kernel
  rcases H a with rfl|rfl <;> rcases H b with rfl|rfl <;> simp_all
lemma root_le_one (i j:Color) : dot (rootVec i) (rootVec j)≤1 := by
  rw [dot_root_root];split
  · have h : |sign (pol i)*sign (pol j)|=1 := by rw [abs_mul,abs_sign,abs_sign,one_mul]
    exact (le_abs_self _).trans_eq h
  · norm_num
lemma root_nonpos (i j:Color) (ht:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
    dot (rootVec i) (rootVec j)≤0 := by
  rw [dot_root_root];split_ifs with h
  · have hpar : parity i=parity j := congrArg (fun z:RootParts=>z.1) (rootEquiv.injective h.2)
    have hbr : branch i=branch j := congrArg (fun z:RootParts=>z.2.1) (rootEquiv.injective h.2)
    have hp : pol i≠pol j := fun e=>ht ⟨hpar,hbr,e⟩
    rw [sign_ne _ _ hp];norm_num
  · rfl
lemma p_nonneg (s t:State) : 0≤p s t := by
  rcases s with ⟨i,s⟩;rcases t with ⟨j,t⟩
  rw [density_expand]
  by_cases hg:group i=group j
  · rw [root_noiseV_samegroup _ _ _ hg,root_noiseU_samegroup _ _ _ hg.symm]
    by_cases ht:parity i=parity j ∧ branch i=branch j ∧ pol i=pol j
    · rw [noise_type_zero _ _ _ _ hg ht];have := root_le_one i j;linarith
    · have h₁:=root_nonpos i j ht
      have h₂: -(3/64:ℝ)≤dot (noise U i s) (noise V j t) := (abs_le.mp (noise_bound i j s t)).1
      linarith
  · rw [dot_root_root,if_neg (fun h=>hg h.1),noise_group _ _ _ _ hg]
    have h₁ := (abs_le.mp (root_noiseV_bound i j t)).1
    have h₂ := (abs_le.mp (root_noiseU_bound j i s)).2
    linarith [amp0_small]
end
end CompactChain
