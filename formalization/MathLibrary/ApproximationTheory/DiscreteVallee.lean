import MathLibrary.ApproximationTheory.ValleePoussin
import Mathlib.Analysis.Fourier.ZMod

namespace MathLibrary.ApproximationTheory
open Set Filter MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Topology BigOperators ZMod
noncomputable section

variable {N : ℕ} [NeZero N]

def sampleAngle (j : ZMod N) : ℝ := 2*Real.pi*(j.val:ℝ)/N

def samplePoint (j : ZMod N) : JacksonInterval := vpCosPoint (sampleAngle j)

def sampleCircle (j : ZMod N) : VPCircle := (sampleAngle j : ℝ)

def sampleReal (f : VPContinuous) (j : ZMod N) : ℝ := f (samplePoint j)

def sampleComplex (g : C(VPCircle,ℂ)) (j : ZMod N) : ℂ := g (sampleCircle j)

def sampleEven (y : ZMod N → ℝ) : ZMod N → ℝ := fun j => (y j+y (-j))/2

omit [NeZero N] in
theorem sample_even_symmetry (y : ZMod N→ℝ) : Function.Even (sampleEven y) := by
  intro j
  simp only [sampleEven,neg_neg]
  ring

omit [NeZero N] in
/-- Math Workspace anchor: h-7e0fdbbc7f4f94f5
实际 ZMod N 网格角度和余弦节点、原函数采样及偶化观测；偶化不增加统一绝对噪声；实际 DFT 有限 Fejér 核卷积。 -/
theorem sample_even_error (y z : ZMod N→ℝ) (hz : Function.Even z) (ε : ℝ)
    (h : ∀ j, |y j-z j|≤ε) : ∀ j, |sampleEven y j-z j|≤ε := by
  intro j
  have ht := h (-j)
  rw [hz] at ht
  unfold sampleEven
  have he : (y j+y (-j))/2-z j=((y j-z j)+(y (-j)-z j))/2 := by ring
  rw [he,abs_div,show |(2:ℝ)|=2 by norm_num]
  apply (div_le_iff₀ (by norm_num)).mpr
  exact (abs_add_le _ _).trans (by linarith [h j,ht])

theorem sample_character (k : ℤ) (j : ZMod N) :
    fourier (T:=2*Real.pi) k (sampleCircle j)=ZMod.stdAddChar ((k:ZMod N)*j) := by
  rw [sampleCircle,vp_circle_mode]
  have h : (k:ZMod N)*j=((k*(j.val:ℤ):ℤ):ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h,ZMod.stdAddChar_coe]
  congr 1
  unfold sampleAngle
  push_cast
  ring

theorem sample_point_neg (j : ZMod N) : samplePoint (-j)=samplePoint j := by
  apply Subtype.ext
  change Real.cos (sampleAngle (-j))=Real.cos (sampleAngle j)
  have h (j : ZMod N) : (ZMod.stdAddChar j : ℂ).re=Real.cos (sampleAngle j) := by
    have hh := sample_character (1:ℤ) j
    rw [Int.cast_one,one_mul,sampleCircle,vp_circle_mode] at hh
    -- sample_character already has circle evaluation, use its angle form instead
    simpa [sampleCircle,vp_circle_mode,Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hh.symm
  rw [← h,← h]
  have hc : (ZMod.stdAddChar (-j):ℂ)=star (ZMod.stdAddChar j) := by
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply]
    rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
    rfl
  rw [hc]
  rfl

theorem sample_real_even (f : VPContinuous) : Function.Even (sampleReal (N:=N) f) :=
  fun j => congrArg f (sample_point_neg j)

omit [NeZero N] in
theorem sample_complex_real (f : VPContinuous) (j : ZMod N) :
    sampleComplex (vpCircleLift f) j=(sampleReal f j:ℂ) := by
  rw [sampleComplex,sampleCircle,vp_circle_lift_apply,vp_lift_apply]
  rfl

theorem sample_roots_sum (k : ℤ) :
    (∑ j : ZMod N, fourier (T:=2*Real.pi) k (sampleCircle j)) =
      if (N:ℤ)∣k then (N:ℂ) else 0 := by
  simp_rw [sample_character]
  have he : ((k:ZMod N)=0) ↔ (N:ℤ)∣k := ZMod.intCast_zmod_eq_zero_iff_dvd k N
  by_cases hk : (N:ℤ)∣k
  · rw [if_pos hk]
    simp [he.mpr hk,ZMod.card]
  · rw [if_neg hk]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (fun h => hk (he.mp h)))

def sampleDFT (y : ZMod N→ℂ) (k : ℤ) : ℂ :=
  (N:ℂ)⁻¹*ZMod.dft y (k:ZMod N)

theorem sample_dft_formula (y : ZMod N→ℂ) (k : ℤ) :
    sampleDFT y k=(N:ℂ)⁻¹*∑ j : ZMod N,
      fourier (T:=2*Real.pi) (-k) (sampleCircle j)*y j := by
  unfold sampleDFT
  rw [ZMod.dft_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sample_character,Int.cast_neg,neg_mul,mul_comm j,smul_eq_mul]

theorem sample_dft_add (y z : ZMod N→ℂ) (k : ℤ) :
    sampleDFT (y+z) k=sampleDFT y k+sampleDFT z k := by
  simp [sampleDFT,mul_add]

theorem sample_dft_smul (c : ℂ) (y : ZMod N→ℂ) (k : ℤ) :
    sampleDFT (c•y) k=c*sampleDFT y k := by
  simp [sampleDFT,smul_eq_mul]
  ring

theorem sample_dft_mode (l k : ℤ) :
    sampleDFT (sampleComplex (N:=N) (fourier (T:=2*Real.pi) l)) k =
      if (N:ℤ)∣(l-k) then 1 else 0 := by
  rw [sample_dft_formula]
  simp only [sampleComplex,← fourier_add]
  rw [show -k+l=l-k by ring,sample_roots_sum]
  split_ifs <;> simp [NeZero.ne (N:ℂ)]

theorem sample_dft_real_even (y : ZMod N→ℝ) (hy : Function.Even y) (k : ℤ) :
    sampleDFT (fun j => (y j:ℂ)) (-k)=sampleDFT (fun j => (y j:ℂ)) k := by
  unfold sampleDFT
  rw [Int.cast_neg]
  have h : Function.Even (fun j : ZMod N => (y j:ℂ)) := fun j => congrArg Complex.ofReal (hy j)
  rw [(ZMod.dft_even_iff.mpr h)]

theorem sample_dft_real_coeff (y : ZMod N→ℝ) (hy : Function.Even y) (k : ℤ) :
    sampleDFT (fun j => (y j:ℂ)) k = (sampleDFT (fun j => (y j:ℂ)) k).re := by
  have hc : star (sampleDFT (fun j => (y j:ℂ)) k)=sampleDFT (fun j => (y j:ℂ)) (-k) := by
    rw [sample_dft_formula,sample_dft_formula,neg_neg]
    change (starRingEnd ℂ) ((N:ℂ)⁻¹*∑ j : ZMod N,fourier (T:=2*Real.pi) (-k) (sampleCircle j)*(y j:ℂ))=_
    rw [map_mul,map_inv₀,map_natCast,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,Complex.conj_ofReal,fourier_neg]
    simp
  rw [sample_dft_real_even y hy] at hc
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im hc
    change -(sampleDFT (fun j => (y j:ℂ)) k).im = _ at hh
    simp
    linarith

def samplingBand (B : ℕ) : Finset ℤ := Finset.Icc (-(B:ℤ)) (B:ℤ)

def discreteFilter (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℂ) : C(VPCircle,ℂ) :=
  ∑ k ∈ samplingBand B, ((w k.natAbs:ℂ)*sampleDFT y k) • fourier k

theorem discrete_filter_add (B : ℕ) (w : ℕ→ℝ) (y z : ZMod N→ℂ) :
    discreteFilter B w (y+z)=discreteFilter B w y+discreteFilter B w z := by
  simp [discreteFilter,sample_dft_add,mul_add,add_smul,Finset.sum_add_distrib]

theorem discrete_filter_smul (B : ℕ) (w : ℕ→ℝ) (c : ℂ) (y : ZMod N→ℂ) :
    discreteFilter B w (c•y)=c • discreteFilter B w y := by
  simp only [discreteFilter,sample_dft_smul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

private theorem samplingBand_succ (B : ℕ) :
    samplingBand (B+1)=insert (-((B+1:ℕ):ℤ)) (insert ((B+1:ℕ):ℤ) (samplingBand B)) := by
  ext k
  simp only [samplingBand,Finset.mem_Icc,Finset.mem_insert,Nat.cast_succ]
  omega

private theorem samplingBand_not_neg (B : ℕ) :
    (-((B+1:ℕ):ℤ)) ∉ insert ((B+1:ℕ):ℤ) (samplingBand B) := by simp [samplingBand]; omega
private theorem samplingBand_not_pos (B : ℕ) :
    ((B+1:ℕ):ℤ) ∉ samplingBand B := by simp [samplingBand]

theorem sample_kernel_exponential (B : ℕ) (w : ℕ→ℝ) (u : ℝ) :
    (vpKernel B w u:ℂ)=∑ k ∈ samplingBand B,(w k.natAbs:ℂ)*fourier (T:=2*Real.pi) k (u:VPCircle) := by
  induction B with
  | zero => simp [samplingBand,vpKernel]
  | succ B ih =>
    rw [samplingBand_succ,Finset.sum_insert (samplingBand_not_neg B),Finset.sum_insert (samplingBand_not_pos B)]
    have he : vpKernel (B+1) w u=vpKernel B w u+2*w (B+1)*Real.cos ((B+1:ℝ)*u) := by
      unfold vpKernel
      rw [Finset.sum_range_succ]
      ring
    rw [he,Complex.ofReal_add,← ih]
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    simp_rw [vp_circle_mode]
    have hp := vp_exp_pair (((B:ℝ)+1)*u)
    push_cast at hp ⊢
    have hneg : -(↑B+1:ℂ)*(u:ℂ)=-((↑B+1)*(u:ℂ)) := by ring
    rw [hneg]
    rw [← add_assoc,← mul_add,add_comm (Complex.exp (-((↑B+1)*(u:ℂ))*Complex.I)),hp]
    ring

theorem discrete_filter_convolution (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℂ) (t : ℝ) :
    discreteFilter B w y (t:VPCircle)=
      (N:ℂ)⁻¹*∑ j : ZMod N,(vpKernel B w (t-sampleAngle j):ℂ)*y j := by
  unfold discreteFilter
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,sample_dft_formula]
  simp_rw [sample_kernel_exponential,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sampleCircle,vp_circle_mode]
  have h1 : (↑(-k:ℤ):ℝ) = -(k:ℝ) := Int.cast_neg _
  rw [h1]
  have he : (((k:ℝ)*(t-sampleAngle j):ℝ):ℂ)*Complex.I =
      (((-(k:ℝ))*sampleAngle j:ℝ):ℂ)*Complex.I+(((k:ℝ)*t:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_add]
  ring

def samplePolynomial (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℝ) : ℝ[X] :=
  Polynomial.C (w 0*(sampleDFT (fun j => (y j:ℂ)) 0).re)+
    ∑ j ∈ Finset.range B, Polynomial.C (2*w (j+1)*(sampleDFT (fun i => (y i:ℂ)) (j+1:ℤ)).re)*T ℝ (j+1:ℤ)

def sampleFilter (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℝ) : VPContinuous :=
  (samplePolynomial B w y).toContinuousMapOn (Icc (-1:ℝ) 1)

theorem sample_poly_degree (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℝ) :
    (samplePolynomial B w y).natDegree≤B := by
  unfold samplePolynomial
  apply (natDegree_add_le_of_le (m:=B) (n:=B) ?_ ?_).trans (max_self _).le
  · exact (natDegree_C _).le.trans (Nat.zero_le _)
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_T,show ((j:ℤ)+1).natAbs=j+1 by omega]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)

theorem sample_filter_sum (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℝ) :
    sampleFilter B w y =
      (w 0*(sampleDFT (fun j => (y j:ℂ)) 0).re) • vpCheb 0+
      ∑ j ∈ Finset.range B,(2*w (j+1)*(sampleDFT (fun i => (y i:ℂ)) (j+1:ℤ)).re) • vpCheb (j+1) := by
  ext x
  change (samplePolynomial B w y).eval (x:ℝ)=_
  simp [samplePolynomial,ContinuousMap.sum_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    vpCheb,smul_eq_mul,T_zero]
  rw [Polynomial.eval_finset_sum]
  simp

theorem sample_filter_complex (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℝ) (hy : Function.Even y) (t : ℝ) :
    (jacksonLift (sampleFilter B w y) t:ℂ) =
      discreteFilter B w (fun j => (y j:ℂ)) (t:VPCircle) := by
  induction B with
  | zero =>
    simp [sampleFilter,samplePolynomial,vp_lift_apply,discreteFilter,samplingBand]
    rw [← sample_dft_real_coeff y hy 0]
    simp
  | succ B ih =>
    have he : jacksonLift (sampleFilter (B+1) w y) t =
        jacksonLift (sampleFilter B w y) t+
        2*w (B+1)*(sampleDFT (fun i => (y i:ℂ)) (B+1:ℤ)).re*Real.cos ((B+1:ℝ)*t) := by
      rw [sample_filter_sum,sample_filter_sum,Finset.sum_range_succ]
      simp only [vp_lift_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
      have hz : vpCheb (B+1) (vpCosPoint t)=Real.cos ((B+1:ℝ)*t) := by
        simpa only [vp_lift_apply,Nat.cast_add,Nat.cast_one] using vp_cheb_cos (B+1) t
      rw [hz]
      ring
    rw [he,Complex.ofReal_add,ih]
    unfold discreteFilter
    rw [samplingBand_succ,Finset.sum_insert (samplingBand_not_neg B),Finset.sum_insert (samplingBand_not_pos B)]
    simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Int.natAbs_neg,Int.natAbs_natCast,sample_dft_real_even y hy]
    rw [← add_assoc,← mul_add]
    push_cast
    rw [← sample_dft_real_coeff y hy]
    simp_rw [vp_circle_mode]
    have hp := vp_exp_pair (((B:ℝ)+1)*t)
    push_cast at hp ⊢
    rw [show -(↑B+1:ℂ)*(t:ℂ)=-((↑B+1)*(t:ℂ)) by ring]
    rw [add_comm (Complex.exp (-((↑B+1)*(t:ℂ))*Complex.I)),hp]
    ring

theorem sample_band_mem (B : ℕ) (k : ℤ) : k∈samplingBand B ↔ k.natAbs≤B := by
  simp only [samplingBand,Finset.mem_Icc]
  omega

omit [NeZero N] in
theorem sample_no_alias (B : ℕ) (l k : ℤ) (hN : l.natAbs+B<N)
    (hk : k∈samplingBand B) (hdvd : (N:ℤ)∣(l-k)) : l=k := by
  have hk' := (sample_band_mem B k).mp hk
  have h : (l-k).natAbs < (N:ℤ).natAbs := by omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd h)

theorem discrete_filter_mode (B : ℕ) (w : ℕ→ℝ) (l : ℤ) (hl : l.natAbs≤B)
    (hN : l.natAbs+B<N) :
    discreteFilter B w (sampleComplex (N:=N) (fourier l))= (w l.natAbs:ℂ) • fourier l := by
  unfold discreteFilter
  simp_rw [sample_dft_mode]
  have he (k : ℤ) (hk : k∈samplingBand B) :
      ((w k.natAbs:ℂ)*(if (N:ℤ)∣(l-k) then 1 else 0)) • fourier (T:=2*Real.pi) k =
        if k=l then (w l.natAbs:ℂ) • fourier (T:=2*Real.pi) l else 0 := by
    by_cases h : k=l
    · subst k
      simp
    · have hh : ¬(N:ℤ)∣(l-k) := fun hd => h (sample_no_alias B l k hN hk hd).symm
      simp [h,hh]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq',if_pos ((sample_band_mem B l).mpr hl)]

def discreteFejer (m : ℕ) (y : ZMod N→ℂ) : C(VPCircle,ℂ) :=
  discreteFilter (m-1) (fejerWeight m) y

def discreteVallee (n m : ℕ) (y : ZMod N→ℂ) : C(VPCircle,ℂ) :=
  discreteFilter (m-1) (valleeWeight n m) y

def sampleFejer (m : ℕ) (y : ZMod N→ℝ) : VPContinuous :=
  sampleFilter (m-1) (fejerWeight m) y

def sampleVallee (n m : ℕ) (y : ZMod N→ℝ) : VPContinuous :=
  sampleFilter (m-1) (valleeWeight n m) y

theorem discrete_fejer_convolution (m : ℕ) (hm : 0<m) (y : ZMod N→ℂ) (t : ℝ) :
    discreteFejer m y (t:VPCircle)=(N:ℂ)⁻¹*∑ j : ZMod N,(fejerKernel m (t-sampleAngle j):ℂ)*y j := by
  simp_rw [discreteFejer,discrete_filter_convolution,fejer_kernel_eq m hm]

/-- Math Workspace anchor: h-368d3ee5bfebc3c7
任意 N≥m≥1 的单位根平均、离散 Fejér 非负归一质量及数据一致模收缩；实偶数据为实际次数≤m−1 的多项式。 -/
theorem discrete_fejer_mass (m : ℕ) (hm : 0<m) (hN : m≤N) (t : ℝ) :
    (1/(N:ℝ))*∑ j : ZMod N,fejerKernel m (t-sampleAngle j)=1 := by
  have he := discrete_filter_mode (N:=N) (m-1) (fejerWeight m) 0 (by simp) (by simp; omega)
  have h1 : sampleComplex (N:=N) (fourier 0)=fun _ => (1:ℂ) := by ext j; simp [sampleComplex]
  rw [h1] at he
  have h2 := congrArg (fun g : C(VPCircle,ℂ) => g (t:VPCircle)) he
  change discreteFejer m (fun _ => (1:ℂ)) (t:VPCircle)=_ at h2
  rw [discrete_fejer_convolution m hm] at h2
  simp [fejerWeight] at h2
  have h3 : ((1/(N:ℝ)*∑ j : ZMod N,fejerKernel m (t-sampleAngle j):ℝ):ℂ)=1 := by
    push_cast
    simpa [one_div] using h2
  exact_mod_cast h3

theorem discrete_fejer_bound (m : ℕ) (hm : 0<m) (hN : m≤N)
    (y : ZMod N→ℂ) (M : ℝ) (hy : ∀ j, ‖y j‖≤M) (t : ℝ) :
    ‖discreteFejer m y (t:VPCircle)‖≤M := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast (NeZero.pos N)
  rw [discrete_fejer_convolution m hm,norm_mul,norm_inv,Complex.norm_natCast]
  have hh := norm_sum_le (Finset.univ : Finset (ZMod N)) (fun j => (fejerKernel m (t-sampleAngle j):ℂ)*y j)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fejer_kernel_nonneg _ _)] at hh
  calc
    _ ≤ (N:ℝ)⁻¹*∑ j : ZMod N,fejerKernel m (t-sampleAngle j)*‖y j‖ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (N:ℝ)⁻¹*∑ j : ZMod N,fejerKernel m (t-sampleAngle j)*M := by
      gcongr
      · exact fejer_kernel_nonneg _ _
      · exact hy _
    _ = _ := by
      rw [← Finset.sum_mul,← mul_assoc,← one_div,discrete_fejer_mass m hm hN t,one_mul]

theorem sample_fejer_bound (m : ℕ) (hm : 0<m) (hN : m≤N)
    (y : ZMod N→ℝ) (hy : Function.Even y) (M : ℝ) (hM : 0≤M) (hb : ∀ j, |y j|≤M) :
    ‖sampleFejer m y‖ ≤ M := by
  apply (vp_norm_lift_iff _ _ hM).mpr
  intro t
  have hh := discrete_fejer_bound m hm hN (fun j => (y j:ℂ)) M (fun j => by simpa [Real.norm_eq_abs] using hb j) t
  change ‖discreteFilter (m-1) (fejerWeight m) (fun j => (y j:ℂ)) (t:VPCircle)‖≤M at hh
  rw [← sample_filter_complex _ _ y hy t] at hh
  simpa [Real.norm_eq_abs,sampleFejer] using hh

theorem discrete_filter_extend (B D : ℕ) (w : ℕ→ℝ) (hBD : B≤D)
    (hw : ∀ k, B<k → k≤D → w k=0) (y : ZMod N→ℂ) :
    discreteFilter B w y=discreteFilter D w y := by
  unfold discreteFilter
  apply Finset.sum_subset
  · intro k hk
    exact (sample_band_mem _ _).mpr ((sample_band_mem _ _).mp hk |>.trans hBD)
  · intro k hk hn
    have hh : w k.natAbs=0 := hw _ (lt_of_not_ge (fun h => hn ((sample_band_mem _ _).mpr h))) ((sample_band_mem _ _).mp hk)
    simp [hh]

theorem discrete_vallee_combination (n m : ℕ) (hn : 0<n) (hm : n<m) (y : ZMod N→ℂ) :
    discreteVallee n m y = (1/((m:ℂ)-n)) • ((m:ℂ) • discreteFejer m y-(n:ℂ) • discreteFejer n y) := by
  have he : discreteFejer n y=discreteFilter (m-1) (fejerWeight n) y :=
    discrete_filter_extend _ _ _ (by omega) (fun _ h _ => fejer_weight_outside n _ hn (by omega)) y
  rw [he,discreteVallee,discreteFejer]
  simp only [discreteFilter,smul_sub,Finset.smul_sum,smul_smul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sub_smul]
  congr 1
  unfold valleeWeight
  push_cast
  ring

theorem discrete_vallee_bound (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m≤N)
    (y : ZMod N→ℂ) (M : ℝ) (_hM : 0≤M) (hy : ∀ j, ‖y j‖≤M) (t : ℝ) :
    ‖discreteVallee n m y (t:VPCircle)‖≤((m:ℝ)+n)/((m:ℝ)-n)*M := by
  have hmn : 0<(m:ℝ)-n := sub_pos.mpr (by exact_mod_cast hm)
  rw [discrete_vallee_combination n m hn hm]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,norm_mul,norm_div,norm_one]
  rw [show ‖(m:ℂ)-(n:ℂ)‖=(m:ℝ)-n by rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmn]]
  have hh := norm_sub_le ((m:ℂ)*discreteFejer m y (t:VPCircle)) ((n:ℂ)*discreteFejer n y (t:VPCircle))
  simp only [norm_mul,Complex.norm_natCast] at hh
  have hle := add_le_add (mul_le_mul_of_nonneg_left (discrete_fejer_bound m (by omega) hN y M hy t) (by positivity : 0≤(m:ℝ)))
    (mul_le_mul_of_nonneg_left (discrete_fejer_bound n hn (by omega) y M hy t) (by positivity : 0≤(n:ℝ)))
  calc
    _ ≤ (1/((m:ℝ)-n))*((m:ℝ)*M+n*M) :=
      mul_le_mul_of_nonneg_left (hh.trans hle) (by positivity)
    _ = _ := by ring

theorem sample_vallee_bound (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m≤N)
    (y : ZMod N→ℝ) (hy : Function.Even y) (M : ℝ) (hM : 0≤M) (hb : ∀ j, |y j|≤M) :
    ‖sampleVallee n m y‖ ≤ ((m:ℝ)+n)/((m:ℝ)-n)*M := by
  have hmn : 0<(m:ℝ)-n := sub_pos.mpr (by exact_mod_cast hm)
  apply (vp_norm_lift_iff _ _ (by positivity)).mpr
  intro t
  have hh := discrete_vallee_bound n m hn hm hN (fun j => (y j:ℂ)) M hM (fun j => by simpa [Real.norm_eq_abs] using hb j) t
  change ‖discreteFilter (m-1) (valleeWeight n m) (fun j => (y j:ℂ)) (t:VPCircle)‖≤_ at hh
  rw [← sample_filter_complex _ _ y hy t] at hh
  simpa [Real.norm_eq_abs,sampleVallee] using hh

theorem sample_filter_add (B : ℕ) (w : ℕ→ℝ) (y z : ZMod N→ℝ) :
    sampleFilter B w (y+z)=sampleFilter B w y+sampleFilter B w z := by
  simp_rw [sample_filter_sum]
  have h : (fun j => ((y+z) j:ℂ))=(fun j => (y j:ℂ))+(fun j => (z j:ℂ)) := by ext j; simp
  simp_rw [h,sample_dft_add,Complex.add_re,mul_add,add_smul,Finset.sum_add_distrib]
  abel

theorem sample_filter_smul (B : ℕ) (w : ℕ→ℝ) (r : ℝ) (y : ZMod N→ℝ) :
    sampleFilter B w (r•y)=r•sampleFilter B w y := by
  simp_rw [sample_filter_sum]
  have h : (fun j => ((r•y) j:ℂ))=(r:ℂ) • (fun j => (y j:ℂ)) := by ext j; simp
  simp_rw [h,sample_dft_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    smul_add,Finset.smul_sum,smul_smul]
  congr 1
  · congr 1; ring
  · apply Finset.sum_congr rfl
    intro j _
    congr 1; ring

theorem sample_filter_zero (B : ℕ) (w : ℕ→ℝ) : sampleFilter (N:=N) B w 0=0 := by
  have h := sample_filter_smul (N:=N) B w 0 (0:ZMod N→ℝ)
  simpa using h

theorem sample_filter_sub (B : ℕ) (w : ℕ→ℝ) (y z : ZMod N→ℝ) :
    sampleFilter B w (y-z)=sampleFilter B w y-sampleFilter B w z := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ z,sample_filter_add,sample_filter_smul,neg_one_smul]
  abel

omit [NeZero N] in
theorem sample_cheb_modes (l : ℕ) :
    (fun j : ZMod N => (sampleReal (vpCheb l) j:ℂ)) =
      (1/2:ℂ) • (sampleComplex (fourier (l:ℤ))+sampleComplex (fourier (-(l:ℤ)))) := by
  ext j
  change (jacksonLift (vpCheb l) (sampleAngle j):ℂ) = _
  rw [vp_cheb_cos]
  simp only [Pi.smul_apply,Pi.add_apply,sampleComplex,sampleCircle,smul_eq_mul]
  simp_rw [vp_circle_mode]
  have hh := vp_exp_pair ((l:ℝ)*sampleAngle j)
  push_cast at hh ⊢
  rw [show -(l:ℂ)*(sampleAngle j:ℂ)=-((l:ℂ)*(sampleAngle j:ℂ)) by ring,hh]
  ring

theorem sample_vallee_cheb (n m l : ℕ) (hn : 0<n) (hm : n<m) (hN : m+n≤N) (hl : l≤n) :
    sampleVallee n m (sampleReal (N:=N) (vpCheb l))=vpCheb l := by
  ext x
  obtain ⟨t,rfl⟩ := vp_cos_surjective x
  apply_fun (fun z : ℝ => (z:ℂ)) using Complex.ofReal_injective
  change (jacksonLift (sampleVallee n m (sampleReal (vpCheb l))) t:ℂ)=(jacksonLift (vpCheb l) t:ℂ)
  rw [sampleVallee,sample_filter_complex _ _ _ (sample_real_even _),sample_cheb_modes,discrete_filter_smul,discrete_filter_add]
  have hl' : (l:ℤ).natAbs≤m-1 := by simp; omega
  have hl'' : (-(l:ℤ)).natAbs≤m-1 := by simp; omega
  have hN' : (l:ℤ).natAbs+(m-1)<N := by simp; omega
  have hN'' : (-(l:ℤ)).natAbs+(m-1)<N := by simp; omega
  rw [discrete_filter_mode _ _ _ hl' hN',discrete_filter_mode _ _ _ hl'' hN'',vp_cheb_cos]
  simp only [Int.natAbs_natCast,Int.natAbs_neg,vallee_weight_formula n m l hn hm,if_pos hl,
    Complex.ofReal_one,one_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  simp_rw [vp_circle_mode]
  have hh := vp_exp_pair ((l:ℝ)*t)
  push_cast at hh ⊢
  rw [show -(l:ℂ)*(t:ℂ)=-((l:ℂ)*(t:ℂ)) by ring,hh]
  ring

theorem sample_vallee_reproduce (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m+n≤N)
    (f : VPContinuous) (hf : f∈poly_space (-1) 1 n) :
    sampleVallee n m (sampleReal (N:=N) f)=f := by
  have hm' : f∈Submodule.span ℝ ((fun i : ℕ => vpCheb i) '' Iio (n+1)) := by rwa [vp_cheb_span]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm'
  · rintro _ ⟨j,hj,rfl⟩
    exact sample_vallee_cheb n m j hn hm hN (Nat.lt_succ_iff.mp hj)
  · change sampleFilter (m-1) (valleeWeight n m) 0=0
    exact sample_filter_zero _ _
  · intro f g _ _ hf hg
    have he : sampleReal (N:=N) (f+g)=sampleReal f+sampleReal g := by ext j; rfl
    rw [he,sampleVallee,sample_filter_add]
    exact congrArg₂ (·+·) hf hg
  · intro r f _ hf
    have he : sampleReal (N:=N) (r•f)=r•sampleReal f := by ext j; rfl
    rw [he,sampleVallee,sample_filter_smul]
    exact congrArg (r•·) hf

/-- Math Workspace anchor: h-ced9d18295c5573d
真实 de la Vallée Poussin 离散滤波组合及 Fourier 乘数、N≥m+n 再现全部次数至 n、统一噪声误差≤2m/(m−n)E_n+(m+n)/(m−n)ε；m=2n 时4E_n+3ε。 -/
theorem sample_vallee_error (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m+n≤N)
    (f : VPContinuous) (y : ZMod N→ℝ) (hy : Function.Even y) (ε : ℝ) (hε : 0≤ε)
    (hnoise : ∀ j, |y j-sampleReal f j|≤ε) :
    ‖sampleVallee n m y-f‖≤(2*(m:ℝ))/((m:ℝ)-n)*best_error (-1) 1 n f+
      ((m:ℝ)+n)/((m:ℝ)-n)*ε := by
  obtain ⟨p,hp,he,_⟩ := best_polynomial (-1) 1 n f
  let g := p.toContinuousMapOn (Icc (-1:ℝ) 1)
  let z : ZMod N→ℝ := y-sampleReal g
  have hz : Function.Even z := fun j => by
    change y (-j)-sampleReal g (-j)=y j-sampleReal g j
    rw [hy,sample_real_even]
  have hr : sampleVallee n m (sampleReal (N:=N) g)=g := sample_vallee_reproduce n m hn hm hN g (mem_poly_space.mpr ⟨p,hp,rfl⟩)
  have hzbound (j : ZMod N) : |z j|≤‖f-g‖+ε := by
    change |y j-sampleReal g j|≤_
    have hh : y j-sampleReal g j=(f-g) (samplePoint j)+(y j-sampleReal f j) := by
      simp [sampleReal,ContinuousMap.sub_apply]
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using (f-g).norm_coe_le_norm (samplePoint j)) (hnoise j))
  have hS : sampleVallee n m y-f=sampleVallee n m z+(g-f) := by
    have hlin : sampleVallee n m z=sampleVallee n m y-sampleVallee n m (sampleReal g) :=
      sample_filter_sub _ _ _ _
    rw [hlin,hr]
    abel
  have hmn : (m:ℝ)-n≠0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  rw [hS]
  calc
    _ ≤ ‖sampleVallee n m z‖+‖g-f‖ := norm_add_le _ _
    _ ≤ ((m:ℝ)+n)/((m:ℝ)-n)*(‖f-g‖+ε)+‖f-g‖ := by
      rw [norm_sub_rev]
      exact add_le_add_left (sample_vallee_bound n m hn hm (by omega) z hz _ (by positivity) hzbound) _
    _ = _ := by
      change _ * (‖f-p.toContinuousMapOn _‖+ε)+‖f-p.toContinuousMapOn _‖=_
      rw [he]
      field_simp
      ring

theorem sample_vallee_doubled (n : ℕ) (hn : 0<n) (hN : 3*n≤N)
    (f : VPContinuous) (y : ZMod N→ℝ) (hy : Function.Even y) (ε : ℝ) (hε : 0≤ε)
    (h : ∀ j, |y j-sampleReal f j|≤ε) :
    ‖sampleVallee n (2*n) y-f‖≤4*best_error (-1) 1 n f+3*ε := by
  have hh := sample_vallee_error n (2*n) hn (by omega) (by omega) f y hy ε hε h
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  push_cast at hh
  have h3 : ((2:ℝ)*n+n)/(2*n-n)=3 := by field_simp; ring
  have h4 : 2*(2*(n:ℝ))/(2*n-n)=4 := by field_simp; ring
  rwa [h3,h4] at hh

def sampleDFTLinear (k : ℤ) : C(VPCircle,ℂ) →L[ℂ] ℂ :=
  (N:ℂ)⁻¹ • ∑ j : ZMod N, fourier (T:=2*Real.pi) (-k) (sampleCircle j) •
    ContinuousMap.evalCLM ℂ (sampleCircle j)

theorem sample_dft_linear_apply (k : ℤ) (g : C(VPCircle,ℂ)) :
    sampleDFTLinear (N:=N) k g=sampleDFT (sampleComplex (N:=N) g) k := by
  rw [sample_dft_formula]
  simp [sampleDFTLinear,sampleComplex,smul_eq_mul]

theorem sample_alias_tsum (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) (k : ℤ) :
    sampleDFT (sampleComplex (N:=N) g) k =
      ∑' l : ℤ, if (N:ℤ)∣(l-k) then fourierCoeff g l else 0 := by
  have h := (sampleDFTLinear (N:=N) k).hasSum (hasSum_fourier_series_of_summable hs)
  rw [sample_dft_linear_apply] at h
  have he (l : ℤ) : sampleDFTLinear (N:=N) k
      (fourierCoeff g l • fourier (T:=2*Real.pi) l) =
      (if (N:ℤ)∣(l-k) then fourierCoeff g l else 0) := by
    rw [map_smul,sample_dft_linear_apply]
    change fourierCoeff g l * sampleDFT (sampleComplex (N:=N) (fourier (T:=2*Real.pi) l)) k=_
    rw [sample_dft_mode]
    split <;> simp
  simpa only [he] using h.tsum_eq.symm

def sampleAliasEquiv (k : ℤ) : ℤ ≃ {l : ℤ // (N:ℤ)∣(l-k)} := by
  apply Equiv.ofBijective (fun j => ⟨k+j*(N:ℤ),⟨j,by ring⟩⟩)
  constructor
  · intro a b hab
    have h := congrArg Subtype.val hab
    change k+a*(N:ℤ)=k+b*(N:ℤ) at h
    have hh : a*(N:ℤ)=b*(N:ℤ) := by omega
    exact mul_right_cancel₀ (by exact_mod_cast (NeZero.ne N)) hh
  · intro l
    obtain ⟨a,ha⟩ := l.property
    refine ⟨a,Subtype.ext ?_⟩
    change k+a*(N:ℤ)=l.val
    rw [mul_comm a]
    omega

theorem sample_alias_series (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) (k : ℤ) :
    sampleDFT (sampleComplex (N:=N) g) k =
      ∑' l : ℤ, fourierCoeff g (k+l*(N:ℤ)) := by
  rw [sample_alias_tsum g hs k]
  change _ = ∑' l : ℤ, fourierCoeff g ((sampleAliasEquiv (N:=N) k l).val)
  rw [(sampleAliasEquiv (N:=N) k).tsum_eq (fun l => fourierCoeff g l.val)]
  let S : Set ℤ := {l | (N:ℤ)∣(l-k)}
  change _ = ∑' l : S, fourierCoeff g l.val
  rw [tsum_subtype S (fourierCoeff g)]
  congr 1
  funext l
  simp [Set.indicator,S]

def aliasTerm (g : C(VPCircle,ℂ)) (k l : ℤ) : ℂ :=
  if l≠k ∧ (N:ℤ)∣(l-k) then fourierCoeff g l else 0

def aliasMagnitude (g : C(VPCircle,ℂ)) (k l : ℤ) : ℝ :=
  if l≠k ∧ (N:ℤ)∣(l-k) then ‖fourierCoeff g l‖ else 0

omit [NeZero N] in
theorem alias_term_norm (g : C(VPCircle,ℂ)) (k l : ℤ) :
    ‖aliasTerm (N:=N) g k l‖=aliasMagnitude (N:=N) g k l := by
  unfold aliasTerm aliasMagnitude
  split <;> simp

omit [NeZero N] in
theorem alias_magnitude_summable (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) (k : ℤ) :
    Summable (aliasMagnitude (N:=N) g k) := by
  apply hs.norm.of_nonneg_of_le
  · intro l
    unfold aliasMagnitude
    split <;> positivity
  · intro l
    unfold aliasMagnitude
    split <;> simp

theorem sample_alias_error (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) (k : ℤ) :
    ‖sampleDFT (sampleComplex (N:=N) g) k-fourierCoeff g k‖ ≤
      ∑' l : ℤ, aliasMagnitude (N:=N) g k l := by
  have ha := alias_magnitude_summable (N:=N) g hs k
  have hnorm : Summable (fun l => ‖aliasTerm (N:=N) g k l‖) := ha.congr (fun l => (alias_term_norm (N:=N) g k l).symm)
  have ht : Summable (aliasTerm (N:=N) g k) := ha.of_norm_bounded
    (fun l => (alias_term_norm (N:=N) g k l).le)
  have hsingle : Summable (fun l : ℤ => if l=k then fourierCoeff g l else 0) :=
    hs.norm.of_norm_bounded (fun l => by split <;> simp)
  have he (l : ℤ) : (if (N:ℤ)∣(l-k) then fourierCoeff g l else 0) =
      aliasTerm (N:=N) g k l+(if l=k then fourierCoeff g l else 0) := by
    by_cases hl : l=k
    · subst l
      simp [aliasTerm]
    · simp [aliasTerm,hl]
  rw [sample_alias_tsum g hs k]
  simp_rw [he]
  rw [ht.tsum_add hsingle,tsum_ite_eq,add_sub_cancel_right]
  simpa only [alias_term_norm (N:=N)] using norm_tsum_le_tsum_norm hnorm

def continuousFilter (B : ℕ) (w : ℕ→ℝ) (g : C(VPCircle,ℂ)) : C(VPCircle,ℂ) :=
  ∑ k ∈ samplingBand B, ((w k.natAbs:ℂ)*fourierCoeff g k) • fourier k

theorem sample_continuous_comparison (B : ℕ) (w : ℕ→ℝ) (hw : ∀ k, 0≤w k ∧ w k≤1)
    (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) :
    ‖discreteFilter B w (sampleComplex (N:=N) g)-continuousFilter B w g‖ ≤
      ∑ k ∈ samplingBand B, ∑' l : ℤ, aliasMagnitude (N:=N) g k l := by
  unfold discreteFilter continuousFilter
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul,← mul_sub]
  calc
    _ ≤ ∑ k ∈ samplingBand B, ‖((w k.natAbs:ℂ)*(sampleDFT (sampleComplex (N:=N) g) k-fourierCoeff g k)) •
      fourier (T:=2*Real.pi) k‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,fourier_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _).2).trans (sample_alias_error g hs k)

def aliasOutput (B : ℕ) (l : ℤ) : Finset ℤ :=
  (samplingBand B).filter (fun k => l≠k ∧ (N:ℤ)∣(l-k))

omit [NeZero N] in
theorem alias_output_tail (B : ℕ) (l k : ℤ) (hk : k∈aliasOutput (N:=N) B l) :
    N-B≤l.natAbs := by
  have h := Finset.mem_filter.mp hk
  have hkd : k.natAbs≤B := (sample_band_mem B k).mp h.1
  have hh := Int.natAbs_le_of_dvd_ne_zero h.2.2 (sub_ne_zero.mpr h.2.1)
  omega

omit [NeZero N] in
theorem alias_output_card_one (B : ℕ) (l : ℤ) (hN : 2*B<N) :
    (aliasOutput (N:=N) B l).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have haa := Finset.mem_filter.mp ha
  have hbb := Finset.mem_filter.mp hb
  have hab : (N:ℤ)∣(a-b) := by
    convert dvd_sub hbb.2.2 haa.2.2 using 1; ring
  have ha' := (sample_band_mem B a).mp haa.1
  have hb' := (sample_band_mem B b).mp hbb.1
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hab (by omega)

omit [NeZero N] in
theorem alias_output_card_two (B : ℕ) (l : ℤ) (hN : B<N) :
    (aliasOutput (N:=N) B l).card≤2 := by
  let S := aliasOutput (N:=N) B l
  by_cases he : S.Nonempty
  · let a := S.min' he
    have ha : a∈S := S.min'_mem he
    have haa := Finset.mem_filter.mp ha
    have ha' := (sample_band_mem B a).mp haa.1
    have hh : S⊆{a,a+(N:ℤ)} := by
      intro b hb
      have hbb := Finset.mem_filter.mp hb
      have hb' := (sample_band_mem B b).mp hbb.1
      have hl : a≤b := S.min'_le b hb
      have hab : (N:ℤ)∣(b-a) := by
        convert dvd_sub haa.2.2 hbb.2.2 using 1; ring
      by_cases hba : b=a
      · simp [hba]
      · have hn : (N:ℤ)≤b-a := by
          have h := Int.natAbs_le_of_dvd_ne_zero hab (sub_ne_zero.mpr hba)
          omega
        have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt
          (m:=b-a-(N:ℤ)) (n:=(N:ℤ)) (by omega) (by omega) (dvd_sub hab (dvd_refl _))
        simp [show b=a+(N:ℤ) by omega]
    exact (Finset.card_le_card hh).trans Finset.card_le_two
  · have h : S=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change S.card≤2
    rw [h]
    simp

def samplingTail (B : ℕ) (g : C(VPCircle,ℂ)) (l : ℤ) : ℝ :=
  if N-B≤l.natAbs then ‖fourierCoeff g l‖ else 0

omit [NeZero N] in
theorem alias_sum_magnitude (B : ℕ) (g : C(VPCircle,ℂ)) (l : ℤ) :
    (∑ k ∈ samplingBand B, aliasMagnitude (N:=N) g k l) =
      ((aliasOutput (N:=N) B l).card:ℝ)*‖fourierCoeff g l‖ := by
  unfold aliasMagnitude aliasOutput
  rw [← Finset.sum_filter]
  simp

omit [NeZero N] in
theorem sample_tail_summable (B : ℕ) (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) :
    Summable (samplingTail (N:=N) B g) :=
  hs.norm.of_nonneg_of_le (fun l => by unfold samplingTail; split <;> positivity)
    (fun l => by unfold samplingTail; split <;> simp)

theorem sample_tail_bound (B : ℕ) (w : ℕ→ℝ) (hw : ∀ k, 0≤w k ∧ w k≤1)
    (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) (hN : B<N) :
    ‖discreteFilter B w (sampleComplex (N:=N) g)-continuousFilter B w g‖ ≤
      (if 2*B<N then 1 else 2)*(∑' l : ℤ, samplingTail (N:=N) B g l) := by
  let A : ℝ := if 2*B<N then 1 else 2
  have ha (k : ℤ) := alias_magnitude_summable (N:=N) g hs k
  have htail := sample_tail_summable (N:=N) B g hs
  have hm (l : ℤ) : (∑ k ∈ samplingBand B, aliasMagnitude (N:=N) g k l)≤
      A*samplingTail (N:=N) B g l := by
    rw [alias_sum_magnitude (N:=N)]
    by_cases hl : N-B≤l.natAbs
    · rw [samplingTail,if_pos hl]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [A]
      split_ifs with h
      · exact_mod_cast alias_output_card_one (N:=N) B l h
      · exact_mod_cast alias_output_card_two (N:=N) B l hN
    · have hz : aliasOutput (N:=N) B l=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun k hk => hl (alias_output_tail (N:=N) B l k hk)
      simp [hz,samplingTail,hl]
  have hsum := sample_continuous_comparison B w hw g hs (N:=N)
  rw [← Summable.tsum_finsetSum (fun k _ => ha k)] at hsum
  have hR := htail.mul_left A
  have hL : Summable (fun l : ℤ => ∑ k ∈ samplingBand B, aliasMagnitude (N:=N) g k l) :=
    hR.of_nonneg_of_le (fun l => Finset.sum_nonneg (fun k _ => by unfold aliasMagnitude; split <;> positivity)) hm
  exact hsum.trans ((hL.tsum_le_tsum hm hR).trans_eq (tsum_mul_left))

def continuousVallee (n m : ℕ) (g : C(VPCircle,ℂ)) : C(VPCircle,ℂ) :=
  continuousFilter (m-1) (valleeWeight n m) g

/-- Math Workspace anchor: h-03700a75794b162b
任意实际绝对可求和 Fourier 系数连续圆周函数，离散重建减连续滤波的一致误差≤2∑_{|k|≥N−m+1}|ĉ_k|，N≥2m−1 改为1；精确别名系数 ∑ℓ ĉ_(k+ℓN)。 -/
theorem sample_vallee_tail (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m≤N)
    (g : C(VPCircle,ℂ)) (hs : Summable (fourierCoeff g)) :
    ‖discreteVallee n m (sampleComplex (N:=N) g)-continuousVallee n m g‖ ≤
      (if 2*m-1≤N then 1 else 2)*(∑' l : ℤ, if N-m+1≤l.natAbs then ‖fourierCoeff g l‖ else 0) := by
  have h := sample_tail_bound (m-1) (valleeWeight n m)
    (fun k => vallee_weight_bounds n m k hn hm) g hs (N:=N) (by omega)
  have h1 : (2*(m-1)<N) ↔ (2*m-1≤N) := by omega
  have h2 : N-(m-1)=N-m+1 := by omega
  simp only [discreteVallee,continuousVallee,samplingTail,h1,h2] at h ⊢
  exact h

theorem continuous_filter_real (B : ℕ) (w : ℕ→ℝ) (f : VPContinuous) :
    vpCircleLift (vpFilter B w f)=continuousFilter B w (vpCircleLift f) := by
  have h (t : ℝ) : (jacksonLift (vpFilter B w f) t:ℂ) =
      continuousFilter B w (vpCircleLift f) (t:VPCircle) := by
    induction B with
    | zero =>
      simp [vp_filter_sum,vp_lift_apply,continuousFilter,samplingBand,vp_fourier_coefficient,vpCheb,T_zero]
    | succ B ih =>
      have he : jacksonLift (vpFilter (B+1) w f) t =
          jacksonLift (vpFilter B w f) t+2*w (B+1)*vpCoefficient f (B+1)*Real.cos ((B+1:ℝ)*t) := by
        rw [vp_filter_sum,vp_filter_sum,Finset.sum_range_succ]
        simp only [vp_lift_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
        have hz : vpCheb (B+1) (vpCosPoint t)=Real.cos ((B+1:ℝ)*t) := by
          simpa only [vp_lift_apply,Nat.cast_add,Nat.cast_one] using vp_cheb_cos (B+1) t
        rw [hz]
        ring
      rw [he,Complex.ofReal_add,ih]
      unfold continuousFilter
      rw [samplingBand_succ,Finset.sum_insert (samplingBand_not_neg B),Finset.sum_insert (samplingBand_not_pos B)]
      simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
        vp_fourier_coefficient,Int.natAbs_neg,Int.natAbs_natCast]
      rw [← add_assoc,← mul_add]
      simp_rw [vp_circle_mode]
      have hp := vp_exp_pair (((B:ℝ)+1)*t)
      push_cast at hp ⊢
      rw [show -(↑B+1:ℂ)*(t:ℂ)=-((↑B+1)*(t:ℂ)) by ring]
      rw [add_comm (Complex.exp (-((↑B+1)*(t:ℂ))*Complex.I)),hp]
      ring
  ext x
  obtain ⟨t,rfl⟩ := Quotient.exists_rep x
  rw [vp_circle_lift_apply]
  exact h t

theorem sample_filter_lift (B : ℕ) (w : ℕ→ℝ) (f : VPContinuous) :
    vpCircleLift (sampleFilter B w (sampleReal (N:=N) f)) =
      discreteFilter B w (sampleComplex (N:=N) (vpCircleLift f)) := by
  ext x
  obtain ⟨t,rfl⟩ := Quotient.exists_rep x
  rw [vp_circle_lift_apply,sample_filter_complex B w _ (sample_real_even f)]
  congr 1

theorem sample_vallee_real_tail (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m≤N)
    (f : VPContinuous) (hs : Summable (fourierCoeff (vpCircleLift f))) :
    ‖sampleVallee n m (sampleReal (N:=N) f)-valleeFilter n m f‖≤
      (if 2*m-1≤N then 1 else 2)*(∑' l : ℤ, if N-m+1≤l.natAbs then ‖fourierCoeff (vpCircleLift f) l‖ else 0) := by
  let A : ℝ := (if 2*m-1≤N then 1 else 2)*(∑' l : ℤ, if N-m+1≤l.natAbs then ‖fourierCoeff (vpCircleLift f) l‖ else 0)
  have hA : 0≤A := by
    apply mul_nonneg
    · split <;> norm_num
    · apply tsum_nonneg
      intro l
      split <;> positivity
  apply (vp_norm_lift_iff _ _ hA).mpr
  intro t
  have hh := sample_vallee_tail n m hn hm hN (vpCircleLift f) hs (N:=N)
  have ht := (discreteVallee n m (sampleComplex (N:=N) (vpCircleLift f)) -
    continuousVallee n m (vpCircleLift f)).norm_coe_le_norm (t:VPCircle)
  have hc := ht.trans hh
  rw [discreteVallee,continuousVallee,← sample_filter_lift,← continuous_filter_real,ContinuousMap.sub_apply,
    vp_circle_lift_apply,vp_circle_lift_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hc
  simpa only [vp_lift_apply,ContinuousMap.sub_apply,sampleVallee,valleeFilter,A] using hc

theorem sample_dft_cosine (l : ℕ) (k : ℤ) :
    sampleDFT (fun j : ZMod N => (sampleReal (vpCheb l) j:ℂ)) k =
      (1/2:ℂ)*((if (N:ℤ)∣((l:ℤ)-k) then 1 else 0)+(if (N:ℤ)∣(-(l:ℤ)-k) then 1 else 0)) := by
  rw [sample_cheb_modes,sample_dft_smul,sample_dft_add]
  simp only [sample_dft_mode]

omit [NeZero N] in
theorem sample_dvd_triple (d : ℤ) (hN : d.natAbs≤N) (hd : (N:ℤ)∣d) :
    d=0 ∨ d=(N:ℤ) ∨ d=-(N:ℤ) := by
  by_cases hd0 : d=0
  · exact Or.inl hd0
  · have h := Int.natAbs_le_of_dvd_ne_zero hd hd0
    omega

theorem sample_alias_critical_coeff (n : ℕ) (hn : 2≤n) (hN : N=3*n-1) (k : ℤ)
    (hk : k.natAbs≤2*n-1) :
    sampleDFT (fun j : ZMod N => (sampleReal (vpCheb n) j:ℂ)) k =
      if k=(n:ℤ) ∨ k=-(n:ℤ) ∨ k=(2*n-1:ℕ) ∨ k= -((2*n-1:ℕ):ℤ) then 1/2 else 0 := by
  have hn1 : (N:ℤ)=3*(n:ℤ)-1 := by omega
  have hb1 : ((2*n-1:ℕ):ℤ)=2*(n:ℤ)-1 := by omega
  have h1 : (N:ℤ)∣((n:ℤ)-k) ↔ k=(n:ℤ) ∨ k= -((2*n-1:ℕ):ℤ) := by
    constructor
    · intro h
      have hh := sample_dvd_triple (N:=N) ((n:ℤ)-k) (by omega : ((n:ℤ)-k).natAbs≤N) h
      omega
    · rintro (rfl|rfl)
      · simp
      · convert (dvd_refl (N:ℤ)) using 1; omega
  have h2 : (N:ℤ)∣(-(n:ℤ)-k) ↔ k=-(n:ℤ) ∨ k=((2*n-1:ℕ):ℤ) := by
    constructor
    · intro h
      have hh := sample_dvd_triple (N:=N) (-(n:ℤ)-k) (by omega : (-(n:ℤ)-k).natAbs≤N) h
      omega
    · rintro (rfl|rfl)
      · simp
      · convert (dvd_neg.mpr (dvd_refl (N:ℤ))) using 1; omega
  rw [sample_dft_cosine]
  simp only [h1,h2]
  split_ifs <;> (try norm_num) <;> omega

/-- Math Workspace anchor: h-f2492646c6b2b31f
n≥2,m=2n,N=3n−1 时实际 T_n 样本的 DFT 仅 ±n、±(2n−1) 各为1/2，滤波结果 T_n+(1/n)T_(2n−1)≠T_n。 -/
theorem sample_alias_critical_output (n : ℕ) (hn : 2≤n) (hN : N=3*n-1) :
    sampleVallee n (2*n) (sampleReal (N:=N) (vpCheb n)) =
      vpCheb n+(1/(n:ℝ)) • vpCheb (2*n-1) := by
  rw [sampleVallee,sample_filter_sum]
  have hz := sample_alias_critical_coeff n hn hN 0 (by simp)
  simp only [show ¬((0:ℤ)=(n:ℤ) ∨ 0=-(n:ℤ) ∨ 0=((2*n-1:ℕ):ℤ) ∨ 0= -((2*n-1:ℕ):ℤ)) by omega,
    if_false] at hz
  rw [hz]
  simp only [Complex.zero_re,mul_zero,zero_smul,zero_add]
  have he (j : ℕ) (hj : j∈Finset.range (2*n-1)) :
      (2*valleeWeight n (2*n) (j+1)*(sampleDFT
        (fun i : ZMod N => (sampleReal (vpCheb n) i:ℂ)) (j+1:ℤ)).re) • vpCheb (j+1) =
        (if j=n-1 then vpCheb n else 0)+(if j=2*n-2 then (1/(n:ℝ)) • vpCheb (2*n-1) else 0) := by
    have hj' := Finset.mem_range.mp hj
    have hcoeff := sample_alias_critical_coeff n hn hN (j+1:ℤ) (by omega)
    have hn' : (n:ℝ)≠0 := by positivity
    by_cases ha : j=n-1
    · have ha' : j+1=n := by omega
      rw [← Nat.cast_one,← Nat.cast_add,ha'] at hcoeff
      rw [ha']
      have hb : j≠2*n-2 := by omega
      rw [if_pos ha,if_neg hb,add_zero]
      have hc : (↑n:ℤ)=n ∨ (↑n:ℤ)=-(n:ℤ) ∨ (↑n:ℤ)=((2*n-1:ℕ):ℤ) ∨ (↑n:ℤ)= -((2*n-1:ℕ):ℤ) := Or.inl rfl
      rw [if_pos hc] at hcoeff
      rw [show (j:ℤ)+1=(n:ℤ) by omega,hcoeff,vallee_weight_formula n (2*n) n (by omega) (by omega),if_pos le_rfl]
      norm_num
    · by_cases hb : j=2*n-2
      · have hb' : j+1=2*n-1 := by omega
        rw [← Nat.cast_one,← Nat.cast_add,hb'] at hcoeff
        rw [show (j:ℤ)+1=((2*n-1:ℕ):ℤ) by omega,hb',if_neg ha,if_pos hb,zero_add]
        have hc : ((2*n-1:ℕ):ℤ)=(n:ℤ) ∨ ((2*n-1:ℕ):ℤ)=-(n:ℤ) ∨ ((2*n-1:ℕ):ℤ)=((2*n-1:ℕ):ℤ) ∨ ((2*n-1:ℕ):ℤ)= -((2*n-1:ℕ):ℤ) := Or.inr (Or.inr (Or.inl rfl))
        rw [if_pos hc] at hcoeff
        rw [hcoeff,vallee_weight_formula n (2*n) _ (by omega) (by omega),if_neg (by omega),if_pos (by omega)]
        have hcast : ((2*n-1:ℕ):ℝ)=2*(n:ℝ)-1 := by push_cast [Nat.cast_sub (by omega : 1≤2*n)]; ring
        congr 1
        rw [hcast]
        push_cast
        simp
        field_simp
        ring
      · have hc : ¬((j:ℤ)+1=(n:ℤ) ∨ (j:ℤ)+1=-(n:ℤ) ∨ (j:ℤ)+1=((2*n-1:ℕ):ℤ) ∨ (j:ℤ)+1= -((2*n-1:ℕ):ℤ)) := by omega
        rw [if_neg hc] at hcoeff
        rw [hcoeff,if_neg ha,if_neg hb]
        simp
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [show n-1<2*n-1 by omega,show 2*n-2<2*n-1 by omega]

theorem sample_alias_critical_failure (n : ℕ) (hn : 2≤n) (hN : N=3*n-1) :
    sampleVallee n (2*n) (sampleReal (N:=N) (vpCheb n)) ≠ vpCheb n := by
  rw [sample_alias_critical_output n hn hN]
  intro h
  have hh := congrArg (fun f : VPContinuous => jacksonLift f 0) h
  simp only [vp_lift_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] at hh
  rw [← vp_lift_apply,← vp_lift_apply,vp_cheb_cos,mul_zero,Real.cos_zero] at hh
  have hcos : jacksonLift (vpCheb (2*n-1)) 0=1 := by rw [vp_cheb_cos,mul_zero,Real.cos_zero]
  rw [hcos] at hh
  have hpos : 0<1/(n:ℝ) := by positivity
  linarith

/-- Math Workspace anchor: h-7db21cf6bfbe2406
N 个等距角位置严格对应 floor(N/2)+1 个不同代数节点。 -/
theorem sample_nodes_card :
    ((Finset.univ : Finset (ZMod N)).image samplePoint).card=N/2+1 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let S := Finset.range (N/2+1)
  let f : ℕ → JacksonInterval := fun i => samplePoint (i:ZMod N)
  have hS : (Finset.univ : Finset (ZMod N)).image samplePoint=S.image f := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j.val≤N/2
      · refine ⟨j.val,Finset.mem_range.mpr (by omega),?_⟩
        simp [f]
      · have hj : j≠0 := by
          intro hzero
          subst j
          simp at h
        letI : NeZero j := ⟨hj⟩
        have hneg := ZMod.val_neg_of_ne_zero j
        have hjlt := ZMod.val_lt j
        refine ⟨(-j).val,Finset.mem_range.mpr (by rw [hneg]; omega),?_⟩
        simp [f,sample_point_neg]
    · rintro ⟨i,_,rfl⟩
      exact ⟨(i:ZMod N),rfl⟩
  rw [hS,Finset.card_image_of_injOn]
  · simp [S]
  · intro i hi j hj hij
    have hi' : i<N/2+1 := Finset.mem_range.mp hi
    have hj' : j<N/2+1 := Finset.mem_range.mp hj
    have hval (l : ℕ) (hl : l<N/2+1) : sampleAngle (l:ZMod N)=2*Real.pi*(l:ℝ)/N := by
      unfold sampleAngle
      rw [ZMod.val_natCast_of_lt (by omega : l<N)]
    have hangle (l : ℕ) (hl : l<N/2+1) : sampleAngle (l:ZMod N)∈Icc (0:ℝ) Real.pi := by
      rw [hval l hl]
      constructor
      · positivity
      · apply (div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).mpr
        have hh : (2:ℝ)*l≤N := by exact_mod_cast (show 2*l≤N by omega)
        nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
    have hcos : Real.cos (sampleAngle (i:ZMod N))=Real.cos (sampleAngle (j:ZMod N)) := congrArg Subtype.val hij
    have he := Real.strictAntiOn_cos.injOn (hangle i hi') (hangle j hj') hcos
    rw [hval i hi',hval j hj'] at he
    have hmul : 2*Real.pi*(i:ℝ)=2*Real.pi*(j:ℝ) :=
      (div_left_inj' (by exact_mod_cast hN.ne' : (N:ℝ)≠0)).mp he
    exact_mod_cast (mul_left_cancel₀ (by positivity : (2:ℝ)*Real.pi≠0) hmul)

theorem sample_six_nodes :
    (samplePoint (0:ZMod 6):ℝ)=1 ∧ (samplePoint (1:ZMod 6):ℝ)=1/2 ∧
    (samplePoint (2:ZMod 6):ℝ)= -1/2 ∧ (samplePoint (3:ZMod 6):ℝ)= -1 := by
  change Real.cos (sampleAngle (0:ZMod 6))=1 ∧ Real.cos (sampleAngle (1:ZMod 6))=1/2 ∧
    Real.cos (sampleAngle (2:ZMod 6))= -1/2 ∧ Real.cos (sampleAngle (3:ZMod 6))= -1
  have hangle (j : ℕ) (hj : j<6) : sampleAngle (j:ZMod 6)=Real.pi*j/3 := by
    rw [sampleAngle,ZMod.val_natCast_of_lt hj]
    norm_num
    ring
  constructor
  · rw [show (0:ZMod 6)=((0:ℕ):ZMod 6) by rfl,hangle 0 (by decide)]
    simp
  constructor
  · rw [show (1:ZMod 6)=((1:ℕ):ZMod 6) by rfl,hangle 1 (by decide)]
    simp [Real.cos_pi_div_three]
  constructor
  · rw [show (2:ZMod 6)=((2:ℕ):ZMod 6) by rfl,hangle 2 (by decide)]
    push_cast
    rw [show Real.pi*(2:ℝ)/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  · rw [show (3:ZMod 6)=((3:ℕ):ZMod 6) by rfl,hangle 3 (by decide)]
    push_cast
    rw [show Real.pi*(3:ℝ)/3=Real.pi by ring,Real.cos_pi]

/-- Math Workspace anchor: h-1750d538701febba
n=2,m=4,N=6 对实际 1+x+2x² 精确输出2T_0+T_1+T_2，实际六个角仅4个余弦节点：1,1/2,−1/2,−1。 -/
theorem sample_ex01 :
    let f : VPContinuous := (1+X+2*X^2 : ℝ[X]).toContinuousMapOn (Icc (-1:ℝ) 1)
    sampleVallee 2 4 (sampleReal (N:=6) f) = (2:ℝ) • vpCheb 0+vpCheb 1+vpCheb 2 ∧
    ((Finset.univ : Finset (ZMod 6)).image samplePoint).card=4 := by
  dsimp
  have hd : (1+X+2*X^2 : ℝ[X]).natDegree≤2 := by
    exact (natDegree_add_le _ _).trans (max_le (natDegree_add_le _ _ |>.trans (by simp)) (natDegree_mul_le.trans (by simp)))
  rw [sample_vallee_reproduce 2 4 (by decide) (by decide) (by decide) _ (mem_poly_space.mpr ⟨_,hd,rfl⟩)]
  constructor
  · ext x
    change (1+X+2*X^2 : ℝ[X]).eval (x:ℝ)=_
    simp [ContinuousMap.add_apply,ContinuousMap.smul_apply,vpCheb,T_zero,T_one,T_two]
    ring
  · exact sample_nodes_card (N:=6)

/-- Math Workspace anchor: h-60b29f4cdcc7da14
N=5 时 T_2 输出频带 |k|≤3 的实际 DFT 在 ±2,±3 为1/2，其余0，滤波结果 T_2+(1/2)T_3。 -/
theorem sample_ex02 :
    (∀ k : ℤ, k.natAbs≤3 →
      sampleDFT (fun j : ZMod 5 => (sampleReal (vpCheb 2) j:ℂ)) k =
        if k=2 ∨ k= -2 ∨ k=3 ∨ k= -3 then 1/2 else 0) ∧
    sampleVallee 2 4 (sampleReal (N:=5) (vpCheb 2))=vpCheb 2+(1/2:ℝ) • vpCheb 3 := by
  constructor
  · intro k hk
    simpa using sample_alias_critical_coeff (N:=5) 2 (by decide) (by decide) k hk
  · exact sample_alias_critical_output (N:=5) 2 (by decide) (by decide)

theorem sample_cheb_N_identical :
    sampleReal (N:=N) (vpCheb N)=sampleReal (1:VPContinuous) := by
  ext j
  change jacksonLift (vpCheb N) (sampleAngle j)=1
  rw [vp_cheb_cos,sampleAngle]
  have hn : (N:ℝ)≠0 := by exact_mod_cast (NeZero.ne N)
  rw [show (N:ℝ)*(2*Real.pi*j.val/N)=(j.val:ℝ)*(2*Real.pi) by field_simp]
  exact Real.cos_nat_mul_two_pi j.val

theorem sample_cheb_N_distinct : vpCheb N ≠ (1:VPContinuous) := by
  intro h
  have hh := congrArg (fun f : VPContinuous => jacksonLift f (Real.pi/N)) h
  change jacksonLift (vpCheb N) (Real.pi/N)=1 at hh
  rw [vp_cheb_cos,show (N:ℝ)*(Real.pi/N)=Real.pi by field_simp [NeZero.ne (N:ℝ)],Real.cos_pi] at hh
  norm_num at hh

/-- Math Workspace anchor: h-8706a389c40a97a2
实际 T_N 恰次数 N，样本与常数1相同且函数不同；不存在确定性算法同时精确；也不存在对相同数据概率1分别输出二者的随机算法。 -/
theorem sample_ex03 (n m : ℕ) (_hN : m+n≤N) :
    (T ℝ (N:ℤ)).natDegree=N ∧ sampleReal (N:=N) (vpCheb N)=sampleReal 1 ∧
      ¬∃ A : (ZMod N→ℝ) → VPContinuous,
        A (sampleReal (vpCheb N))=vpCheb N ∧ A (sampleReal 1)=1 := by
  refine ⟨by rw [natDegree_T,Int.natAbs_natCast],sample_cheb_N_identical,?_⟩
  rintro ⟨A,h1,h2⟩
  rw [sample_cheb_N_identical,h2] at h1
  exact sample_cheb_N_distinct h1.symm

theorem sample_ex03_random [MeasurableSpace VPContinuous] [MeasurableSingletonClass VPContinuous]
    (A : (ZMod N→ℝ) → Measure VPContinuous)
    (hprob : ∀ y, A y Set.univ=1) :
    ¬(A (sampleReal (vpCheb N)) {vpCheb N}=1 ∧ A (sampleReal 1) {1}=1) := by
  rintro ⟨h1,h2⟩
  rw [sample_cheb_N_identical] at h1
  let μ := A (sampleReal (1:VPContinuous))
  have hdisj : Disjoint ({vpCheb N}:Set VPContinuous) {1} := by
    simp [Set.disjoint_singleton_left,sample_cheb_N_distinct (N:=N)]
  have hh := measure_union (μ:=μ) hdisj (MeasurableSet.singleton (1:VPContinuous))
  change μ _=μ {vpCheb N}+μ {1} at hh
  rw [h1,h2] at hh
  have hl := measure_mono (μ:=μ) (Set.subset_univ ({vpCheb N} ∪ {1}))
  rw [hh,hprob] at hl
  norm_num at hl

theorem sample_ex04 (n N' : ℕ) (hN : 3*n≤N') (hmax : N'≤30) : n≤10 := by omega

/-- Math Workspace anchor: h-537aea99957adc1a
N≤30,m=2n 满足再现条件时最大 n=10 可达；E_10≤10⁻³、ε≤2×10⁻⁴ 的实际恢复误差≤0.0046，输出次数≤19。 -/
theorem sample_ex04_error (f : VPContinuous) (y : ZMod 30→ℝ) (hy : Function.Even y)
    (hbest : best_error (-1) 1 10 f≤1/1000)
    (hnoise : ∀ j, |y j-sampleReal f j|≤2/10000) :
    ‖sampleVallee 10 20 y-f‖≤46/10000 ∧
      (samplePolynomial 19 (valleeWeight 10 20) y).natDegree≤19 := by
  refine ⟨?_,sample_poly_degree _ _ _⟩
  have h := sample_vallee_doubled (N:=30) 10 (by decide) (by decide) f y hy _ (by norm_num) hnoise
  linarith

theorem sample_geometric_tail (d : ℕ) (C ρ : ℝ) (hC : 0≤C) (hρ : 1<ρ) :
    (∑' k : ℤ, if d+1≤k.natAbs then C*(ρ⁻¹)^k.natAbs else 0) =
      2*C/(ρ-1)*(ρ⁻¹)^d := by
  let r := ρ⁻¹
  have hr0 : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hρ
  let a (k : ℤ) := if d+1≤k.natAbs then C*r^k.natAbs else 0
  have haEven : Function.Even a := by intro k; simp [a]
  have hsNat : Summable (fun j : ℕ => C*r^j) := (summable_geometric_of_lt_one hr0.le hr1).mul_left C
  have hsA : Summable a := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hh (k : ℤ) : 0≤a k ∧ a k≤C*r^k.natAbs := by
      dsimp [a]
      split <;> constructor <;> (first | exact le_rfl | positivity)
    refine ⟨hsNat.of_nonneg_of_le (fun j => (hh j).1) (fun j => by simpa using (hh (j:ℤ)).2),
      hsNat.of_nonneg_of_le (fun j => (hh (-(j:ℤ))).1) (fun j => by simpa using (hh (-(j:ℤ))).2)⟩
  have hsPos : Summable (fun j : ℕ => a ((j:ℤ)+1)) := by
    apply hsA.comp_injective (i:=fun j : ℕ => (j:ℤ)+1)
    intro i j hij
    change (i:ℤ)+1=(j:ℤ)+1 at hij
    omega
  change (∑' k : ℤ, a k)=_
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat haEven hsA]
  have hz : a 0=0 := by simp [a]
  rw [hz,zero_add,two_smul,← mul_two,mul_comm _ 2]
  have hpn : (∑' j : ℕ+, a (j:ℕ))=(∑' j : ℕ, a ((j:ℤ)+1)) :=
    tsum_pnat_eq_tsum_succ (f:=fun j : ℕ => a j)
  rw [hpn]
  have hh := hsPos.sum_add_tsum_nat_add d
  have hfinite : (∑ j ∈ Finset.range d,a ((j:ℤ)+1))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have habs : ((j:ℤ)+1).natAbs=j+1 := by omega
    change (if d+1≤((j:ℤ)+1).natAbs then C*r^((j:ℤ)+1).natAbs else 0)=0
    rw [habs,if_neg (by omega)]
  rw [hfinite,zero_add] at hh
  rw [← hh]
  have he (j : ℕ) : a ((↑(j+d):ℤ)+1)=C*r^(d+1)*r^j := by
    have habs : ((↑(j+d):ℤ)+1).natAbs=d+1+j := by omega
    change (if d+1≤((↑(j+d):ℤ)+1).natAbs then C*r^((↑(j+d):ℤ)+1).natAbs else 0)=_
    rw [habs,if_pos (by omega),pow_add]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr0.le hr1]
  have hne : ρ≠0 := by linarith
  have hne' : ρ-1≠0 := by linarith
  rw [pow_succ]
  dsimp [r]
  field_simp

theorem sample_geometric_norm_summable (g : C(VPCircle,ℂ)) (C r : ℝ)
    (hr0 : 0≤r) (hr1 : r<1) (h : ∀ k : ℤ, ‖fourierCoeff g k‖≤C*r^k.natAbs) :
    Summable (fourierCoeff g) := by
  have hsNat : Summable (fun j : ℕ => C*r^j) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hsNat.of_norm_bounded (fun j => by simpa using h (j:ℤ)),
    hsNat.of_norm_bounded (fun j => by simpa using h (-(j:ℤ)))⟩

theorem sample_geometric_major_summable (d : ℕ) (C r : ℝ)
    (hC : 0≤C) (hr0 : 0≤r) (hr1 : r<1) :
    Summable (fun k : ℤ => if d+1≤k.natAbs then C*r^k.natAbs else 0) := by
  have hsNat : Summable (fun j : ℕ => C*r^j) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hh : Summable (fun k : ℤ => C*r^k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hsNat,by simpa using hsNat⟩
  apply hh.of_nonneg_of_le
  · intro k
    split <;> positivity
  · intro k
    split
    · exact le_rfl
    · positivity

theorem sample_geometric_tail_upper (d : ℕ) (g : C(VPCircle,ℂ)) (C ρ : ℝ) (hρ : 1<ρ)
    (h : ∀ k : ℤ, ‖fourierCoeff g k‖≤C*(ρ⁻¹)^k.natAbs) :
    (∑' k : ℤ, if d+1≤k.natAbs then ‖fourierCoeff g k‖ else 0)≤
      2*C/(ρ-1)*(ρ⁻¹)^d := by
  have hC : 0≤C := (norm_nonneg (fourierCoeff g 0)).trans (by simpa using h 0)
  have hr0 : 0≤ρ⁻¹ := by positivity
  have hr1 : ρ⁻¹<1 := inv_lt_one_of_one_lt₀ hρ
  have hs := sample_geometric_norm_summable g C ρ⁻¹ hr0 hr1 h
  have ht : Summable (fun k : ℤ => if d+1≤k.natAbs then ‖fourierCoeff g k‖ else 0) := by
    apply hs.norm.of_nonneg_of_le
    · intro k
      split <;> positivity
    · intro k
      split <;> simp
  have hm := sample_geometric_major_summable d C ρ⁻¹ hC hr0 hr1
  rw [← sample_geometric_tail d C ρ hC hρ]
  apply Summable.tsum_le_tsum _ ht hm
  intro k
  by_cases hk : d+1≤k.natAbs
  · rw [if_pos hk,if_pos hk]
    exact h k
  · rw [if_neg hk,if_neg hk]

/-- Math Workspace anchor: h-8cd25ae49a3911d8
实际任意 Fourier 系数指数界 Cρ^−|k|（ρ>1）推出离散与连续滤波差≤4C/(ρ−1)ρ^−(N−m)；N≥2m−1 系数减半。 -/
theorem sample_ex05 (n m : ℕ) (hn : 0<n) (hm : n<m) (hN : m≤N)
    (g : C(VPCircle,ℂ)) (C ρ : ℝ) (hρ : 1<ρ)
    (h : ∀ k : ℤ, ‖fourierCoeff g k‖≤C*(ρ⁻¹)^k.natAbs) :
    ‖discreteVallee n m (sampleComplex (N:=N) g)-continuousVallee n m g‖≤
      (if 2*m-1≤N then 2 else 4)*C/(ρ-1)*(ρ⁻¹)^(N-m) := by
  have hs := sample_geometric_norm_summable g C ρ⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hρ) h
  have hh := sample_geometric_tail_upper (N-m) g C ρ hρ h
  have hb := sample_vallee_tail n m hn hm hN g hs
  apply hb.trans
  by_cases hN' : 2*m-1≤N
  · rw [if_pos hN',if_pos hN',one_mul]
    exact hh
  · rw [if_neg hN',if_neg hN']
    calc
      _ ≤ 2*(2*C/(ρ-1)*(ρ⁻¹)^(N-m)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring

theorem sample_roots_average (k : ℤ) :
    (N:ℂ)⁻¹*(∑ j : ZMod N, fourier (T:=2*Real.pi) k (sampleCircle j)) =
      if (N:ℤ)∣k then 1 else 0 := by
  rw [sample_roots_sum]
  split <;> simp [NeZero.ne (N:ℂ)]

theorem discrete_filter_multiplier (B : ℕ) (w : ℕ→ℝ) (y : ZMod N→ℂ) (k : ℤ) :
    fourierCoeff (discreteFilter B w y) k =
      if k.natAbs≤B then (w k.natAbs:ℂ)*sampleDFT y k else 0 := by
  let f (l : ℤ) : C(VPCircle,ℂ) :=
    ((w l.natAbs:ℂ)*sampleDFT y l) • fourier l
  have he : (⇑(discreteFilter B w y) : VPCircle→ℂ)=∑ l ∈ samplingBand B, (f l : VPCircle→ℂ) := by
    funext t
    simp [discreteFilter,f,ContinuousMap.sum_apply]
  rw [he,fourierCoeff.sum _ _ (fun l _ => (f l).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [Finset.sum_apply,f]
  have hh (l : ℤ) : fourierCoeff (⇑(((w l.natAbs:ℂ)*sampleDFT y l) • fourier (T:=2*Real.pi) l :
      C(VPCircle,ℂ))) k = if l=k then (w k.natAbs:ℂ)*sampleDFT y k else 0 := by
    change fourierCoeff (((w l.natAbs:ℂ)*sampleDFT y l) • (fourier (T:=2*Real.pi) l : VPCircle→ℂ)) k=_
    rw [fourierCoeff.const_smul,fourierCoeff_fourier]
    by_cases hl : l=k
    · subst l
      simp
    · simp [hl,Ne.symm hl,Pi.single_eq_of_ne]
  simp_rw [hh]
  rw [Finset.sum_ite_eq']
  simp only [sample_band_mem]

theorem discrete_vallee_multiplier (n m : ℕ) (hn : 0<n) (hm : n<m) (y : ZMod N→ℂ) (k : ℤ) :
    fourierCoeff (discreteVallee n m y) k=(valleeWeight n m k.natAbs:ℂ)*sampleDFT y k := by
  rw [discreteVallee,discrete_filter_multiplier]
  by_cases hk : k.natAbs≤m-1
  · simp [hk]
  · rw [if_neg hk,vallee_weight_formula n m _ hn hm,if_neg (by omega),if_neg (by omega)]
    simp

theorem sample_ex04_attained : 3*(10:ℕ)≤30 ∧ (30:ℕ)≤30 := by decide

end
end MathLibrary.ApproximationTheory
