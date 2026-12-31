-- Complete Exercise 14.3, both real and complex ℓ².
import MathLibrary.FunctionalAnalysis.L2DiagonalWeakNull
import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
set_option autoImplicit false
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2
local notation "Op" => ℓ₂ →L[𝕜] ℓ₂
local notation "e" => l2CoordinateVector (𝕜:=𝕜)

/-- Generic real/complex shift; the earlier weighted shift module fixes ℂ. -/
def fredholmShiftRightValue (x : ℓ₂) : ℓ₂ := by
  refine ⟨fun n => Nat.casesOn n 0 (fun j => x j),memℓp_gen ?_⟩
  have hs : Summable (fun n : ℕ => ‖(Nat.casesOn n (0:𝕜) (fun j => x j) : 𝕜)‖^2) := by
    apply (summable_nat_add_iff 1).mp
    exact l2SquaredCoordinates_summable x
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem fredholmShiftRightValue_zero (x:ℓ₂) : fredholmShiftRightValue x 0=0 := rfl
theorem fredholmShiftRightValue_succ (x:ℓ₂) (j:ℕ) : fredholmShiftRightValue x (j+1)=x j := rfl
theorem fredholmShiftRightValue_norm (x:ℓ₂) : ‖fredholmShiftRightValue x‖=‖x‖ := by
  have he : ‖fredholmShiftRightValue x‖^2=‖x‖^2 := by
    rw [l2Norm_sq_eq_tsum,l2Norm_sq_eq_tsum x,(l2SquaredCoordinates_summable (fredholmShiftRightValue x)).tsum_eq_zero_add]
    simp only [fredholmShiftRightValue_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,fredholmShiftRightValue_succ]
  nlinarith [norm_nonneg (fredholmShiftRightValue x),norm_nonneg x]

def fredholmShiftRight : Op :=
  ({toFun := fredholmShiftRightValue
    map_add' := by
      intro x y; apply lp.ext; funext j
      change fredholmShiftRightValue (x+y) j=fredholmShiftRightValue x j+fredholmShiftRightValue y j
      cases j with
      | zero => simp [fredholmShiftRightValue_zero]
      | succ j => rfl
    map_smul' := by intro c x; apply lp.ext; funext j; cases j <;> simp [fredholmShiftRightValue_zero,fredholmShiftRightValue_succ]} : ℓ₂ →ₗ[𝕜] ℓ₂).mkContinuous 1
    (fun x => by change ‖fredholmShiftRightValue x‖≤1*‖x‖; rw [fredholmShiftRightValue_norm,one_mul])

theorem fredholmShiftRight_zero (x:ℓ₂) : fredholmShiftRight x 0=0 := rfl
theorem fredholmShiftRight_succ (x:ℓ₂) (j:ℕ) : fredholmShiftRight x (j+1)=x j := rfl
theorem fredholmShiftRight_isometry : Isometry (fredholmShiftRight (𝕜:=𝕜)) := by
  intro x y
  simp only [edist_dist,dist_eq_norm,← map_sub]
  change ENNReal.ofReal ‖fredholmShiftRightValue (x-y)‖=ENNReal.ofReal ‖x-y‖
  rw [fredholmShiftRightValue_norm]

def fredholmShiftLeftValue (x:ℓ₂) : ℓ₂ := by
  refine ⟨fun j=>x (j+1),memℓp_gen ?_⟩
  have hs := (summable_nat_add_iff 1).mpr (l2SquaredCoordinates_summable x)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs

theorem fredholmShiftLeftValue_apply (x:ℓ₂) (j:ℕ) : fredholmShiftLeftValue x j=x (j+1) := rfl

theorem fredholmShiftLeftValue_norm_le (x:ℓ₂) : ‖fredholmShiftLeftValue x‖≤‖x‖ := by
  have he : ‖x‖^2=‖x 0‖^2+‖fredholmShiftLeftValue x‖^2 := by
    rw [l2Norm_sq_eq_tsum x,(l2SquaredCoordinates_summable x).tsum_eq_zero_add,l2Norm_sq_eq_tsum (fredholmShiftLeftValue x)]
    rfl
  nlinarith [norm_nonneg x,norm_nonneg (fredholmShiftLeftValue x),sq_nonneg ‖x 0‖]

def fredholmShiftLeft : Op :=
  ({toFun := fredholmShiftLeftValue
    map_add' := by intro x y; apply lp.ext; funext j; rfl
    map_smul' := by intro c x; apply lp.ext; funext j; rfl} : ℓ₂ →ₗ[𝕜] ℓ₂).mkContinuous 1
    (fun x => by simpa using fredholmShiftLeftValue_norm_le x)

theorem fredholmShiftLeft_apply (x:ℓ₂) (j:ℕ) : fredholmShiftLeft x j=x (j+1) := rfl
theorem fredholmShiftLeft_norm_le : ‖fredholmShiftLeft (𝕜:=𝕜)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using fredholmShiftLeftValue_norm_le x

theorem fredholmShiftRight_inj : Function.Injective (fredholmShiftRight (𝕜:=𝕜)) :=
  fredholmShiftRight_isometry.injective

theorem fredholmShiftRight_not_surj : ¬Function.Surjective (fredholmShiftRight (𝕜:=𝕜)) := by
  intro h
  obtain ⟨x,hx⟩ := h (e 0)
  have h0:=congrArg (fun u:ℓ₂=>u 0) hx
  change fredholmShiftRight x 0=e 0 0 at h0
  simp [fredholmShiftRight_zero,l2CoordinateVector,lp.single_apply] at h0

theorem fredholmShiftLeft_right (x:ℓ₂) : fredholmShiftLeft (fredholmShiftRight x)=x := by
  apply lp.ext; funext j
  rw [fredholmShiftLeft_apply,fredholmShiftRight_succ]

theorem fredholmShiftLeft_surj : Function.Surjective (fredholmShiftLeft (𝕜:=𝕜)) :=
  fun x=>⟨fredholmShiftRight x,fredholmShiftLeft_right x⟩

theorem fredholmShiftLeft_e0 : fredholmShiftLeft (e 0)=0 := by
  apply lp.ext; funext j
  change fredholmShiftLeft (e 0) j=0
  rw [fredholmShiftLeft_apply]
  simp [l2CoordinateVector,lp.single_apply]

theorem fredholmShiftLeft_not_inj : ¬Function.Injective (fredholmShiftLeft (𝕜:=𝕜)) := by
  intro h
  have he : e 0=0 := h (by rw [fredholmShiftLeft_e0,map_zero])
  have hn := l2CoordinateVector_norm (𝕜:=𝕜) 0
  simp [he] at hn

theorem fredholmShiftRight_basis (j:ℕ) : fredholmShiftRight (e j)=e (j+1) := by
  apply lp.ext; funext k
  cases k with
  | zero => rw [fredholmShiftRight_zero]; simp [l2CoordinateVector,lp.single_apply]
  | succ k =>
    rw [fredholmShiftRight_succ]
    by_cases h:k=j
    · subst k; simp [l2CoordinateVector,lp.single_apply]
    · simp [l2CoordinateVector,lp.single_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr h)]

theorem fredholmShiftLeft_basis (j:ℕ) : fredholmShiftLeft (e (j+1))=e j := by
  rw [← fredholmShiftRight_basis j,fredholmShiftLeft_right]

theorem fredholmShift_basis_inner (i j:ℕ) : ⟪e i,e j⟫_𝕜=if i=j then 1 else 0 := by
  by_cases h:i=j
  · subst j; simp [l2CoordinateVector]
  · simp [h,l2CoordinateVector,lp.inner_single_left,RCLike.inner_apply,lp.single_apply]

theorem fredholmShift_two_norm (i j:ℕ) (h:i≠j) : ‖e i-e j‖=Real.sqrt 2 := by
  have hs : ‖e i-e j‖^2=2 := by
    rw [norm_sub_sq (𝕜:=𝕜),fredholmShift_basis_inner, if_neg h,l2CoordinateVector_norm,l2CoordinateVector_norm]
    norm_num
  nlinarith [norm_nonneg (e i-e j),Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]

theorem fredholmShift_two_disjoint_inner (i j k l:ℕ)
    (hik:i≠k) (hil:i≠l) (hjk:j≠k) (hjl:j≠l) :
    ⟪e i-e j,e k-e l⟫_𝕜=0 := by
  simp [inner_sub_left,inner_sub_right,fredholmShift_basis_inner,hik,hil,hjk,hjl]

theorem fredholmShift_two_disjoint_dist (i j k l:ℕ) (hij:i≠j) (hkl:k≠l)
    (hik:i≠k) (hil:i≠l) (hjk:j≠k) (hjl:j≠l) :
    ‖(e i-e j)-(e k-e l)‖=2 := by
  have hnorm : ‖(e i-e j)-(e k-e l)‖^2=4 := by
    rw [norm_sub_sq (𝕜:=𝕜),fredholmShift_two_disjoint_inner i j k l hik hil hjk hjl,
      fredholmShift_two_norm i j hij,fredholmShift_two_norm k l hkl,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    norm_num
  nlinarith [norm_nonneg ((e i-e j)-(e k-e l))]

-- Textbook one-based e_{2n}, n≥1, equals zero-based e_{2k+1}, k≥0.
def fredholmShiftInput (n:ℕ) : ℓ₂ := e (2*n+1)

theorem fredholmShiftRight_diff (n:ℕ) :
    (1-fredholmShiftRight : Op) (fredholmShiftInput n)=e (2*n+1)-e (2*n+2) := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,fredholmShiftInput,fredholmShiftRight_basis]

theorem fredholmShiftLeft_diff (n:ℕ) :
    (1-fredholmShiftLeft : Op) (fredholmShiftInput n)=e (2*n+1)-e (2*n) := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,fredholmShiftInput,fredholmShiftLeft_basis]

theorem fredholmShiftRight_diff_norm (n:ℕ) :
    ‖(1-fredholmShiftRight : Op) (fredholmShiftInput n)‖=Real.sqrt 2 := by
  rw [fredholmShiftRight_diff]
  exact fredholmShift_two_norm _ _ (by omega)

theorem fredholmShiftLeft_diff_norm (n:ℕ) :
    ‖(1-fredholmShiftLeft : Op) (fredholmShiftInput n)‖=Real.sqrt 2 := by
  rw [fredholmShiftLeft_diff]
  exact fredholmShift_two_norm _ _ (by omega)

theorem fredholmShiftRight_diff_dist (n m:ℕ) (h:n≠m) :
    ‖(1-fredholmShiftRight : Op) (fredholmShiftInput n)-(1-fredholmShiftRight : Op) (fredholmShiftInput m)‖=2 := by
  rw [fredholmShiftRight_diff,fredholmShiftRight_diff]
  exact fredholmShift_two_disjoint_dist _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem fredholmShiftLeft_diff_dist (n m:ℕ) (h:n≠m) :
    ‖(1-fredholmShiftLeft : Op) (fredholmShiftInput n)-(1-fredholmShiftLeft : Op) (fredholmShiftInput m)‖=2 := by
  rw [fredholmShiftLeft_diff,fredholmShiftLeft_diff]
  exact fredholmShift_two_disjoint_dist _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem fredholmShift_separation_not_compact (T:Op)
    (h:∀ n m:ℕ,n≠m → ‖T (fredholmShiftInput n)-T (fredholmShiftInput m)‖=2) :
    ¬IsCompactOperator T := by
  intro hT
  have hb : Bornology.IsBounded (range (fredholmShiftInput (𝕜:=𝕜))) :=
    (compactOperator_sequence_bounded_iff _).mpr ⟨1,fun n=>(l2CoordinateVector_norm (𝕜:=𝕜) (2*n+1)).le⟩
  obtain ⟨y,φ,hφ,hy⟩ := (compactOperator_iff_boundedSequence T).mp hT _ hb
  have hc:=hy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N,hN⟩:=hc 1 zero_lt_one
  have hlt : ‖T (fredholmShiftInput (φ (N+1)))-T (fredholmShiftInput (φ N))‖<1 := by
    simpa [dist_eq_norm] using hN (N+1) (by omega)
  rw [h _ _ (hφ.injective.ne (by omega))] at hlt
  norm_num at hlt

theorem fredholmShiftRight_diff_not_compact : ¬IsCompactOperator (1-fredholmShiftRight : Op) :=
  fredholmShift_separation_not_compact _ fredholmShiftRight_diff_dist
theorem fredholmShiftLeft_diff_not_compact : ¬IsCompactOperator (1-fredholmShiftLeft : Op) :=
  fredholmShift_separation_not_compact _ fredholmShiftLeft_diff_dist

end MathLibrary.FunctionalAnalysis
