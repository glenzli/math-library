import MathLibrary.OpticalCoherence.CycleOrientationDeterminant
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Matrix Equiv Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
def supportedLongCycle (K : Matrix ι ι ℂ) (c : Equiv.Perm ι) : Prop :=
  c.IsCycle ∧ 3 ≤ c.support.card ∧ ∀ i ∈ c.support, K (c i) i ≠ 0

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
def cycleUsesEdge (c : Equiv.Perm ι) (i j : ι) : Prop :=
  (i ∈ c.support ∧ c i=j) ∨ (j ∈ c.support ∧ c j=i)

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_uses_edge_symm (c : Equiv.Perm ι) (i j : ι) :
    cycleUsesEdge c i j ↔ cycleUsesEdge c j i := by
  simp [cycleUsesEdge,or_comm]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_uses_edge_ne (c : Equiv.Perm ι) (i j : ι) (he : cycleUsesEdge c i j) :
    i ≠ j := by
  intro h
  subst j
  rcases he with h|h <;> exact (Equiv.Perm.mem_support.mp h.1) h.2

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
def edgeDisjointCycleSystem (K : Matrix ι ι ℂ) : Prop :=
  ∀ c d : Equiv.Perm ι, supportedLongCycle K c → supportedLongCycle K d →
    unorientedCycle c ≠ unorientedCycle d →
    ∀ i j, cycleUsesEdge c i j → ¬cycleUsesEdge d i j

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
def chosenCycleEdge (K : Matrix ι ι ℂ)
    (S : Set (Finset (Equiv.Perm ι))) (i j : ι) : Prop :=
  ∃ c, supportedLongCycle K c ∧ unorientedCycle c ∈ S ∧ cycleUsesEdge c i j

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem chosen_cycle_edge_symm (K : Matrix ι ι ℂ) (S : Set (Finset (Equiv.Perm ι))) (i j : ι) :
    chosenCycleEdge K S i j ↔ chosenCycleEdge K S j i := by
  simp only [chosenCycleEdge]
  exact exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun _ => cycle_uses_edge_symm c i j

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem chosen_cycle_edge_ne (K : Matrix ι ι ℂ) (S : Set (Finset (Equiv.Perm ι))) (i j : ι)
    (he : chosenCycleEdge K S i j) : i ≠ j := by
  obtain ⟨c,_,_,he⟩ := he
  exact cycle_uses_edge_ne c i j he

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
def cycleReversedMatrix (K : Matrix ι ι ℂ)
    (S : Set (Finset (Equiv.Perm ι))) : Matrix ι ι ℂ :=
  fun i j => if chosenCycleEdge K S i j then conj (K i j) else K i j

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_hermitian (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (S : Set (Finset (Equiv.Perm ι))) : (cycleReversedMatrix K S).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (cycleReversedMatrix K S j i) = _
  have he : conj (K j i)=K i j := hK.apply i j
  unfold cycleReversedMatrix
  rw [chosen_cycle_edge_symm K S j i]
  split_ifs <;> simp [he]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_diag (K : Matrix ι ι ℂ) (S : Set (Finset (Equiv.Perm ι))) (i : ι) :
    cycleReversedMatrix K S i i = K i i := by
  unfold cycleReversedMatrix
  rw [if_neg (fun h => chosen_cycle_edge_ne K S i i h rfl)]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_norm (K : Matrix ι ι ℂ) (S : Set (Finset (Equiv.Perm ι))) (i j : ι) :
    ‖cycleReversedMatrix K S i j‖=‖K i j‖ := by
  unfold cycleReversedMatrix
  split_ifs <;> simp

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_chosen_iff_class (K : Matrix ι ι ℂ) (hD : edgeDisjointCycleSystem K)
    (S : Set (Finset (Equiv.Perm ι))) (c : Equiv.Perm ι)
    (hc : supportedLongCycle K c) (i : ι) (hi : i ∈ c.support) :
    chosenCycleEdge K S (c i) i ↔ unorientedCycle c ∈ S := by
  constructor
  · rintro ⟨d,hd,hs,he⟩
    by_cases h : unorientedCycle c = unorientedCycle d
    · simpa [h] using hs
    · exact False.elim ((hD c d hc hd h (c i) i (Or.inr ⟨hi,rfl⟩)) he)
  · intro h
    exact ⟨c,hc,h,Or.inr ⟨hi,rfl⟩⟩

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_product (K : Matrix ι ι ℂ) (hD : edgeDisjointCycleSystem K)
    (S : Set (Finset (Equiv.Perm ι))) (c : Equiv.Perm ι)
    (hc : supportedLongCycle K c) :
    cycleMatrixProduct (cycleReversedMatrix K S) c =
      if unorientedCycle c ∈ S then conj (cycleMatrixProduct K c) else cycleMatrixProduct K c := by
  unfold cycleMatrixProduct
  by_cases hs : unorientedCycle c ∈ S
  · rw [if_pos hs,map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    unfold cycleReversedMatrix
    rw [if_pos ((cycle_chosen_iff_class K hD S c hc i hi).mpr hs)]
  · rw [if_neg hs]
    apply Finset.prod_congr rfl
    intro i hi
    unfold cycleReversedMatrix
    rw [if_neg (fun h => hs ((cycle_chosen_iff_class K hD S c hc i hi).mp h))]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_principal_minors (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (hD : edgeDisjointCycleSystem K) (S : Set (Finset (Equiv.Perm ι))) (A : Finset ι) :
    principalMinor (cycleReversedMatrix K S) A = principalMinor K A := by
  symm
  apply all_principal_minors_from_diagonal_edges_and_cycle_real_parts K (cycleReversedMatrix K S)
    hK (cycle_reversed_hermitian K hK S)
    (fun i => (cycle_reversed_diag K S i).symm)
    (fun i j _ => (cycle_reversed_norm K S i j).symm)
  intro c hc hm hp
  have h : supportedLongCycle K c := ⟨hc,hm,fun i hi => (hp i hi).2⟩
  rw [cycle_reversed_product K hD S c h]
  split_ifs <;> simp [Complex.conj_re]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem hermitian_det_scaled_identity (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (t : ℂ) :
    principalDetPolynomial K (fun _ => t) =
      ∏ i, (1+t*(hK.eigenvalues i:ℂ)) := by
  let U : Matrix ι ι ℂ := hK.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hK.eigenvalues i:ℂ))
  have hU : U*star U=1 := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.property
  have hspec : K=U*D*star U := hK.spectral_theorem
  have hdet : U.det*(star U).det=1 := by rw [← Matrix.det_mul,hU,Matrix.det_one]
  unfold principalDetPolynomial
  rw [show Matrix.diagonal (fun _ : ι => t) = t • (1:Matrix ι ι ℂ) from
    (Matrix.smul_one_eq_diagonal _).symm,Matrix.mul_smul,Matrix.mul_one]
  calc
    _ = (U*(1+t • D)*star U).det := by
      rw [hspec,mul_add,mul_one,add_mul,hU,Matrix.mul_smul,Matrix.smul_mul]
    _ = (1+t • D).det := by rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hdet,one_mul]
    _ = _ := by
      rw [← Matrix.diagonal_one,show t • D = Matrix.diagonal (fun i => t*(hK.eigenvalues i:ℂ)) from (Matrix.diagonal_smul t (fun i => (hK.eigenvalues i:ℂ))).symm,
        Matrix.diagonal_add,Matrix.det_diagonal]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem posSemidef_of_equal_principal_minors (K Q : Matrix ι ι ℂ)
    (hK : K.PosSemidef) (hQ : Q.IsHermitian)
    (hminor : ∀ A : Finset ι, principalMinor K A=principalMinor Q A) : Q.PosSemidef := by
  rw [hQ.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! hn
  let t : ℂ := -1/(hQ.eigenvalues i:ℂ)
  have ht : t = ((-1/hQ.eigenvalues i:ℝ):ℂ) := by push_cast;rfl
  have hQ0 : principalDetPolynomial Q (fun _=>t)=0 := by
    rw [hermitian_det_scaled_identity Q hQ t]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    dsimp [t]
    field_simp [show (hQ.eigenvalues i:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hn.ne]
    ring
  have he : principalDetPolynomial K (fun _=>t)=principalDetPolynomial Q (fun _=>t) := by
    simp_rw [principal_det_expand,hminor]
  rw [hQ0,hermitian_det_scaled_identity K hK.isHermitian t] at he
  have hK0 : (∏ j, (1+t*(hK.isHermitian.eigenvalues j:ℂ)))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [ht,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add]
    have hpos : 0 ≤ -1/hQ.eigenvalues i := by
      rw [neg_div]
      exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (by norm_num) hn.le)
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [mul_nonneg hpos (hK.eigenvalues_nonneg j)])
  exact hK0 he

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversed_psd (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K) (S : Set (Finset (Equiv.Perm ι))) :
    (cycleReversedMatrix K S).PosSemidef := by
  exact posSemidef_of_equal_principal_minors K _ hK (cycle_reversed_hermitian K hK.isHermitian S)
    (fun A => (cycle_reversed_principal_minors K hK.isHermitian hD S A).symm)

section StandardComplexGaussian
open InnerProductSpace
local instance realInnerEuclidean : InnerProductSpace ℝ (EuclideanSpace ℂ ι) :=
  InnerProductSpace.rclikeToReal ℂ _

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_real_pair_moment (u v : EuclideanSpace ℂ ι) :
    (∫ x, inner ℝ u x * inner ℝ v x ∂(stdGaussian (EuclideanSpace ℂ ι))) = inner ℝ u v := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  have hi : MemLp (id : EuclideanSpace ℂ ι → _) 2 μ := IsGaussian.memLp_two_id
  have hu : MemLp (fun x => inner ℝ u x) 2 μ := hi.continuousLinearMap_comp (innerSL ℝ u)
  have hv : MemLp (fun x => inner ℝ v x) 2 μ := hi.continuousLinearMap_comp (innerSL ℝ v)
  have h := covarianceBilin_apply_eq_cov hi u v
  rw [covarianceBilin_stdGaussian,covariance_eq_sub hu hv] at h
  have hu0 : (∫ x, inner ℝ u x ∂μ)=0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  have hv0 : (∫ x, inner ℝ v x ∂μ)=0 := integral_strongDual_stdGaussian (innerSL ℝ v)
  change inner ℝ u v = (∫ x, inner ℝ u x * inner ℝ v x ∂μ) -
    (∫ x, inner ℝ u x ∂μ) * (∫ x, inner ℝ v x ∂μ) at h
  rw [hu0,hv0,zero_mul,sub_zero] at h
  exact h.symm

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_real_pair_integrable (u v : EuclideanSpace ℂ ι) :
    Integrable (fun x => inner ℝ u x * inner ℝ v x) (stdGaussian (EuclideanSpace ℂ ι)) := by
  have h : MemLp (id : EuclideanSpace ℂ ι → _) 2 (stdGaussian (EuclideanSpace ℂ ι)) :=
    IsGaussian.memLp_two_id
  exact (h.continuousLinearMap_comp (innerSL ℝ u)).integrable_mul
    (h.continuousLinearMap_comp (innerSL ℝ v))

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_im_inner (u x : EuclideanSpace ℂ ι) :
    (inner ℂ u x).im = inner ℝ (Complex.I • u) x := by
  change (inner ℂ u x).im = (inner ℂ (Complex.I • u) x).re
  simp [inner_smul_left,Complex.mul_re,Complex.conj_I]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_re_inner (u x : EuclideanSpace ℂ ι) :
    (inner ℂ u x).re = inner ℝ u x := rfl

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_pair_moment (u v : EuclideanSpace ℂ ι) :
    (∫ x, inner ℂ u x * inner ℂ v x ∂(stdGaussian (EuclideanSpace ℂ ι))) = 0 := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  have hi : MemLp (id : EuclideanSpace ℂ ι → _) 2 μ := IsGaussian.memLp_two_id
  have hu : MemLp (fun x => inner ℂ u x) 2 μ := hi.continuousLinearMap_comp (innerSL ℂ u)
  have hv : MemLp (fun x => inner ℂ v x) 2 μ := hi.continuousLinearMap_comp (innerSL ℂ v)
  have hInt : Integrable (fun x => inner ℂ u x * inner ℂ v x) μ := hu.integrable_mul hv
  apply Complex.ext
  · change Complex.reCLM (∫ x, inner ℂ u x * inner ℂ v x ∂μ) = 0
    rw [← Complex.reCLM.integral_comp_comm hInt]
    change (∫ x, (inner ℂ u x * inner ℂ v x).re ∂μ) = 0
    simp_rw [Complex.mul_re,std_complex_re_inner,std_complex_im_inner]
    rw [integral_sub (std_complex_real_pair_integrable u v) (std_complex_real_pair_integrable _ _),
      std_complex_real_pair_moment,std_complex_real_pair_moment]
    change (inner ℂ u v).re - (inner ℂ (Complex.I • u) (Complex.I • v)).re = 0
    rw [inner_smul_left,inner_smul_right,Complex.conj_I]
    simp
  · change Complex.imCLM (∫ x, inner ℂ u x * inner ℂ v x ∂μ) = 0
    rw [← Complex.imCLM.integral_comp_comm hInt]
    change (∫ x, (inner ℂ u x * inner ℂ v x).im ∂μ) = 0
    simp_rw [Complex.mul_im,std_complex_re_inner,std_complex_im_inner]
    rw [integral_add (std_complex_real_pair_integrable _ _) (std_complex_real_pair_integrable _ _),
      std_complex_real_pair_moment,std_complex_real_pair_moment]
    change (inner ℂ u (Complex.I • v)).re + (inner ℂ (Complex.I • u) v).re = 0
    rw [inner_smul_left,inner_smul_right,Complex.conj_I]
    simp [Complex.mul_re]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_conj_pair_moment (u v : EuclideanSpace ℂ ι) :
    (∫ x, conj (inner ℂ u x) * inner ℂ v x ∂(stdGaussian (EuclideanSpace ℂ ι))) =
      2 * inner ℂ v u := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  have hi : MemLp (id : EuclideanSpace ℂ ι → _) 2 μ := IsGaussian.memLp_two_id
  have hu : MemLp (fun x => inner ℂ u x) 2 μ := hi.continuousLinearMap_comp (innerSL ℂ u)
  have hv : MemLp (fun x => inner ℂ v x) 2 μ := hi.continuousLinearMap_comp (innerSL ℂ v)
  have hu' : MemLp (fun x => conj (inner ℂ u x)) 2 μ :=
    hu.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hInt : Integrable (fun x => conj (inner ℂ u x)*inner ℂ v x) μ := hu'.integrable_mul hv
  apply Complex.ext
  · change Complex.reCLM (∫ x, conj (inner ℂ u x)*inner ℂ v x ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hInt]
    change (∫ x, (conj (inner ℂ u x)*inner ℂ v x).re ∂μ) = _
    simp_rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,
      std_complex_re_inner,std_complex_im_inner]
    rw [integral_add (std_complex_real_pair_integrable _ _) (std_complex_real_pair_integrable _ _),
      std_complex_real_pair_moment,std_complex_real_pair_moment]
    change (inner ℂ u v).re + (inner ℂ (Complex.I • u) (Complex.I • v)).re = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_I]
    simp [Complex.mul_re,two_mul]
    change (inner ℂ u v).re + (inner ℂ u v).re = (inner ℂ v u).re + (inner ℂ v u).re
    rw [show (inner ℂ u v).re=(inner ℂ v u).re from inner_re_symm (𝕜:=ℂ) u v]
  · change Complex.imCLM (∫ x, conj (inner ℂ u x)*inner ℂ v x ∂μ) = _
    rw [← Complex.imCLM.integral_comp_comm hInt]
    change (∫ x, (conj (inner ℂ u x)*inner ℂ v x).im ∂μ) = _
    simp_rw [Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg,
      std_complex_re_inner,std_complex_im_inner]
    rw [integral_sub (std_complex_real_pair_integrable _ _) (std_complex_real_pair_integrable _ _),
      std_complex_real_pair_moment,std_complex_real_pair_moment]
    change (inner ℂ u (Complex.I • v)).re - (inner ℂ (Complex.I • u) v).re = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_I]
    simp [Complex.mul_re,two_mul]
    rw [← std_complex_im_inner v u]
    rw [show (inner ℂ v u).im = -(inner ℂ u v).im from inner_im_symm (𝕜:=ℂ) v u]
    ring

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_proper :
    ProperHilbertGaussian (stdGaussian (EuclideanSpace ℂ ι)) id := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  have hg : HasGaussianLaw (id : EuclideanSpace ℂ ι → _) μ := IsGaussian.hasGaussianLaw_id
  apply finite_gaussian_source_hypotheses id hg
  · intro i
    rw [show (fun x : EuclideanSpace ℂ ι => (id x).ofLp i) =
      fun x => inner ℂ (EuclideanSpace.basisFun ι ℂ i) x from by funext x; exact (EuclideanSpace.basisFun_inner ι ℂ x i).symm]
    change (∫ x, (innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)) (id x) ∂μ)=0
    rw [(innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)).integral_comp_comm (hg.memLp_two.integrable (by norm_num))]
    change (innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)) (∫ x, x ∂stdGaussian (EuclideanSpace ℂ ι))=0
    rw [integral_id_stdGaussian,map_zero]
  · intro i j
    simp_rw [id, ← EuclideanSpace.basisFun_inner]
    exact std_complex_pair_moment _ _

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_covariance_linear (L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (i j : ι) :
    finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) (fun x=>L x) i j =
      2 * inner ℂ (EuclideanSpace.basisFun ι ℂ j) (L (L.adjoint (EuclideanSpace.basisFun ι ℂ i))) := by
  change (∫ x, conj ((L x).ofLp i)*(L x).ofLp j ∂stdGaussian (EuclideanSpace ℂ ι)) = _
  simpa only [ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.basisFun_inner] using
    std_complex_conj_pair_moment (L.adjoint (EuclideanSpace.basisFun ι ℂ i)) (L.adjoint (EuclideanSpace.basisFun ι ℂ j))

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem std_complex_matrix_covariance (W : Matrix ι ι ℂ) :
    finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι))
      (fun x => Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) W x) = (2:ℂ) • (W*star W)ᵀ := by
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) W
  let b := EuclideanSpace.basisFun ι ℂ
  ext i j
  change finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) (fun x=>L x) i j =
    2 * (W*star W) j i
  rw [std_complex_covariance_linear]
  congr 1
  change inner ℂ (b j) (L (L.adjoint (b i))) = _
  have hW : L (L.adjoint (b i)) = Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) (W*star W) (b i) := by
    rw [map_mul,map_star]
    rfl
  rw [hW,EuclideanSpace.basisFun_inner,Matrix.ofLp_toEuclideanCLM]
  have hb : (b i).ofLp = Pi.single i (1:ℂ) := by ext k; simp [b,EuclideanSpace.basisFun_apply,Pi.single_apply]
  rw [hb]
  simp [Matrix.mulVec_single]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem gaussian_realizes_every_psd (K : Matrix ι ι ℂ) (hK : K.PosSemidef) :
    ∃ A : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι,
      ProperHilbertGaussian (stdGaussian (EuclideanSpace ℂ ι)) A ∧
      finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) A = K := by
  let C := Kᵀ
  let hC : C.PosSemidef := hK.transpose
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i=>(Real.sqrt (hC.isHermitian.eigenvalues i/2):ℂ))
  let E : Matrix ι ι ℂ := Matrix.diagonal (fun i=>(hC.isHermitian.eigenvalues i:ℂ))
  let W := U*D
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) W
  have hDstar : star D = D := by
    rw [Matrix.star_eq_conjTranspose,show D=Matrix.diagonal (fun i=>(Real.sqrt (hC.isHermitian.eigenvalues i/2):ℂ)) from rfl,
      Matrix.diagonal_conjTranspose]
    simp
  have hD2 : D*D = (1/2:ℂ) • E := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
    congr 1
    funext i
    change (Real.sqrt (hC.isHermitian.eigenvalues i/2):ℂ)*(Real.sqrt (hC.isHermitian.eigenvalues i/2):ℂ) =
      (1/2:ℂ)*(hC.isHermitian.eigenvalues i:ℂ)
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (div_nonneg (hC.eigenvalues_nonneg i) (by norm_num) : 0 ≤ hC.isHermitian.eigenvalues i/2)]
    push_cast
    ring
  have hCspec : C = U*E*star U := hC.isHermitian.spectral_theorem
  have hW : W*star W = (1/2:ℂ) • C := by
    unfold W
    rw [Matrix.star_mul,hDstar,mul_assoc U D,← mul_assoc D D,hD2,Matrix.smul_mul,Matrix.mul_smul,hCspec,mul_assoc]
  refine ⟨fun x=>L x,proper_gaussian_linear_map std_complex_proper L,?_⟩
  change finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) (fun x=>Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ) W x) = K
  rw [std_complex_matrix_covariance,hW,Matrix.transpose_smul,smul_smul]
  norm_num [C]

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversal_actual_gaussian_realization {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ ι) (hA : ProperHilbertGaussian μ A)
    (hD : edgeDisjointCycleSystem (finiteRowCovariance μ A))
    (S : Set (Finset (Equiv.Perm ι))) :
    ∃ B : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι,
      ProperHilbertGaussian (stdGaussian (EuclideanSpace ℂ ι)) B ∧
      finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) B =
        cycleReversedMatrix (finiteRowCovariance μ A) S ∧
      finiteIntensityLaw (stdGaussian (EuclideanSpace ℂ ι)) B = finiteIntensityLaw μ A := by
  let K := finiteRowCovariance μ A
  have hK : K.PosSemidef := finite_row_cov_psd A hA.memLp
  obtain ⟨B,hB,hcov⟩ := gaussian_realizes_every_psd
    (cycleReversedMatrix K S) (cycle_reversed_psd K hK hD S)
  refine ⟨B,hB,hcov,?_⟩
  apply (finite_joint_gaussian_law_iff_minors B A hB hA).mpr
  intro C
  rw [hcov]
  exact cycle_reversed_principal_minors K hK.isHermitian hD S C

end StandardComplexGaussian

/-- Math Workspace anchor: h-e8b901f26bf398b9。实际边互斥循环反向及真实Gaussian可实现性。 -/
theorem cycle_reversal_nonreal_choices_distinct (K : Matrix ι ι ℂ)
    (hD : edgeDisjointCycleSystem K)
    (S T : Set (Finset (Equiv.Perm ι))) (c : Equiv.Perm ι)
    (hc : supportedLongCycle K c)
    (hImag : (cycleMatrixProduct K c).im ≠ 0)
    (hs : unorientedCycle c ∈ S) (ht : unorientedCycle c ∉ T) :
    ¬ ∃ d : ι → ℂ, (∀ i, ‖d i‖=1) ∧
      finiteDiagonalGauge d (cycleReversedMatrix K S) = cycleReversedMatrix K T := by
  rintro ⟨d,hd,he⟩
  have hp := cycle_matrix_product_gauge (cycleReversedMatrix K S) c d hd
  rw [he,cycle_reversed_product K hD T c hc,cycle_reversed_product K hD S c hc,if_pos hs,if_neg ht] at hp
  have hi := congrArg Complex.im hp
  rw [Complex.conj_im] at hi
  apply hImag
  linarith

end MathLibrary.OpticalCoherence
