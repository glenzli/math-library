import MathLibrary.MathematicalControl.DiscreteReachability
import MathLibrary.MathematicalControl.VariationOfConstants
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.OpenPos

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped BigOperators ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

private abbrev ControlL2 (m : ℕ) (T : ℝ) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc 0 T))

private theorem impulse_entry_continuous (i : Fin n) (j : Fin m) :
    Continuous (fun t => horizonImpulseMatrix A B t i j) := by
  have hΦ : Continuous (fun t : ℝ => exp (t • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  simp only [horizonImpulseMatrix, Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hΦ)).mul continuous_const

private theorem gramian_entry_continuous (i j : Fin n) :
    Continuous (fun t => (horizonImpulseMatrix A B t * (horizonImpulseMatrix A B t)ᴴ) i j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  exact continuous_finset_sum _ fun k _ =>
    (impulse_entry_continuous A B i k).mul (impulse_entry_continuous A B j k)

/-- The adjoint control profile is the transposed impulse response at the remaining time.
Math Workspace anchor: h-387002749da68006 -/
def reachabilityAdjointSignal (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (horizonImpulseMatrix A B (T - s))ᴴ z

/-- The adjoint profile in coordinates uses the input transpose and transposed generator.
Math Workspace anchor: h-387002749da68006 -/
theorem reachabilityAdjointSignal_transpose (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    WithLp.ofLp (reachabilityAdjointSignal A B T z s) =
      Bᵀ *ᵥ (exp ((T - s) • Aᵀ) *ᵥ WithLp.ofLp z) := by
  rw [reachabilityAdjointSignal, Matrix.toLpLin_apply, WithLp.ofLp_toLp, horizonImpulseMatrix,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.mulVec_mulVec]

private theorem reachabilityAdjointSignal_continuous (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (reachabilityAdjointSignal A B T z) := by
  unfold reachabilityAdjointSignal
  simp only [Matrix.toLpLin_apply]
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun j => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_trivial]
  exact continuous_finset_sum _ fun i _ =>
    ((impulse_entry_continuous A B i j).comp (continuous_const.sub continuous_id)).mul continuous_const

private theorem reachabilityAdjointSignal_memLp (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    MemLp (reachabilityAdjointSignal A B T z) 2 (volume.restrict (Ioc 0 T)) := by
  have hc := reachabilityAdjointSignal_continuous A B T z
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn
    (s := Icc (0 : ℝ) T))
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with s hs
  exact hC s ⟨hs.1.le, hs.2⟩

private def horizonAdjointLinear (T : ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ControlL2 m T where
  toFun z := (reachabilityAdjointSignal_memLp A B T z).toLp (reachabilityAdjointSignal A B T z)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(reachabilityAdjointSignal_memLp A B T (x + y)).coeFn_toLp,
      (reachabilityAdjointSignal_memLp A B T x).coeFn_toLp,
      (reachabilityAdjointSignal_memLp A B T y).coeFn_toLp,
      Lp.coeFn_add
        ((reachabilityAdjointSignal_memLp A B T x).toLp (reachabilityAdjointSignal A B T x))
        ((reachabilityAdjointSignal_memLp A B T y).toLp (reachabilityAdjointSignal A B T y))]
      with s hxy hx hy hadd
    rw [hxy, hadd]
    simp only [Pi.add_apply, hx, hy, reachabilityAdjointSignal, map_add]
  map_smul' c z := by
    apply Lp.ext
    filter_upwards [(reachabilityAdjointSignal_memLp A B T (c • z)).coeFn_toLp,
      (reachabilityAdjointSignal_memLp A B T z).coeFn_toLp,
      Lp.coeFn_smul c
        ((reachabilityAdjointSignal_memLp A B T z).toLp (reachabilityAdjointSignal A B T z))]
      with s hcz hz hmul
    rw [RingHom.id_apply, hcz, hmul]
    simp only [Pi.smul_apply, hz, reachabilityAdjointSignal, map_smul]

/-- The finite-horizon displacement operator on the Euclidean-valued Hilbert space of controls.
Math Workspace anchor: h-387002749da68006 -/
def horizonInputOperator (T : ℝ) : ControlL2 m T →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (horizonAdjointLinear A B T).toContinuousLinearMap.adjoint

/-- The adjoint of the displacement operator agrees a.e. with the textbook formula.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonInputOperator_adjoint_ae (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (horizonInputOperator A B T).adjoint z =ᵐ[volume.restrict (Ioc 0 T)]
      reachabilityAdjointSignal A B T z := by
  simpa only [horizonInputOperator, ContinuousLinearMap.adjoint_adjoint] using
    (reachabilityAdjointSignal_memLp A B T z).coeFn_toLp

private theorem profile_inner (T : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    ⟪reachabilityAdjointSignal A B T z s, u⟫_ℝ =
      ⟪z, Matrix.toEuclideanLin (horizonImpulseMatrix A B (T - s)) u⟫_ℝ := by
  rw [reachabilityAdjointSignal, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.adjoint_inner_left (𝕜 := ℝ) _ u z

/-- The Hilbert-space operator is the exact entrywise endpoint integral.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonInputOperator_apply (T : ℝ) (u : ControlL2 m T) :
    WithLp.ofLp (horizonInputOperator A B T u) = horizonDisplacement A B T u := by
  funext i
  let z := EuclideanSpace.single i (1 : ℝ)
  have h := (horizonInputOperator A B T).adjoint_inner_left u z
  have hi : ⟪z, horizonInputOperator A B T u⟫_ℝ = WithLp.ofLp (horizonInputOperator A B T u) i := by
    simpa only [map_one, one_mul] using
      EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (horizonInputOperator A B T u)
  rw [← hi, ← h, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [horizonInputOperator_adjoint_ae A B T z] with s hs
  rw [hs, profile_inner]
  rw [Matrix.toLpLin_apply]
  simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1
    (toLp 2 (horizonImpulseMatrix A B (T - s) *ᵥ WithLp.ofLp (u s)))

private theorem horizonDisplacement_ae (T : ℝ) {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : u =ᵐ[volume.restrict (Ioc 0 T)] v) :
    horizonDisplacement A B T u = horizonDisplacement A B T v := by
  funext i
  apply integral_congr_ae
  filter_upwards [h] with s hs
  rw [hs]

/-- Composing the endpoint operator with its adjoint gives the textbook Gramian exactly.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonInputOperator_gramian (T : ℝ) (hT : 0 ≤ T) :
    (horizonInputOperator A B T).comp (horizonInputOperator A B T).adjoint =
      (horizonGramian A B T).toEuclideanLin.toContinuousLinearMap := by
  ext1 z
  apply WithLp.ofLp_injective
  rw [ContinuousLinearMap.comp_apply, horizonInputOperator_apply,
    horizonDisplacement_ae A B T (horizonInputOperator_adjoint_ae A B T z)]
  funext i
  change (∫ s in Ioc 0 T,
    (horizonImpulseMatrix A B (T - s) *ᵥ WithLp.ofLp (reachabilityAdjointSignal A B T z s)) i) =
    (horizonGramian A B T *ᵥ WithLp.ofLp z) i
  simp only [reachabilityAdjointSignal, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  let f (s : ℝ) := ((horizonImpulseMatrix A B s * (horizonImpulseMatrix A B s)ᴴ) *ᵥ WithLp.ofLp z) i
  change (∫ s in Ioc 0 T, f (T - s)) = _
  rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_comp_sub_left f T, sub_self, sub_zero]
  unfold f
  simp only [Matrix.mulVec, dotProduct, horizonGramian, Matrix.of_apply]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const]
  · exact fun j _ => ((gramian_entry_continuous A B i j).mul continuous_const).intervalIntegrable _ _

/-- Every nonnegative horizon has a positive semidefinite reachability Gramian.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonGramian_posSemidef (T : ℝ) (hT : 0 ≤ T) :
    (horizonGramian A B T).PosSemidef := by
  have hz : horizonGramian A B 0 = 0 := by
    ext i j
    simp [horizonGramian]
  simpa only [hz, sub_zero] using horizonGramian_difference_posSemidef A B 0 T hT

private theorem horizonGramian_adjoint_ker (T : ℝ) (hT : 0 ≤ T) :
    ((horizonGramian A B T).toEuclideanLin.toContinuousLinearMap).adjoint.ker =
      (horizonInputOperator A B T).adjoint.ker := by
  rw [← horizonInputOperator_gramian A B T hT, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.ker_self_comp_adjoint]

private def matrixObservation (z : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanLin (M * B)ᴴ z
      map_add' := fun M N => by
        rw [Matrix.add_mul, Matrix.conjTranspose_add, map_add, LinearMap.add_apply]
      map_smul' := fun c M => by
        rw [Matrix.smul_mul, Matrix.conjTranspose_smul, star_trivial, map_smul, LinearMap.smul_apply]
        rfl }

private theorem zero_powers_of_observation_zero {T : ℝ} (hT : 0 < T)
    (L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ t ∈ Ioo 0 T, L (exp (t • A)) = 0) (k : ℕ) : L (A ^ k) = 0 := by
  have hz (j : ℕ) : EqOn (fun t : ℝ => L (A ^ j * exp (t • A))) 0 (Ioo 0 T) := by
    induction j with
    | zero =>
      intro t ht
      simpa using h t ht
    | succ j ih =>
      intro t ht
      have hd := L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' A t).const_mul (A ^ j))
      have hm : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T := isOpen_Ioo.mem_nhds ht
      have hsame : (fun s : ℝ => L (A ^ j * exp (s • A))) =ᶠ[𝓝 t] (fun _ => 0) :=
        hm.mono ih
      have hd0 := (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin m))).congr_of_eventuallyEq hsame
      simpa only [pow_succ, Matrix.mul_assoc] using hd.unique hd0
  have hΦ : Continuous (fun t : ℝ => exp (t • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hz0 := (hz k).closure (L.continuous.comp (continuous_const.mul hΦ)) continuous_const
  rw [closure_Ioo hT.ne] at hz0
  simpa using hz0 (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)

private theorem observation_zero_of_finite_powers (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ k < n, L (A ^ k) = 0) (t : ℝ) : L (exp (t • A)) = 0 := by
  have hpow (k : ℕ) : L (A ^ k) = 0 := by
    let p : Polynomial ℝ := Polynomial.X ^ k %ₘ A.charpoly
    have hne : A.charpoly ≠ 1 := by
      intro he
      have hdeg : A.charpoly.natDegree = n := by simpa only [Fintype.card_fin] using A.charpoly_natDegree_eq_dim
      rw [he, Polynomial.natDegree_one] at hdeg
      exact hn.ne' hdeg.symm
    have hdeg : p.natDegree < n := by
      simpa only [p, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
        Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) A.charpoly_monic hne
    have heval : Polynomial.aeval A p = A ^ k := by
      simpa only [map_pow, Polynomial.aeval_X] using
        Polynomial.aeval_modByMonic_eq_self_of_root (p := Polynomial.X ^ k) A.aeval_self_charpoly
    rw [← heval, Polynomial.aeval_eq_sum_range' hdeg, map_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [map_smul, h j (Finset.mem_range.mp hj), smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ,
    L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A))]
  simp only [smul_pow, map_smul, hpow, smul_zero, tsum_zero]

private theorem horizonAdjoint_zero_iff (hn : 0 < n) (T : ℝ) (hT : 0 < T)
    (z : EuclideanSpace ℝ (Fin n)) :
    (horizonInputOperator A B T).adjoint z = 0 ↔
      ∀ k < n, matrixObservation B z (A ^ k) = 0 := by
  constructor
  · intro h
    have ha := horizonInputOperator_adjoint_ae A B T z
    rw [h] at ha
    have hzero := (ha.symm.trans (Lp.coeFn_zero _ _ _) :
      reachabilityAdjointSignal A B T z =ᵐ[volume.restrict (Ioc 0 T)] 0)
    have hs := Measure.eqOn_Ioc_of_ae_eq volume hzero
      (reachabilityAdjointSignal_continuous A B T z).continuousOn continuousOn_const
    refine fun k _ => zero_powers_of_observation_zero A hT (matrixObservation B z) ?_ k
    intro t ht
    have hmem : T - t ∈ Ioc 0 T := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩
    simpa only [reachabilityAdjointSignal, sub_sub_cancel] using hs hmem
  · intro h
    apply Lp.ext
    filter_upwards [horizonInputOperator_adjoint_ae A B T z,
      (Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin m)) (p := 2)
        (μ := volume.restrict (Ioc 0 T)))] with s hs hz
    rw [hs, hz]
    exact observation_zero_of_finite_powers A hn (matrixObservation B z) h (T - s)

private theorem blockAdjoint_zero_iff (z : EuclideanSpace ℝ (Fin n)) :
    (reachabilityMatrix A B n).toEuclideanLin.adjoint z = 0 ↔
      ∀ k < n, matrixObservation B z (A ^ k) = 0 := by
  let M := reachabilityMatrix A B n
  have he : M.toEuclideanLin.adjoint z = Mᴴ.toEuclideanLin z :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) => L z)
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) M).symm
  constructor
  · intro h k hk
    apply WithLp.ofLp_injective
    funext j
    exact congrArg (fun w : EuclideanSpace ℝ (Fin n × Fin m) => WithLp.ofLp w (⟨k, hk⟩, j)) (he.symm.trans h)
  · intro h
    refine he.trans ?_
    apply WithLp.ofLp_injective
    funext col
    exact congrArg (fun w : EuclideanSpace ℝ (Fin m) => WithLp.ofLp w col.2) (h col.1 col.1.isLt)

private theorem horizonGramian_range_eq_block (hn : 0 < n) (T : ℝ) (hT : 0 < T) :
    (horizonGramian A B T).toEuclideanLin.range = (reachabilityMatrix A B n).toEuclideanLin.range := by
  let W := horizonInputOperator A B T
  let G := (horizonGramian A B T).toEuclideanLin.toContinuousLinearMap
  let C := (reachabilityMatrix A B n).toEuclideanLin.toContinuousLinearMap
  have hker : G.adjoint.ker = C.adjoint.ker := by
    rw [horizonGramian_adjoint_ker A B T hT.le]
    ext z
    change W.adjoint z = 0 ↔ (reachabilityMatrix A B n).toEuclideanLin.adjoint z = 0
    exact (horizonAdjoint_zero_iff A B hn T hT z).trans (blockAdjoint_zero_iff A B z).symm
  have horth : G.rangeᗮ = C.rangeᗮ := G.orthogonal_range.trans (hker.trans C.orthogonal_range.symm)
  have he := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => Sᗮ) horth
  simpa only [Submodule.orthogonal_orthogonal] using he

/-- Endpoints attained by actual square-integrable controls and absolutely continuous solutions.
Math Workspace anchor: h-387002749da68006 -/
def continuousReachable (T : ℝ) (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { y | ∃ (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → Fin n → ℝ),
    MemLp u 2 (volume.restrict (Ioc 0 T)) ∧ IsContinuousControlSolution A B T x₀ u x ∧ x T = y }

private theorem continuousReachable_operator_range (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ) :
    continuousReachable A B T x₀ =
      Set.range (fun u : ControlL2 m T => exp (T • A) *ᵥ x₀ + WithLp.ofLp (horizonInputOperator A B T u)) := by
  have ht : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  ext y
  constructor
  · rintro ⟨u, x, hu, hx, rfl⟩
    refine ⟨hu.toLp u, ?_⟩
    change exp (T • A) *ᵥ x₀ + WithLp.ofLp (horizonInputOperator A B T (hu.toLp u)) = x T
    rw [horizonInputOperator_apply, horizonDisplacement_ae A B T hu.coeFn_toLp,
      continuousControlState_unique A B T hT x₀ u hu x hx ht,
      continuousControlState_formula A B T hT x₀ u hu T ht]
  · rintro ⟨u, rfl⟩
    have hu := Lp.memLp u
    refine ⟨u, continuousControlState A B x₀ u, hu,
      continuousControlState_solves A B T hT x₀ u hu, ?_⟩
    change continuousControlState A B x₀ u T = exp (T • A) *ᵥ x₀ +
      WithLp.ofLp (horizonInputOperator A B T u)
    rw [continuousControlState_formula A B T hT x₀ u hu T ht,
      horizonInputOperator_apply]

/-- The attainable endpoints are the free endpoint plus the range of the Gramian.
Math Workspace anchor: h-387002749da68006 -/
theorem continuousReachable_eq_gramian_range (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ) :
    continuousReachable A B T x₀ =
      Set.range (fun z => exp (T • A) *ᵥ x₀ + horizonGramian A B T *ᵥ z) := by
  let W := horizonInputOperator A B T
  let G := (horizonGramian A B T).toEuclideanLin.toContinuousLinearMap
  have hrange : G.range = W.range := by
    have horth : G.rangeᗮ = W.rangeᗮ := G.orthogonal_range.trans
      ((horizonGramian_adjoint_ker A B T hT).trans W.orthogonal_range.symm)
    have he := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => Sᗮ) horth
    simpa only [Submodule.orthogonal_orthogonal] using he
  rw [continuousReachable_operator_range A B T hT]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    have hw : W u ∈ G.range := hrange ▸ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hw
    exact ⟨WithLp.ofLp z, congrArg (fun v => exp (T • A) *ᵥ x₀ + WithLp.ofLp v) hz⟩
  · rintro ⟨z, rfl⟩
    have hg : G (toLp 2 z) ∈ W.range := hrange ▸ ⟨toLp 2 z, rfl⟩
    obtain ⟨u, hu⟩ := hg
    exact ⟨u, congrArg (fun v => exp (T • A) *ᵥ x₀ + WithLp.ofLp v) hu⟩

/-- For every positive horizon, the attainable directions are the span of the first n input blocks.
Math Workspace anchor: h-387002749da68006 -/
theorem continuousReachable_eq_block_range (hn : 0 < n) (T : ℝ) (hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    continuousReachable A B T x₀ =
      Set.range (fun v => exp (T • A) *ᵥ x₀ + reachabilityMatrix A B n *ᵥ v) := by
  let G := (horizonGramian A B T).toEuclideanLin
  let C := (reachabilityMatrix A B n).toEuclideanLin
  have hrange : G.range = C.range := horizonGramian_range_eq_block A B hn T hT
  rw [continuousReachable_eq_gramian_range A B T hT.le]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have hg : G (toLp 2 z) ∈ C.range := hrange ▸ ⟨toLp 2 z, rfl⟩
    obtain ⟨v, hv⟩ := hg
    exact ⟨WithLp.ofLp v, congrArg (fun a => exp (T • A) *ᵥ x₀ + WithLp.ofLp a) hv⟩
  · rintro ⟨v, rfl⟩
    have hc : C (toLp 2 v) ∈ G.range := hrange ▸ ⟨toLp 2 v, rfl⟩
    obtain ⟨z, hz⟩ := hc
    exact ⟨WithLp.ofLp z, congrArg (fun a => exp (T • A) *ᵥ x₀ + WithLp.ofLp a) hz⟩

private theorem gramian_quadratic_form (T : ℝ) (hT : 0 ≤ T) (z : Fin n → ℝ) :
    star z ⬝ᵥ (horizonGramian A B T *ᵥ z) =
      ‖(horizonInputOperator A B T).adjoint (toLp 2 z)‖ ^ 2 := by
  let v := toLp 2 z
  let W := horizonInputOperator A B T
  let G := (horizonGramian A B T).toEuclideanLin.toContinuousLinearMap
  have hinner : ⟪v, G v⟫_ℝ = star z ⬝ᵥ (horizonGramian A B T *ᵥ z) :=
    (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) v (G v)).trans (dotProduct_comm _ _)
  rw [← hinner]
  have hG : W.comp W.adjoint = G := horizonInputOperator_gramian A B T hT
  rw [← hG, ContinuousLinearMap.comp_apply, ← W.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- The reachability Gramian is positive definite exactly when the n-block matrix has full rank.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonGramian_posDef_iff_rank (hn : 0 < n) (T : ℝ) (hT : 0 < T) :
    (horizonGramian A B T).PosDef ↔ (reachabilityMatrix A B n).rank = n := by
  let W := horizonInputOperator A B T
  let G := (horizonGramian A B T).toEuclideanLin.toContinuousLinearMap
  let C := (reachabilityMatrix A B n).toEuclideanLin
  have horth : W.adjoint.ker = G.rangeᗮ :=
    (horizonGramian_adjoint_ker A B T hT.le).symm.trans G.orthogonal_range.symm
  have hrange : G.range = C.range := horizonGramian_range_eq_block A B hn T hT
  have hrank : (reachabilityMatrix A B n).rank = Module.finrank ℝ C.range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n × Fin m) ℝ).toBasis]
    rfl
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  constructor
  · intro hpos
    have hk : W.adjoint.ker = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      change W.adjoint z = 0 at hz
      by_contra hnz
      have hne : WithLp.ofLp z ≠ 0 := fun h => hnz (WithLp.ofLp_injective 2 h)
      have hp := hpos.dotProduct_mulVec_pos hne
      rw [gramian_quadratic_form A B T hT.le] at hp
      change 0 < ‖W.adjoint z‖ ^ 2 at hp
      simp [hz] at hp
    rw [horth, hrange, Submodule.orthogonal_eq_bot_iff] at hk
    rw [hrank, hk, finrank_top, hdim]
  · intro hfull
    have hc : C.range = ⊤ := Submodule.eq_top_of_finrank_eq (hrank ▸ hfull.trans hdim.symm)
    have hk : W.adjoint.ker = ⊥ := by rw [horth, hrange, hc, Submodule.top_orthogonal_eq_bot]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (horizonGramian_posSemidef A B T hT.le).1 ?_
    intro z hz
    rw [gramian_quadratic_form A B T hT.le]
    have hne : W.adjoint (toLp 2 z) ≠ 0 := by
      intro he
      have hm : toLp 2 z ∈ W.adjoint.ker := he
      rw [hk, Submodule.mem_bot] at hm
      exact hz (WithLp.toLp_injective 2 hm)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- With no input channels the reachability Gramian vanishes.
Math Workspace anchor: h-387002749da68006 -/
theorem horizonGramian_no_inputs (B : Matrix (Fin n) (Fin 0) ℝ) (T : ℝ) :
    horizonGramian A B T = 0 := by
  ext i j
  simp [horizonGramian, Matrix.mul_apply]

/-- At a zero horizon the only attainable endpoint is the initial state.
Math Workspace anchor: h-387002749da68006 -/
theorem continuousReachable_zero_horizon (x₀ : Fin n → ℝ) :
    continuousReachable A B 0 x₀ = {x₀} := by
  have hz : horizonGramian A B 0 = 0 := by
    ext i j
    simp [horizonGramian]
  rw [continuousReachable_eq_gramian_range A B 0 le_rfl x₀]
  simp [hz]

end

end MathLibrary.MathematicalControl
