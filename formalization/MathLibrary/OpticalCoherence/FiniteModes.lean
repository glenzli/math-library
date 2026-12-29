import MathLibrary.OpticalCoherence.FirstOrder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Filter
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

universe u v w x

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : Type v} {m : Type w} {l : Type x}

def gram (A : n → E) : Matrix n n ℂ := Matrix.of fun i j => inner ℂ (A i) (A j)

def mix [Fintype n] (A : n → E) (N : Matrix n m ℂ) (j : m) : E :=
  ∑ i, N i j • A i

theorem gram_apply (A : n → E) (i j : n) :
    gram A i j = inner ℂ (A i) (A j) := rfl

theorem gram_hermitian (A : n → E) : (gram A).IsHermitian := by
  ext i j
  exact inner_conj_symm (A i) (A j)

theorem gram_mix [Fintype n] (A : n → E) (N : Matrix n m ℂ) :
    gram (mix A N) = Nᴴ * gram A * N := by
  ext a b
  simp only [gram_apply, mix, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gram_quadratic [Fintype n] (A : n → E) (c : n → ℂ) :
    dotProduct (star c) ((gram A).mulVec c) =
      (‖∑ i, c i • A i‖ ^ 2 : ℝ) := by
  have he : inner ℂ (∑ i, c i • A i) (∑ i, c i • A i) =
      ((‖∑ i, c i • A i‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, c i • A i))
  rw [← he]
  simp only [Matrix.mulVec, dotProduct, gram_apply, Pi.star_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, starRingEnd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gram_posSemidef [Fintype n] (A : n → E) : (gram A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gram_hermitian A, fun c => ?_⟩
  rw [gram_quadratic, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

theorem mix_mix [Fintype n] [Fintype m] (A : n → E) (N : Matrix n m ℂ) (P : Matrix m l ℂ) :
    mix (mix A N) P = mix A (N * P) := by
  funext a
  simp only [mix, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem mix_one [Fintype n] [DecidableEq n] (A : n → E) :
    mix A (1 : Matrix n n ℂ) = A := by
  funext j
  simp [mix, Matrix.one_apply, ite_smul, Finset.sum_ite_eq']

abbrev ModeIndex [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :=
  {i : n // hK.eigenvalues i ≠ 0}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def coherence (μ : Measure Ω) (A : n → Ω → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => cross μ (A i) (A j)

theorem coherence_eq_gram {A : n → Ω → ℂ} (hA : ∀ i, MemLp (A i) 2 μ) :
    coherence μ A = gram (fun i => (hA i).toLp (A i)) := by
  ext i j
  exact cross_eq_inner (hA i) (hA j)

private theorem lp_sum_ae [Fintype n] (F : n → Lp ℂ 2 μ) :
    (fun x => (∑ i, F i : Lp ℂ 2 μ) x) =ᶠ[ae μ] fun x => ∑ i, F i x := by
  classical
  have aux (s : Finset n) :
      (fun x => (∑ i ∈ s, F i : Lp ℂ 2 μ) x) =ᶠ[ae μ] fun x => ∑ i ∈ s, F i x := by
    induction s using Finset.induction_on with
    | empty => simpa using (Lp.coeFn_zero ℂ 2 μ)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j), ih] with x hx hy
      simp only [hx, Pi.add_apply, hy]
  exact aux Finset.univ

theorem lp_mix_ae [Fintype n] (A : n → Lp ℂ 2 μ) (N : Matrix n m ℂ) (j : m) :
    (fun x => mix A N j x) =ᶠ[ae μ] fun x => ∑ i, N i j * A i x := by
  have he (i : n) : (fun x => (N i j • A i) x) =ᶠ[ae μ] fun x => N i j * A i x := by
    simpa only [Pi.smul_apply, smul_eq_mul] using (Lp.coeFn_smul (N i j) (A i))
  have ha : ∀ᵐ x ∂μ, ∀ i : n, (N i j • A i) x = N i j * A i x := ae_all_iff.mpr he
  filter_upwards [lp_sum_ae (fun i => N i j • A i), ha] with x hx hy
  simp only [mix, hx, hy]

/-- Math Workspace anchor: h-8e35cd8824fb3075。实际相干矩阵、二次型和对角。 -/
theorem coherence_quadratic [Fintype n] {A : n → Ω → ℂ}
    (hA : ∀ i, MemLp (A i) 2 μ) (c : n → ℂ) :
    dotProduct (star c) ((coherence μ A).mulVec c) =
        ((intensity μ (fun x => ∑ i, c i * A i x)) : ℂ) ∧
      (coherence μ A).PosSemidef ∧ (∀ i, coherence μ A i i = (intensity μ (A i) : ℂ)) := by
  let F (i : n) := (hA i).toLp (A i)
  let N : Matrix n Unit ℂ := Matrix.of fun i _ => c i
  have he : (fun x => mix F N () x) =ᶠ[ae μ] fun x => ∑ i, c i * A i x := by
    have hr : ∀ᵐ x ∂μ, ∀ i : n, F i x = A i x := ae_all_iff.mpr (fun i => (hA i).coeFn_toLp)
    filter_upwards [lp_mix_ae F N (), hr] with x hx hy
    simp only [hx, N, Matrix.of_apply, hy]
  have hi : intensity μ (fun x => ∑ i, c i * A i x) = ‖mix F N ()‖ ^ 2 := by
    calc
      _ = intensity μ ((mix F N () : Lp ℂ 2 μ) : Ω → ℂ) :=
        integral_congr_ae (he.symm.mono fun x hx => by rw [hx])
      _ = _ := by
        rw [intensity_eq_norm_sq (Lp.memLp (mix F N ())), Lp.toLp_coeFn]
  refine ⟨?_, ?_, ?_⟩
  · rw [coherence_eq_gram hA, gram_quadratic, hi]
    rfl
  · rw [coherence_eq_gram hA]
    exact gram_posSemidef _
  · exact fun i => cross_self _

theorem coherence_lp_mix [Fintype n] (A : n → Lp ℂ 2 μ) (N : Matrix n m ℂ) :
    coherence μ (fun j x => ∑ i, N i j * A i x) = Nᴴ * gram A * N := by
  rw [← gram_mix]
  ext j k
  have hA (j : m) := lp_mix_ae A N j
  calc
    _ = cross μ ((mix A N j : Lp ℂ 2 μ) : Ω → ℂ) ((mix A N k : Lp ℂ 2 μ) : Ω → ℂ) := by
      apply integral_congr_ae
      filter_upwards [hA j, hA k] with x hx hy
      simp only [← hx, ← hy]
    _ = _ := by
      rw [gram_apply, cross_eq_inner (Lp.memLp _) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

theorem rank_le_shape_count [Fintype n] [Fintype m] (Z : m → E) (B : Matrix m n ℂ) :
    (gram (mix Z B)).rank ≤ Fintype.card m := by
  rw [gram_mix, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Math Workspace anchor: h-12094d9db3a21cb2。确定形状数的下界。 -/
theorem rank_le_shape_count_ae [Fintype n] [Fintype m]
    (Z : m → Lp ℂ 2 μ) (B : Matrix m n ℂ) (A : n → Ω → ℂ)
    (h : ∀ j, A j =ᵐ[μ] fun x => ∑ i, B i j * Z i x) :
    (coherence μ A).rank ≤ Fintype.card m := by
  have e : coherence μ A = gram (mix Z B) := by
    rw [gram_mix, ← coherence_lp_mix Z B]
    ext j k
    apply integral_congr_ae
    filter_upwards [h j, h k] with x hj hk
    simp only [hj, hk]
  rw [e]
  exact rank_le_shape_count Z B

theorem modes_uncorrelated_and_reconstruct [Fintype n] [DecidableEq n] (A : n → E)
    (U : Matrix.unitaryGroup n ℂ) (lam : n → ℝ)
    (hD : (star (U : Matrix n n ℂ)) * gram A * (U : Matrix n n ℂ) =
      Matrix.diagonal (fun i => (lam i : ℂ))) :
    gram (mix A (U : Matrix n n ℂ)) = Matrix.diagonal (fun i => (lam i : ℂ)) ∧
    (∀ i, lam i = 0 → mix A (U : Matrix n n ℂ) i = 0) ∧
    ∀ j, A j = ∑ i : {i : n // lam i ≠ 0},
      conj ((U : Matrix n n ℂ) j i) • mix A (U : Matrix n n ℂ) i := by
  classical
  have hG : gram (mix A (U : Matrix n n ℂ)) = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [gram_mix]
    exact hD
  have hzero (i : n) (hi : lam i = 0) : mix A (U : Matrix n n ℂ) i = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← gram_apply, hG, Matrix.diagonal_apply_eq, hi, Complex.ofReal_zero]
  refine ⟨hG, hzero, fun j => ?_⟩
  have hmix : A = mix (mix A (U : Matrix n n ℂ)) (star (U : Matrix n n ℂ)) := by
    rw [mix_mix]
    have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
    rw [hU, mix_one]
  calc
    A j = ∑ i : n, conj ((U : Matrix n n ℂ) j i) • mix A (U : Matrix n n ℂ) i := congrFun hmix j
    _ = ∑ i ∈ Finset.univ.filter (fun i => lam i ≠ 0),
        conj ((U : Matrix n n ℂ) j i) • mix A (U : Matrix n n ℂ) i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : lam i = 0
          · simp [hi, hzero i hi]
          · simp [hi]
    _ = _ := Finset.sum_subtype _ (by intro i; simp) _

theorem spectral_modes [Fintype n] [DecidableEq n] (A : n → E) :
    let h := (gram_posSemidef A).isHermitian
    let U := h.eigenvectorUnitary
    let Z := mix A (U : Matrix n n ℂ)
    (∀ i, 0 ≤ h.eigenvalues i) ∧ Fintype.card (ModeIndex h) = (gram A).rank ∧
      (∀ i j, inner ℂ (Z i) (Z j) = if i = j then (h.eigenvalues j : ℂ) else 0) ∧
      (∀ i, h.eigenvalues i = 0 → Z i = 0) ∧
      (∀ j, A j = ∑ i : ModeIndex h, conj ((U : Matrix n n ℂ) j i) • Z i) := by
  classical
  dsimp only
  let h := (gram_posSemidef A).isHermitian
  have HD : star (h.eigenvectorUnitary : Matrix n n ℂ) * gram A *
      (h.eigenvectorUnitary : Matrix n n ℂ) = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    by simpa only [Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨hG, hz, hrec⟩ := modes_uncorrelated_and_reconstruct A h.eigenvectorUnitary h.eigenvalues HD
  refine ⟨(gram_posSemidef A).eigenvalues_nonneg, h.rank_eq_card_non_zero_eigs.symm,
    fun i j => ?_, hz, hrec⟩
  rw [← gram_apply, hG, Matrix.diagonal_apply]
  split <;> rename_i he
  · subst j; rfl
  · rfl


/-- Math Workspace anchor: h-12094d9db3a21cb2。实际随机振幅的模投影与几乎处处重构。 -/
theorem field_modes [Fintype n] [DecidableEq n] (A : n → Ω → ℂ)
    (hA : ∀ i, MemLp (A i) 2 μ) :
    let F (i : n) := (hA i).toLp (A i)
    let h := (gram_posSemidef F).isHermitian
    let U := h.eigenvectorUnitary
    let Z := mix F (U : Matrix n n ℂ)
    Fintype.card (ModeIndex h) = (coherence μ A).rank ∧
    (∀ i : n, (fun x => Z i x) =ᵐ[μ] fun x => ∑ j, (U : Matrix n n ℂ) j i * A j x) ∧
    (∀ i j : n, cross μ ((Z i : Lp ℂ 2 μ) : Ω → ℂ) ((Z j : Lp ℂ 2 μ) : Ω → ℂ) =
       if i = j then (h.eigenvalues j : ℂ) else 0) ∧
    ∀ᵐ x ∂μ, ∀ j, A j x =
        ∑ i : ModeIndex h, conj ((U : Matrix n n ℂ) j i) * Z i x := by
  classical
  let F (i : n) := (hA i).toLp (A i)
  let h := (gram_posSemidef F).isHermitian
  let U := h.eigenvectorUnitary
  let Z := mix F (U : Matrix n n ℂ)
  obtain ⟨_, hcard, hc, _, hr⟩ := spectral_modes F
  have hae : ∀ᵐ x ∂μ, ∀ i, F i x = A i x := ae_all_iff.mpr (fun i => (hA i).coeFn_toLp)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coherence_eq_gram hA]
    exact hcard
  · intro i
    filter_upwards [lp_mix_ae F (U : Matrix n n ℂ) i, hae] with x hx hy
    change Z i x = ∑ j, (U : Matrix n n ℂ) j i * A j x
    simp only [Z, hx, hy]
  · intro i j
    rw [cross_eq_inner (Lp.memLp (Z i)) (Lp.memLp (Z j)), Lp.toLp_coeFn, Lp.toLp_coeFn]
    exact hc i j
  · apply ae_all_iff.mpr
    intro j
    let S (i : ModeIndex h) : Lp ℂ 2 μ := conj ((U : Matrix n n ℂ) j i) • Z i
    have hcoeff : ∀ᵐ x ∂μ, ∀ i : ModeIndex h, S i x = conj ((U : Matrix n n ℂ) j i) * Z i x :=
      ae_all_iff.mpr (fun i => by
        simpa only [S, Pi.smul_apply, smul_eq_mul] using
          Lp.coeFn_smul (conj ((U : Matrix n n ℂ) j i)) (Z i))
    have hrec : F j = ∑ i, S i := hr j
    filter_upwards [hae, lp_sum_ae S, hcoeff] with x hx hy hz
    change A j x = ∑ i : ModeIndex h, conj ((U : Matrix n n ℂ) j i) * Z i x
    rw [← hx j, hrec, hy]
    simp only [hz]

theorem positive_factor [Fintype n] [DecidableEq n] (K : Matrix n n ℂ)
    (hK : K.PosSemidef) : ∃ B : Matrix n n ℂ, K = B * Bᴴ := by
  let U : Matrix n n ℂ := hK.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal fun j => (Real.sqrt (hK.isHermitian.eigenvalues j) : ℂ)
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.conjTranspose_apply, ← starRingEnd_apply]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hDD : D * D = Matrix.diagonal (fun j => (hK.isHermitian.eigenvalues j : ℂ)) := by
    simp only [D, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hK.eigenvalues_nonneg j)]
  refine ⟨U * D, ?_⟩
  calc
    K = U * Matrix.diagonal (fun j => (hK.isHermitian.eigenvalues j : ℂ)) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply] using hK.isHermitian.spectral_theorem
    _ = _ := by rw [← hDD, Matrix.conjTranspose_mul, hD]; simp only [Matrix.mul_assoc]

def finite_amplitude [Fintype n] (B : Matrix n n ℂ) (j : n) : Option n → ℂ
  | none => 0
  | some k => (Real.sqrt (Fintype.card (Option n) : ℝ) : ℂ) * conj (B j k)

/-- Math Workspace anchor: h-12094d9db3a21cb2。任意正半定相干矩阵的真实概率实现。 -/
theorem finite_probability_realization [Fintype n] [DecidableEq n]
    [MeasurableSpace (Option n)] [DiscreteMeasurableSpace (Option n)]
    (K : Matrix n n ℂ) (hK : K.PosSemidef) :
    let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option n))
    IsProbabilityMeasure ν ∧ ∃ A : n → Option n → ℂ,
      (∀ j, MemLp (A j) 2 ν) ∧ coherence ν A = K := by
  classical
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option n))
  letI hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨B, hB⟩ := positive_factor K hK
  let A := finite_amplitude B
  have hA (j : n) : MemLp (A j) 2 ν := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ i, ‖A j i‖) ?_
    exact Eventually.of_forall fun i => Finset.single_le_sum (fun k _ => norm_nonneg (A j k))
      (Finset.mem_univ i)
  refine ⟨hν, A, hA, ?_⟩
  ext i j
  change cross ν (A i) (A j) = K i j
  rw [cross, integral_fintype (cross_integrable (hA i) (hA j)), hB]
  have hmass (x : Option n) : ν.real {x} = (Fintype.card (Option n) : ℝ)⁻¹ := by
    change ((ProbabilityTheory.uniformOn Set.univ) ({x} : Set (Option n))).toReal = _
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  have hcard : 0 < (Fintype.card (Option n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Option n))
  simp only [hmass, Fintype.sum_option, A, finite_amplitude, map_zero, mul_zero, smul_zero,
    zero_add, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d : ℝ := Fintype.card (Option n)
  change ((d⁻¹ : ℝ) : ℂ) * (conj ((Real.sqrt d : ℂ) * conj (B i k)) *
    ((Real.sqrt d : ℂ) * conj (B j k))) = B i k * conj (B j k)
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  dsimp only [d]
  rw [Complex.ofReal_inv]
  have hh : ((Real.sqrt (Fintype.card (Option n) : ℝ)) : ℂ) ^ 2 =
      ((Fintype.card (Option n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hcard.le]
  calc
    _ = ((Fintype.card (Option n) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Fintype.card (Option n) : ℝ) : ℂ) ^ 2) * (B i k * conj (B j k)) := by ring
    _ = _ := by rw [hh, inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt hcard)),
      one_mul]

/-- Math Workspace anchor: h-b438a140b528425a。列增益线性输出的相干矩阵。 -/
theorem coherence_linear_outputs [Fintype n] {A : n → Ω → ℂ}
    (hA : ∀ i, MemLp (A i) 2 μ) (N : Matrix n m ℂ) :
    coherence μ (fun j x => ∑ i, N i j * A i x) = Nᴴ * coherence μ A * N := by
  rw [coherence_eq_gram hA, ← coherence_lp_mix]
  ext j k
  apply integral_congr_ae
  have hh : ∀ᵐ x ∂μ, ∀ i : n, (hA i).toLp (A i) x = A i x :=
    ae_all_iff.mpr (fun i => (hA i).coeFn_toLp)
  filter_upwards [hh] with x hx
  simp only [hx]

end MathLibrary.OpticalCoherence
