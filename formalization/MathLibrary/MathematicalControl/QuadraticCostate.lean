import MathLibrary.MathematicalControl.FiniteHorizonRiccati
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Costates for the finite-horizon quadratic cost

The backward costate is evaluated on the trajectory of a supplied input list.
The stationary lists are precisely those produced by the Riccati feedback.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped Matrix

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (terminal : Matrix (Fin n) (Fin n) ℝ)

/-- The terminal and backward costates along a given input trajectory.
Math Workspace anchor: h-03e48a90b422505a. -/
def finiteQuadraticCostate : List (Fin m → ℝ) → ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | [], _, x => terminal *ᵥ x
  | u :: inputs, k, x =>
    Q k *ᵥ x + Aᵀ *ᵥ finiteQuadraticCostate inputs (k + 1) (A *ᵥ x + B *ᵥ u)

/-- Each input derivative coefficient vanishes along the given trajectory.
Math Workspace anchor: h-68a6f56d707ead94. -/
def finiteQuadraticStationary : List (Fin m → ℝ) → ℕ → (Fin n → ℝ) → Prop
  | [], _, _ => True
  | u :: inputs, k, x =>
    let y := A *ᵥ x + B *ᵥ u
    R k *ᵥ u + Bᵀ *ᵥ finiteQuadraticCostate A B Q terminal inputs (k + 1) y = 0 ∧
      finiteQuadraticStationary inputs (k + 1) y

/-- The bilinear coefficient of the cost under a perturbation of the inputs and initial state.
Math Workspace anchor: h-37cf62e019600b48. -/
def finiteQuadraticVariation : List ((Fin m → ℝ) × (Fin m → ℝ)) → ℕ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | [], _, x, dx => (terminal *ᵥ x) ⬝ᵥ dx
  | (u, du) :: inputs, k, x, dx =>
    (Q k *ᵥ x) ⬝ᵥ dx + (R k *ᵥ u) ⬝ᵥ du +
      finiteQuadraticVariation inputs (k + 1) (A *ᵥ x + B *ᵥ u) (A *ᵥ dx + B *ᵥ du)

/-- The sum of the input costate coefficients paired with the input perturbations.
Math Workspace anchor: h-37cf62e019600b48. -/
def finiteQuadraticAdjointVariation : List ((Fin m → ℝ) × (Fin m → ℝ)) → ℕ → (Fin n → ℝ) → ℝ
  | [], _, _ => 0
  | (u, du) :: inputs, k, x =>
    let y := A *ᵥ x + B *ᵥ u
    (R k *ᵥ u + Bᵀ *ᵥ finiteQuadraticCostate A B Q terminal (inputs.map Prod.fst) (k + 1) y) ⬝ᵥ du +
      finiteQuadraticAdjointVariation inputs (k + 1) y

/-- The state terms cancel recursively, leaving the initial costate and the input residuals.
Math Workspace anchor: h-37cf62e019600b48. -/
theorem finiteQuadraticVariation_eq_costate (inputs : List ((Fin m → ℝ) × (Fin m → ℝ)))
    (k : ℕ) (x dx : Fin n → ℝ) :
    finiteQuadraticVariation A B Q R terminal inputs k x dx =
      (finiteQuadraticCostate A B Q terminal (inputs.map Prod.fst) k x) ⬝ᵥ dx +
        finiteQuadraticAdjointVariation A B Q R terminal inputs k x := by
  induction inputs generalizing k x dx with
  | nil => simp [finiteQuadraticVariation, finiteQuadraticAdjointVariation, finiteQuadraticCostate]
  | cons input inputs ih =>
    rcases input with ⟨u, du⟩
    let p := finiteQuadraticCostate A B Q terminal (inputs.map Prod.fst) (k + 1) (A *ᵥ x + B *ᵥ u)
    have hA : p ⬝ᵥ (A *ᵥ dx) = (Aᵀ *ᵥ p) ⬝ᵥ dx := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    have hB : p ⬝ᵥ (B *ᵥ du) = (Bᵀ *ᵥ p) ⬝ᵥ du := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    simp only [finiteQuadraticVariation, ih, List.map_cons, finiteQuadraticCostate, finiteQuadraticAdjointVariation]
    change (Q k *ᵥ x) ⬝ᵥ dx + (R k *ᵥ u) ⬝ᵥ du +
      (p ⬝ᵥ (A *ᵥ dx + B *ᵥ du) +
        finiteQuadraticAdjointVariation A B Q R terminal inputs (k + 1) (A *ᵥ x + B *ᵥ u)) =
      (Q k *ᵥ x + Aᵀ *ᵥ p) ⬝ᵥ dx +
        ((R k *ᵥ u + Bᵀ *ᵥ p) ⬝ᵥ du +
          finiteQuadraticAdjointVariation A B Q R terminal inputs (k + 1) (A *ᵥ x + B *ᵥ u))
    rw [dotProduct_add, hA, hB, add_dotProduct, add_dotProduct]
    abel

private theorem controlQuadratic_perturbation {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (h : M.IsHermitian) (x dx : Fin d → ℝ) (t : ℝ) :
    controlQuadratic M (x + t • dx) = controlQuadratic M x +
      t * (2 * ((M *ᵥ x) ⬝ᵥ dx)) + t ^ 2 * controlQuadratic M dx := by
  have ht : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hx : x ⬝ᵥ (M *ᵥ dx) = (M *ᵥ x) ⬝ᵥ dx := by
    rw [Matrix.dotProduct_mulVec, ← ht, Matrix.vecMul_transpose, ht]
  rw [dotProduct_comm (M *ᵥ x) dx] at hx ⊢
  simp only [controlQuadratic, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hx]
  ring

private theorem finiteQuadraticCost_perturbation (inputs : List ((Fin m → ℝ) × (Fin m → ℝ)))
    (k : ℕ) (x dx : Fin n → ℝ) (t : ℝ) (hf : terminal.IsHermitian)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).IsHermitian)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).IsHermitian) :
    finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + t • v.2) k (x + t • dx) =
      finiteQuadraticCost A B Q R terminal (inputs.map Prod.fst) k x +
        t * (2 * finiteQuadraticVariation A B Q R terminal inputs k x dx) +
        t ^ 2 * finiteQuadraticCost A B Q R terminal (inputs.map Prod.snd) k dx := by
  induction inputs generalizing k x dx with
  | nil => exact controlQuadratic_perturbation terminal hf x dx t
  | cons input inputs ih =>
    rcases input with ⟨u, du⟩
    have hQ' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (Q j).IsHermitian := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (R j).IsHermitian := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have hnext : A *ᵥ (x + t • dx) + B *ᵥ (u + t • du) =
        A *ᵥ x + B *ᵥ u + t • (A *ᵥ dx + B *ᵥ du) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      abel
    simp only [List.map_cons, finiteQuadraticCost, finiteQuadraticVariation]
    rw [hnext, ih (k + 1) (A *ᵥ x + B *ᵥ u) (A *ᵥ dx + B *ᵥ du) hQ' hR',
      controlQuadratic_perturbation (Q k) (hQ k le_rfl (by simp only [List.length_cons]; omega)),
      controlQuadratic_perturbation (R k) (hR k le_rfl (by simp only [List.length_cons]; omega))]
    ring

/-- With fixed initial state, the derivative is twice the pairing with the input costate residuals.
Math Workspace anchor: h-37cf62e019600b48. -/
theorem finiteQuadraticCost_firstVariation (inputs : List ((Fin m → ℝ) × (Fin m → ℝ)))
    (k : ℕ) (x : Fin n → ℝ) (hf : terminal.IsHermitian)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).IsHermitian)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).IsHermitian) :
    HasDerivAt (fun t : ℝ => finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + t • v.2) k x)
      (2 * finiteQuadraticAdjointVariation A B Q R terminal inputs k x) 0 := by
  let c := finiteQuadraticCost A B Q R terminal (inputs.map Prod.fst) k x
  let d := finiteQuadraticAdjointVariation A B Q R terminal inputs k x
  let e := finiteQuadraticCost A B Q R terminal (inputs.map Prod.snd) k 0
  have heq : (fun t : ℝ => finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + t • v.2) k x) =
      fun t => c + t * (2 * d) + t ^ 2 * e := by
    funext t
    have h := finiteQuadraticCost_perturbation A B Q R terminal inputs k x 0 t hf hQ hR
    rw [finiteQuadraticVariation_eq_costate] at h
    simpa only [smul_zero, add_zero, dotProduct_zero, zero_add] using h
  have hlinear : HasDerivAt (fun t : ℝ => t * (2 * d)) (2 * d) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (x := (0 : ℝ))).mul_const (2 * d)
  have hquadratic : HasDerivAt (fun t : ℝ => t ^ 2 * e) 0 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).pow 2).mul_const e
  rw [heq]
  simpa only [zero_add, add_zero] using ((hasDerivAt_const (0 : ℝ) c).add hlinear).add hquadratic

private theorem finiteQuadraticCost_pos_of_nonzero (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).PosDef) :
    0 ≤ finiteQuadraticCost A B Q R terminal inputs k x ∧
    ((∃ u ∈ inputs, u ≠ 0) → 0 < finiteQuadraticCost A B Q R terminal inputs k x) := by
  induction inputs generalizing k x with
  | nil =>
    refine ⟨?_, by simp⟩
    simpa only [finiteQuadraticCost, controlQuadratic, star_trivial] using hf.dotProduct_mulVec_nonneg x
  | cons u inputs ih =>
    have hQ' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (Q j).PosSemidef := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (R j).PosDef := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have htail := ih (k + 1) (A *ᵥ x + B *ᵥ u) hQ' hR'
    have hstate : 0 ≤ controlQuadratic (Q k) x := by
      simpa only [controlQuadratic, star_trivial] using
        (hQ k le_rfl (by simp only [List.length_cons]; omega)).dotProduct_mulVec_nonneg x
    have hinput := hR k le_rfl (by simp only [List.length_cons]; omega)
    have hinput_nonneg : 0 ≤ controlQuadratic (R k) u := by
      simpa only [controlQuadratic, star_trivial] using hinput.posSemidef.dotProduct_mulVec_nonneg u
    simp only [finiteQuadraticCost]
    refine ⟨add_nonneg (add_nonneg hstate hinput_nonneg) htail.1, ?_⟩
    rintro ⟨v, hv, hne⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · have hp : 0 < controlQuadratic (R k) v := by
        simpa only [controlQuadratic, star_trivial] using hinput.dotProduct_mulVec_pos hne
      linarith [htail.1]
    · linarith [htail.2 ⟨v, hmem, hne⟩]

/-- Distinct input paths satisfy the strict convexity inequality along their affine segment.
Math Workspace anchor: h-68a6f56d707ead94. -/
theorem finiteQuadraticCost_strictConvex_along (inputs : List ((Fin m → ℝ) × (Fin m → ℝ)))
    (k : ℕ) (x : Fin n → ℝ) (hf : terminal.PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).PosDef)
    (hne : ∃ u ∈ inputs.map Prod.snd, u ≠ 0) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + t • v.2) k x <
      (1 - t) * finiteQuadraticCost A B Q R terminal (inputs.map Prod.fst) k x +
        t * finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + v.2) k x := by
  let path (s : ℝ) := finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + s • v.2) k x
  let c := finiteQuadraticCost A B Q R terminal (inputs.map Prod.fst) k x
  let d := finiteQuadraticVariation A B Q R terminal inputs k x 0
  let e := finiteQuadraticCost A B Q R terminal (inputs.map Prod.snd) k 0
  have hpath (s : ℝ) : path s = c + s * (2 * d) + s ^ 2 * e := by
    simpa only [path, smul_zero, add_zero] using
      finiteQuadraticCost_perturbation A B Q R terminal inputs k x 0 s hf.1
        (fun j hj hj' => (hQ j hj hj').1) (fun j hj hj' => (hR j hj hj').1)
  have hpos : 0 < e := (finiteQuadraticCost_pos_of_nonzero A B Q R terminal (inputs.map Prod.snd) k 0 hf
    (by simpa only [List.length_map] using hQ) (by simpa only [List.length_map] using hR)).2 hne
  have hlast : path 1 = finiteQuadraticCost A B Q R terminal (inputs.map fun v => v.1 + v.2) k x := by
    simp only [path, one_smul]
  rw [← hlast]
  change path t < (1 - t) * c + t * path 1
  rw [hpath t, hpath 1]
  calc
    _ < c + t * (2 * d) + t ^ 2 * e + t * (1 - t) * e :=
      lt_add_of_pos_right _ (mul_pos (mul_pos ht₀ (sub_pos.mpr ht₁)) hpos)
    _ = _ := by ring

private theorem riccatiStep_costate_form (Q₀ P : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin m) (Fin m) ℝ)
    (hR : R₀.PosDef) (hP : P.PosSemidef) :
    riccatiStep A B Q₀ R₀ P = Q₀ + Aᵀ * P * (A - B * riccatiFeedback A B R₀ P) := by
  let S := riccatiInputWeight B R₀ P
  let K := riccatiFeedback A B R₀ P
  have hS : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (riccatiInputWeight_posDef B hR hP).1
  have hPt : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have ht : Kᵀ * S = Aᵀ * P * B := by
    have h := congrArg Matrix.transpose (riccatiFeedback_equation A B hR hP)
    change (S * K)ᵀ = (Bᵀ * P * A)ᵀ at h
    simpa only [Matrix.transpose_mul, hS, hPt, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  change Q₀ + Aᵀ * P * A - Kᵀ * S * K = Q₀ + Aᵀ * P * (A - B * K)
  rw [ht, Matrix.mul_sub, Matrix.mul_assoc (Aᵀ * P) B K, add_sub_assoc]

private theorem riccatiStep_stationary_iff (P : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin m) (Fin m) ℝ)
    (hR : R₀.PosDef) (hP : P.PosSemidef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    R₀ *ᵥ u + Bᵀ *ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) = 0 ↔
      u = -(riccatiFeedback A B R₀ P *ᵥ x) := by
  let S := riccatiInputWeight B R₀ P
  let K := riccatiFeedback A B R₀ P
  have hK : S * K = Bᵀ * P * A := riccatiFeedback_equation A B hR hP
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (riccatiInputWeight_posDef B hR hP).det_pos.ne'
  have he : R₀ *ᵥ u + Bᵀ *ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) = S *ᵥ (u + K *ᵥ x) := by
    calc
      _ = (R₀ + Bᵀ * P * B) *ᵥ u + (Bᵀ * P * A) *ᵥ x := by
        simp only [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        abel
      _ = _ := by
        rw [← hK, ← Matrix.mulVec_mulVec]
        exact (Matrix.mulVec_add S u (K *ᵥ x)).symm
  change _ = 0 ↔ u = -(K *ᵥ x)
  rw [he]
  constructor
  · intro hu
    have h := congrArg (fun v => S⁻¹ *ᵥ v) hu
    change S⁻¹ *ᵥ (S *ᵥ (u + K *ᵥ x)) = S⁻¹ *ᵥ 0 at h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro h
    simp [h]

private theorem finiteQuadraticStationary_and_costate (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).PosDef) :
    (finiteQuadraticStationary A B Q R terminal inputs k x ↔
      inputs = riccatiOptimalSequence A B Q R terminal inputs.length k x) ∧
    (finiteQuadraticStationary A B Q R terminal inputs k x →
      finiteQuadraticCostate A B Q terminal inputs k x =
        riccatiValueMatrix A B Q R terminal inputs.length k *ᵥ x) := by
  induction inputs generalizing k x with
  | nil => simp [finiteQuadraticStationary, riccatiOptimalSequence, finiteQuadraticCostate, riccatiValueMatrix]
  | cons u inputs ih =>
    let P := riccatiValueMatrix A B Q R terminal inputs.length (k + 1)
    let K := riccatiFeedback A B (R k) P
    let next (v : Fin m → ℝ) := A *ᵥ x + B *ᵥ v
    let tailOptimal (v : Fin m → ℝ) := riccatiOptimalSequence A B Q R terminal inputs.length (k + 1) (next v)
    have hQ' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (Q j).PosSemidef := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : ∀ j, k + 1 ≤ j → j < k + 1 + inputs.length → (R j).PosDef := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have hRk := hR k le_rfl (by simp only [List.length_cons]; omega)
    have hP : P.PosSemidef := riccatiValueMatrix_posSemidef A B Q R terminal inputs.length (k + 1) hf hQ' hR'
    have ht := ih (k + 1) (next u) hQ' hR'
    have hhead (hs : finiteQuadraticStationary A B Q R terminal (u :: inputs) k x) : u = -(K *ᵥ x) := by
      have h := hs.1
      change R k *ᵥ u + Bᵀ *ᵥ finiteQuadraticCostate A B Q terminal inputs (k + 1) (next u) = 0 at h
      rw [ht.2 hs.2] at h
      exact (riccatiStep_stationary_iff A B P (R k) hRk hP x u).mp h
    refine ⟨?_, ?_⟩
    · change finiteQuadraticStationary A B Q R terminal (u :: inputs) k x ↔
        u :: inputs = (-(K *ᵥ x)) :: tailOptimal (-(K *ᵥ x))
      rw [List.cons.injEq]
      constructor
      · intro hs
        have hu := hhead hs
        exact ⟨hu, (ht.1.mp hs.2).trans (congrArg tailOptimal hu)⟩
      · rintro ⟨hu, htail⟩
        have hs := ht.1.mpr (htail.trans (congrArg tailOptimal hu.symm))
        refine ⟨?_, hs⟩
        change R k *ᵥ u + Bᵀ *ᵥ finiteQuadraticCostate A B Q terminal inputs (k + 1) (next u) = 0
        rw [ht.2 hs]
        exact (riccatiStep_stationary_iff A B P (R k) hRk hP x u).mpr hu
    · intro hs
      change Q k *ᵥ x + Aᵀ *ᵥ finiteQuadraticCostate A B Q terminal inputs (k + 1) (next u) =
        riccatiStep A B (Q k) (R k) P *ᵥ x
      have hy : next (-(K *ᵥ x)) = (A - B * K) *ᵥ x := by
        unfold next
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
      rw [ht.2 hs.2, hhead hs, hy, riccatiStep_costate_form A B (Q k) P (R k) hRk hP]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      rfl

/-- The backward costate on the optimal trajectory equals the value matrix times the state.
Math Workspace anchor: h-68a6f56d707ead94. -/
theorem finiteQuadraticCostate_eq_value (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).PosDef)
    (h : inputs = riccatiOptimalSequence A B Q R terminal inputs.length k x) :
    finiteQuadraticCostate A B Q terminal inputs k x =
      riccatiValueMatrix A B Q R terminal inputs.length k *ᵥ x := by
  have hs := finiteQuadraticStationary_and_costate A B Q R terminal inputs k x hf hQ hR
  exact hs.2 (hs.1.mpr h)

/-- The input stationarity equations are equivalent to global optimality at the given horizon.
Math Workspace anchor: h-68a6f56d707ead94. -/
theorem finiteQuadraticStationary_iff_optimal (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + inputs.length → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + inputs.length → (R j).PosDef) :
    finiteQuadraticStationary A B Q R terminal inputs k x ↔
      IsLeast ((fun vs => finiteQuadraticCost A B Q R terminal vs k x) '' {vs | vs.length = inputs.length})
        (finiteQuadraticCost A B Q R terminal inputs k x) := by
  have hs := (finiteQuadraticStationary_and_costate A B Q R terminal inputs k x hf hQ hR).1
  have hvalue := finiteQuadraticCost_isLeast A B Q R terminal inputs.length k x hf hQ hR
  have heq := (finiteQuadraticCost_optimal A B Q R terminal inputs.length k x hf hQ hR inputs rfl).2
  constructor
  · intro h
    rw [heq.mpr (hs.mp h)]
    exact hvalue
  · intro h
    exact hs.mpr (heq.mp (h.unique hvalue))

end

end MathLibrary.MathematicalControl
