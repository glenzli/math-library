import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyRemainderGlobal
import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyDerivativeAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set MathLibrary.Analysis.Whitney
open scoped Asymptotics ContDiff Topology ENNReal

/-- Uniform compatibility implies the local little-o remainder for the actual
glued candidate, including its highest prescribed derivative. -/
theorem gluedJet_remainder_isLittleO_on {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (m : ℕ) (f : ℕ → ℝ → ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1)
    (hCompatible : Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {p : ℝ} (hp : p ∈ E) {j : ℕ} (hj : j ≤ m) :
    (fun x => gluedJet m j E f χ a b x - jetTaylor m j f p x)
      =o[𝓝 p] (fun x => (x - p) ^ (m - j)) := by
  obtain ⟨C, hC, hQuant⟩ :=
    exists_abs_gluedJet_sub_jetTaylor_le_modulus m hχ hLeft hRight
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let K := C * (4 : ℝ) ^ (m - j)
  have hK : 0 < K := by dsimp [K]; positivity
  have hSmall : 0 < ε / K := div_pos hε hK
  obtain ⟨δ, hδ, hSmallPairs⟩ :=
    jetRemainderModulus_tendsto_zero_iff.mp hCompatible (ε / K) hSmall
  filter_upwards [Metric.ball_mem_nhds p (div_pos hδ (by norm_num : (0 : ℝ) < 4))] with x hx
  let R := 4 * |x - p|
  have hRadius : R ≤ δ := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hx
    dsimp [R]
    linarith only [h]
  have hMod : jetRemainderModulus m E f R ≤ ENNReal.ofReal (ε / K) := by
    apply jetRemainderModulus_le_iff.mpr
    intro u hu v hv k hk hDistance hWithin
    apply ENNReal.ofReal_le_ofReal
    unfold jetRemainderRatio
    exact (div_le_iff₀ (pow_pos hDistance _)).mpr
      (hSmallPairs u hu v hv k hk hDistance (hWithin.trans hRadius))
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMod
  have hReal : (jetRemainderModulus m E f R).toReal ≤ ε / K := by
    simpa only [ENNReal.toReal_ofReal hSmall.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMod
  simp only [Real.norm_eq_abs, abs_pow]
  have hCancel : K * (ε / K) = ε := by field_simp
  calc
    _ ≤ C * (jetRemainderModulus m E f R).toReal * R ^ (m - j) := hQuant hE ha hb f hj hp hFinite
    _ ≤ C * (ε / K) * R ^ (m - j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hReal hC.le) (by dsimp [R]; positivity)
    _ = K * (ε / K) * |x - p| ^ (m - j) := by
      dsimp [K, R]
      rw [mul_pow]
      ring
    _ = _ := by rw [hCancel]

/-- The actual construction realizes all derivatives on the compact set and is
smooth throughout its open complement.

Math Workspace anchor: h-b2b509b239a00aec
-/
theorem contDiff_gluedJet_of_tendsto_zero {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (m : ℕ) (f : ℕ → ℝ → ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1)
    (hCompatible : Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ContDiff ℝ (m : ℕ) (gluedJet m 0 E f χ a b) ∧
      (∀ j ≤ m, EqOn (iteratedDeriv j (gluedJet m 0 E f χ a b)) (f j) E) ∧
      ContDiffOn ℝ ∞ (gluedJet m 0 E f χ a b) Eᶜ := by
  let G := fun j => gluedJet m j E f χ a b
  obtain ⟨hDifferentiable, hJets⟩ :=
    contDiff_and_eqOn_iteratedDeriv_of_jet_tower (E := E) (f := f) (G := G)
      (fun j _ => gluedJet_eqOn_set m j f χ a b)
      (fun p hp j hj => gluedJet_remainder_isLittleO_on hE ha hb m f hχ hLeft hRight hCompatible hp hj)
      (fun p hp j hj => continuousAt_gluedJet_off hE ha hb hp m f hχ hj)
      (fun p hp j hj => hasDerivAt_gluedJet_off hE ha hb hp m f hχ hj)
  exact ⟨hDifferentiable, hJets, contDiffOn_gluedJet_off hE ha hb m f hχ⟩

/-- Every actual derivative of the extension through order `m` is the
corresponding piecewise candidate at every point. -/
theorem iteratedDeriv_gluedJet_eq_of_tendsto_zero {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (m : ℕ) (f : ℕ → ℝ → ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hLeft : ∀ t ≤ (1 / 4 : ℝ), χ t = 0) (hRight : ∀ t ≥ (3 / 4 : ℝ), χ t = 1)
    (hCompatible : Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {j : ℕ} (hj : j ≤ m) :
    iteratedDeriv j (gluedJet m 0 E f χ a b) = gluedJet m j E f χ a b := by
  funext x
  by_cases hx : x ∈ E
  · exact ((contDiff_gluedJet_of_tendsto_zero hE ha hb m f hχ hLeft hRight hCompatible).2.1
      j hj hx).trans (gluedJet_eqOn_set m j f χ a b hx).symm
  · obtain ⟨F, _, hLocal⟩ := gluedJet_locally_iteratedDeriv_of_notMem hE ha hb hx m f hχ
    have hNear : gluedJet m 0 E f χ a b =ᶠ[𝓝 x] F := by
      simpa only [iteratedDeriv_zero] using hLocal 0 (Nat.zero_le m)
    exact (hNear.iteratedDeriv_eq j).trans (hLocal j hj).eq_of_nhds.symm

/-- A fixed smooth cutoff with the two plateau thresholds used in the gap construction. -/
noncomputable def whitneyTransition (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1 / 2)

/-- The cutoff is smooth, stays in the unit interval, and has the two required plateaus. -/
theorem whitneyTransition_spec :
    ContDiff ℝ ∞ whitneyTransition ∧ (∀ t, whitneyTransition t ∈ Icc 0 1) ∧
      (∀ t ≤ (1 / 4 : ℝ), whitneyTransition t = 0) ∧
      ∀ t ≥ (3 / 4 : ℝ), whitneyTransition t = 1 := by
  refine ⟨Real.smoothTransition.contDiff.fun_comp (by fun_prop), fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Real.smoothTransition.nonneg _
  · exact Real.smoothTransition.le_one _
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- A real finite jet on a nonempty compact set admits a global finite-order
extension smooth away from the set exactly when its Whitney remainder tends to zero.

Math Workspace anchor: h-b2b509b239a00aec
-/
theorem exists_finiteWhitneyExtension_iff {E : Set ℝ} (hE : IsCompact E) (hne : E.Nonempty)
    (m : ℕ) (f : ℕ → ℝ → ℝ) :
    (∃ F : ℝ → ℝ, ContDiff ℝ (m : ℕ) F ∧
      (∀ j ≤ m, EqOn (iteratedDeriv j F) (f j) E) ∧ ContDiffOn ℝ ∞ F Eᶜ) ↔
      Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · rintro ⟨F, hF, hData, _⟩
    exact jetRemainderModulus_tendsto_zero_of_contDiff hE hF hData
  · intro hCompatible
    obtain ⟨a, ha⟩ := hE.exists_isLeast hne
    obtain ⟨b, hb⟩ := hE.exists_isGreatest hne
    obtain ⟨hSmooth, _, hLeft, hRight⟩ := whitneyTransition_spec
    exact ⟨gluedJet m 0 E f whitneyTransition a b,
      contDiff_gluedJet_of_tendsto_zero hE ha hb m f hSmooth hLeft hRight hCompatible⟩

end MathLibrary.Analysis.WhitneyFiniteOrder
