import MathLibrary.Analysis.WhitneyAffineEstimates
import MathLibrary.Analysis.WhitneyDyadicCover
import MathLibrary.Analysis.WhitneyCubeCutoff
import MathLibrary.Analysis.WhitneyLipschitzLargeSet

/-!
# Whitney gluing on the exterior of a compact set

On the exterior the retained dyadic cubes give the actual locally finite
formula. The nearest-point estimates control its value and Fréchet derivative.
-/

namespace MathLibrary.Analysis.Whitney

open Filter Function InnerProductSpace Metric Set
open scoped BigOperators ENNReal NNReal Topology

open WhitneyDyadicCover WhitneyCubePartitionBounds WhitneyCubeCutoff

noncomputable section

local notation "Space" n => EuclideanSpace ℝ (Fin n)
local notation "RetainedCube[" n ", " E "]" => {q : DyadicCube n // DyadicCube.Retained q E}

variable {n : ℕ} {E : Set (Space n)}

/-- The Whitney formula uses the data on the set and the normalized affine
blend on its open complement. -/
def dyadicWhitneyBlend (E : Set (Space n)) (a : (Space n) → ℝ) (g : (Space n) → Space n)
    (η : RetainedCube[n, E] → (Space n) → ℝ) (p : RetainedCube[n, E] → Space n) (x : Space n) : ℝ := by
  classical
  exact if x ∈ E then a x else ∑ᶠ i, normalizedCutoff η i x * gradientWhitneyAffine a g (p i) x

private theorem nearby_enlarged_indices (hE : IsClosed E) (hne : E.Nonempty)
    {x : Space n} (hx : x ∉ E) :
    ∃ t : Finset (RetainedCube[n, E]), (∀ i, i ∈ t ↔ x ∈ i.1.enlarged) ∧
      ∀ᶠ y in 𝓝 x, ∀ i : RetainedCube[n, E], y ∈ i.1.enlarged → i ∈ t := by
  classical
  let y : (Eᶜ : Set (Space n)) := ⟨x, hx⟩
  have hLocal := DyadicCube.locallyFinite_retained_enlarged hE hne
  have hFinite : {i : RetainedCube[n, E] | x ∈ i.1.enlarged}.Finite := hLocal.point_finite y
  refine ⟨hFinite.toFinset, fun _ => hFinite.mem_toFinset, ?_⟩
  have hNear := hLocal.eventually_subset
    (fun i : RetainedCube[n, E] => (i.1.toCenteredCube.isClosed_enlarged.preimage continuous_subtype_val)) y
  have hMap : Filter.map (Subtype.val : (Eᶜ : Set (Space n)) → Space n) (𝓝 y) = 𝓝 x := by
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (hE.isOpen_compl.mem_nhds hx)]
  have hIncl : ∀ᶠ z in Filter.map (Subtype.val : (Eᶜ : Set (Space n)) → Space n) (𝓝 y),
      {i : RetainedCube[n, E] | z ∈ i.1.enlarged} ⊆ {i | x ∈ i.1.enlarged} := hNear
  rw [hMap] at hIncl
  filter_upwards [hIncl] with z hz i hi
  exact hFinite.mem_toFinset.mpr (hz hi)

private theorem two_nearest_points_bound {x p q : Space n} {i : RetainedCube[n, E]}
    (hx : x ∈ i.1.enlarged) (hq : q ∈ E) (hqNear : infDist x E = dist x q)
    (hpNear : infDist i.1.center E = dist i.1.center p) :
    ‖p - q‖ + ‖x - p‖ ≤ 5 * infDist x E := by
  let Q := i.1.toCenteredCube
  have hLo := (Cube.gap_bounds_of_retained (DyadicCube.centered_isRetained i.2)).1
  have hHi := (Cube.gap_bounds_of_retained (DyadicCube.centered_isRetained i.2)).2
  have hDistance := (Cube.infDist_bounds_of_mem_enlarged hLo hHi hx).1
  obtain ⟨y, hy, hXY⟩ := Cube.exists_mem_closed_dist_le_of_mem_enlarged (q := Q) hx
  have hYc := Cube.dist_le_side_of_mem_closed hy Q.center_mem_closed
  have hXc : dist x i.1.center ≤ infDist x E / 3 := by
    calc
      _ ≤ dist x y + dist y Q.center := dist_triangle ..
      _ ≤ _ := by linarith
  have hCp : dist i.1.center p ≤ dist i.1.center x + infDist x E := by
    rw [← hpNear]
    calc
      _ ≤ dist i.1.center q := infDist_le_dist_of_mem hq
      _ ≤ _ := hqNear ▸ dist_triangle ..
  rw [dist_comm i.1.center x] at hCp
  have hXp : dist x p ≤ dist x i.1.center + dist i.1.center p := dist_triangle ..
  have hPq : dist p q ≤ dist x p + infDist x E := by
    rw [hqNear, dist_comm x p]
    exact dist_triangle ..
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith

/-- The actual dyadic formula is smooth near each exterior point and obeys
the value and derivative bounds from comparison with the nearest-point jet. -/
theorem dyadicWhitneyBlend_exterior (hE : IsCompact E) (hne : E.Nonempty) (hn : 0 < n)
    (a : (Space n) → ℝ) (g : (Space n) → Space n)
    (p : RetainedCube[n, E] → Space n)
    (hp : ∀ i, p i ∈ E ∧ infDist i.1.center E = dist i.1.center (p i))
    (η : RetainedCube[n, E] → (Space n) → ℝ)
    (hSmooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i))
    (hSupport : ∀ i, support (η i) ⊆ i.1.enlarged)
    (hNonneg : ∀ i x, η i x ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ i x, x ∈ i.1.closed → η i x = 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hCutoffGrad : ∀ i x, ‖gradient (η i) x‖ ≤ B / i.1.side)
    {x : Space n} (hx : x ∉ E) :
    let F := dyadicWhitneyBlend E a g η p
    let d := infDist x E
    let N : ℕ := 3 * 3 ^ n
    let C := (N : ℝ) * (1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n)
    ContDiffAt ℝ (⊤ : ℕ∞) F x ∧
      ∀ {q : Space n}, q ∈ E → d = dist x q → ∀ {e : ℝ}, 0 ≤ e →
        gradientWhitneyModulus E a g (5 * d) ≤ ENNReal.ofReal e →
        |F x - gradientWhitneyAffine a g q x| ≤ 5 * d * e ∧
          ‖fderiv ℝ F x - toDualMap ℝ (Space n) (g q)‖ ≤ e + 5 * e * C := by
  classical
  dsimp only
  let F := dyadicWhitneyBlend E a g η p
  let S := cutoffDenominator η
  let φ := normalizedCutoff η
  let d := infDist x E
  let N : ℕ := 3 * 3 ^ n
  let C : ℝ := (N : ℝ) * (1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n)
  have hd : 0 < d := (hE.isClosed.notMem_iff_infDist_pos hne).mp hx
  obtain ⟨t, ht, hNear⟩ := nearby_enlarged_indices hE.isClosed hne hx
  have hOutside : ∀ᶠ y in 𝓝 x, y ∉ E := hE.isClosed.isOpen_compl.mem_nhds hx
  have hCover {y : Space n} (hy : y ∉ E) : ∃ i : RetainedCube[n, E], y ∈ i.1.closed := by
    obtain ⟨q, ⟨hR, hQ⟩, _⟩ := DyadicCube.existsUnique_retained_at hE.isClosed hne hy
    exact ⟨⟨q, hR⟩, q.halfOpen_subset_closed hQ⟩
  have hLocalS : S =ᶠ[𝓝 x] fun y => ∑ i ∈ t, η i y := by
    filter_upwards [hNear] with y hy
    exact finsum_eq_sum_of_support_subset _ (fun i hi => hy i (hSupport i hi))
  have hLower {y : Space n} (hy : y ∉ E)
      (hAy : ∀ i : RetainedCube[n, E], y ∈ i.1.enlarged → i ∈ t) : 1 ≤ ∑ i ∈ t, η i y := by
    obtain ⟨i, hi⟩ := hCover hy
    rw [← hOne i y hi]
    exact Finset.single_le_sum (fun j _ => (hNonneg j y).1)
      (hAy i (i.1.toCenteredCube.closed_subset_enlarged (by simpa only [DyadicCube.centered_closed_eq] using hi)))
  have hSpos : 0 < S x := by
    rw [hLocalS.eq_of_nhds]
    exact zero_lt_one.trans_le (hLower hx (fun i hi => (ht i).mpr hi))
  have hSsmooth : ContDiffAt ℝ (⊤ : ℕ∞) S x :=
    (ContDiff.sum (s := t) (fun i _ => hSmooth i)).contDiffAt.congr_of_eventuallyEq hLocalS
  have hφSmooth (i : RetainedCube[n, E]) : ContDiffAt ℝ (⊤ : ℕ∞) (φ i) x :=
    (hSmooth i).contDiffAt.div hSsmooth hSpos.ne'
  have hPart : (fun y => ∑ i ∈ t, φ i y) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hOutside, hNear, hLocalS] with y hy hAy hSy
    have hSypos : 0 < S y := hSy ▸ zero_lt_one.trans_le (hLower hy hAy)
    change (∑ i ∈ t, η i y / S y) = 1
    rw [← Finset.sum_div, ← hSy, div_self hSypos.ne']
  have hLocalF : F =ᶠ[𝓝 x] fun y => ∑ i ∈ t, φ i y * gradientWhitneyAffine a g (p i) y := by
    filter_upwards [hOutside, hNear] with y hy hAy
    change dyadicWhitneyBlend E a g η p y = _
    rw [dyadicWhitneyBlend, if_neg hy]
    refine finsum_eq_sum_of_support_subset _ (fun i hi => hAy i (hSupport i ?_))
    intro hZero
    exact hi (by simp [normalizedCutoff, hZero])
  have hAffineSmooth (i : RetainedCube[n, E]) :
      ContDiff ℝ (⊤ : ℕ∞) (gradientWhitneyAffine a g (p i)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y => a (p i) + (toDualMap ℝ _ (g (p i))) (y - p i))
    exact contDiff_const.add ((toDualMap ℝ _ (g (p i))).contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨(ContDiffAt.sum (s := t) fun i _ =>
    (hφSmooth i).mul (hAffineSmooth i).contDiffAt).congr_of_eventuallyEq hLocalF, ?_⟩
  intro q hq hqNear e he hMod
  let D (i : RetainedCube[n, E]) := fderiv ℝ (φ i) x
  have hTset : (t : Set (RetainedCube[n, E])) = {i | x ∈ i.1.enlarged} := by
    ext i
    exact ht i
  have hCard : t.card ≤ N := by
    rw [← ncard_coe_finset, hTset]
    exact DyadicCube.ncard_enlarged_indices_le E x
  have hLocal := DyadicCube.locallyFinite_retained_enlarged hE.isClosed hne
  have hRet (i : RetainedCube[n, E]) :=
    DyadicCube.centered_isRetained i.2
  have hG (i : RetainedCube[n, E]) (hi : i ∈ t) :
      ‖D i‖ ≤ (1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n) / d := by
    have hXi := (ht i).mp hi
    have hExpr := normalizedCutoff_gradient_bound hE.isClosed hn hx hRet η hLocal hSupport
      (by simpa only [DyadicCube.centered_closed_eq] using hCover hx)
      (fun j hj => hOne j x (by simpa only [DyadicCube.centered_closed_eq] using hj))
      (fun j => hNonneg j x) (fun j => (hSmooth j).differentiable (by simp) x)
      hB (fun j _ => hCutoffGrad j x) (DyadicCube.ncard_enlarged_indices_le E x) hXi
    obtain ⟨_, _, _, _, _, _, hNorm⟩ := hExpr
    have hG' : ‖D i‖ ≤ (1 + (N : ℝ) * (59 / 21)) * B / i.1.side := by
      simpa only [D, φ, gradient, LinearIsometryEquiv.norm_map] using hNorm
    obtain ⟨hLo, hHi⟩ := Cube.gap_bounds_of_retained (hRet i)
    have hSide := (Cube.infDist_bounds_of_mem_enlarged hLo hHi hXi).2
    have hNon : 0 ≤ (1 + (N : ℝ) * (59 / 21)) * B := by positivity
    refine hG'.trans ?_
    rw [div_le_div_iff₀ i.1.side_pos hd]
    have hSide' : d ≤ (177 / 16) * Real.sqrt n * i.1.side := hSide
    calc
      _ ≤ ((1 + (N : ℝ) * (59 / 21)) * B) * ((177 / 16) * Real.sqrt n * i.1.side) :=
        mul_le_mul_of_nonneg_left hSide' hNon
      _ = _ := by ring
  have hCN : 0 ≤ ((1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n)) / d :=
    by positivity
  have hDsum : ∑ i ∈ t, ‖D i‖ ≤ C / d := by
    calc
      _ ≤ ∑ _i ∈ t,
          (1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n) / d :=
        Finset.sum_le_sum hG
      _ = (t.card : ℝ) * (((1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n)) / d) :=
        by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (((1 + (N : ℝ) * (59 / 21)) * B * ((177 / 16) * Real.sqrt n)) / d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hCN
      _ = _ := by unfold C; ring
  have hAnchors (i : RetainedCube[n, E]) (hi : i ∈ t) :
      p i ∈ E ∧ ‖p i - q‖ ≤ 5 * d ∧ ‖p i - q‖ + ‖x - p i‖ ≤ 5 * d := by
    have h := two_nearest_points_bound ((ht i).mp hi) hq hqNear (hp i).2
    exact ⟨(hp i).1, (le_add_of_nonneg_right (norm_nonneg _)).trans h, h⟩
  have hPos (i : RetainedCube[n, E]) (_ : i ∈ t) : 0 ≤ φ i x :=
    div_nonneg (hNonneg i x).1 hSpos.le
  have hDeriv (i : RetainedCube[n, E]) (_ : i ∈ t) : HasFDerivAt (φ i) (D i) x :=
    ((hφSmooth i).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hDiff, hValue, hDerivative⟩ := finite_whitney_blend_estimates t p hq he
    (mul_nonneg (by norm_num) hd.le) hMod hAnchors φ D hPart hPos hDeriv hDsum
  constructor
  · change |F x - gradientWhitneyAffine a g q x| ≤ 5 * d * e
    rw [hLocalF.eq_of_nhds]
    exact hValue
  · change ‖fderiv ℝ F x - toDualMap ℝ (Space n) (g q)‖ ≤ e + 5 * e * C
    have hFderiv := (hDiff.hasFDerivAt.congr_of_eventuallyEq hLocalF).fderiv
    rw [hFderiv]
    refine hDerivative.trans_eq ?_
    congr 1
    field_simp [hd.ne']


/-- The scale-normalized contribution of the cutoff derivatives, depending
only on the dimension and the fixed coordinate profile. -/
def dyadicWhitneyDerivativeConstant (n : ℕ) : ℝ :=
  let N : ℕ := 3 * 3 ^ n
  (N : ℝ) * (1 + (N : ℝ) * (59 / 21)) * cubeCutoffGradientConstant n *
    ((177 / 16) * Real.sqrt n)

/-- The dyadic formula with the fixed product cutoff and the
nearest-point affine jet at each retained cube center. -/
def dyadicWhitneyExtension (hE : IsCompact E) (hne : E.Nonempty)
    (a : (Space n) → ℝ) (g : (Space n) → Space n) : (Space n) → ℝ :=
  dyadicWhitneyBlend E a g
    (fun i => cubeCutoff i.1.toCenteredCube)
    (fun i => (hE.exists_infDist_eq_dist hne i.1.center).choose)

/-- The fixed Whitney construction satisfies the quantitative exterior
estimates with the dimension-only cutoff constant. -/
theorem dyadicWhitneyExtension_exterior (hE : IsCompact E) (hne : E.Nonempty) (hn : 0 < n)
    (a : (Space n) → ℝ) (g : (Space n) → Space n) {x : Space n} (hx : x ∉ E) :
    let F := dyadicWhitneyExtension hE hne a g
    let d := infDist x E
    ContDiffAt ℝ (⊤ : ℕ∞) F x ∧
      ∀ {q : Space n}, q ∈ E → d = dist x q → ∀ {e : ℝ}, 0 ≤ e →
        gradientWhitneyModulus E a g (5 * d) ≤ ENNReal.ofReal e →
        |F x - gradientWhitneyAffine a g q x| ≤ 5 * d * e ∧
          ‖fderiv ℝ F x - toDualMap ℝ (Space n) (g q)‖ ≤
            e + 5 * e * dyadicWhitneyDerivativeConstant n := by
  exact dyadicWhitneyBlend_exterior hE hne hn a g
    (fun i => (hE.exists_infDist_eq_dist hne i.1.center).choose)
    (fun i => (hE.exists_infDist_eq_dist hne i.1.center).choose_spec)
    (fun i => cubeCutoff i.1.toCenteredCube)
    (fun i => contDiff_cubeCutoff i.1.toCenteredCube)
    (fun i => support_cubeCutoff_subset_enlarged i.1.toCenteredCube)
    (fun i x => cubeCutoff_mem_Icc i.1.toCenteredCube x)
    (fun i _ hx => cubeCutoff_eq_one_of_mem_closed
      (by simpa only [DyadicCube.centered_closed_eq] using hx))
    (cubeCutoffGradientConstant_pos n).le
    (fun i x => norm_gradient_cubeCutoff_le i.1.toCenteredCube x) hx

/-- The actual dyadic construction extends both jets, is globally C¹, and
is smooth on the complement of the compact set. -/
theorem dyadicWhitneyExtension_spec (hE : IsCompact E) (hne : E.Nonempty)
    (a : (Space n) → ℝ) (g : (Space n) → Space n)
    (hCompatible : Tendsto (gradientWhitneyModulus E a g) (𝓝[>] 0) (𝓝 0)) :
    let F := dyadicWhitneyExtension hE hne a g
    ContDiff ℝ 1 F ∧ EqOn F a E ∧ (∀ x ∈ E, HasGradientAt F (g x) x) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F Eᶜ := by
  intro F
  have hValue : EqOn F a E := by
    intro x hx
    unfold F dyadicWhitneyExtension dyadicWhitneyBlend
    rw [if_pos hx]
  by_cases hn : 0 < n
  · have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) F Eᶜ := fun x hx =>
      (dyadicWhitneyExtension_exterior hE hne hn a g hx).1.contDiffWithinAt
    have hOff : ContDiffOn ℝ 1 F Eᶜ := hSmooth.of_le (by simp)
    have hGradConst : 0 ≤ dyadicWhitneyDerivativeConstant n := by
      have hB := (cubeCutoffGradientConstant_pos n).le
      unfold dyadicWhitneyDerivativeConstant
      positivity
    have hExterior : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ ⦃x q⦄, x ∉ E → q ∈ E →
        infDist x E = dist x q → dist x q < δ →
        |F x - gradientWhitneyAffine a g q x| ≤ ε * dist x q ∧
          ‖fderiv ℝ F x - toDualMap ℝ (Space n) (g q)‖ ≤ ε := by
      intro ε hε
      let k := 5 + 5 * dyadicWhitneyDerivativeConstant n
      let e := ε / k
      have hk : 0 < k := by dsimp [k]; positivity
      have he : 0 < e := div_pos hε hk
      have hEq : k * e = ε := by dsimp [e]; field_simp [hk.ne']
      obtain ⟨r, hr, hPair⟩ := tendsto_gradientWhitneyModulus_iff.mp hCompatible e he
      refine ⟨r / 5, by positivity, ?_⟩
      intro x q hx hq hqNear hClose
      have hrx : 5 * infDist x E ≤ r := by rw [hqNear]; linarith
      have hMod : gradientWhitneyModulus E a g (5 * infDist x E) ≤ ENNReal.ofReal e :=
        (gradient_whitney_modulus_le_iff he.le).mpr (fun p hp q' hq' hpq hDist =>
          hPair p hp q' hq' hpq (hDist.trans hrx))
      obtain ⟨hV, hD⟩ := (dyadicWhitneyExtension_exterior hE hne hn a g hx).2 hq hqNear he.le hMod
      refine ⟨?_, ?_⟩
      · rw [hqNear] at hV
        have h5e : 5 * e ≤ ε := by
          rw [← hEq]
          exact mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) he.le
        calc
          _ ≤ 5 * dist x q * e := hV
          _ = (5 * e) * dist x q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5e dist_nonneg
      · calc
          _ ≤ e + 5 * e * dyadicWhitneyDerivativeConstant n := hD
          _ ≤ k * e := by dsimp [k]; nlinarith
          _ = ε := hEq
    obtain ⟨hC1, hOn⟩ :=
      contDiff_one_of_whitney_exterior_estimates hE hCompatible hValue hOff hExterior
    exact ⟨hC1, hValue, hOn, hSmooth⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    haveI : Subsingleton (Space 0) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
    obtain ⟨p, hp⟩ := hne
    have hConst : F = fun _ => a p := by
      funext x
      have hx : x ∈ E := (Subsingleton.elim p x) ▸ hp
      exact (hValue hx).trans (congrArg a (Subsingleton.elim x p))
    refine ⟨by rw [hConst]; exact contDiff_const, hValue, ?_, ?_⟩
    · intro x _
      rw [hConst, Subsingleton.elim (g x) 0]
      exact hasGradientAt_const x (a p)
    · rw [hConst]
      exact contDiff_const.contDiffOn

/-- A compact subset of arbitrarily small measure loss admits a global C¹
extension with the same values and actual gradients of the Lipschitz map. -/
theorem exists_c1_large_compact_agreement {f : (Space n) → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {K : Set (Space n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Space n), E ⊆ K ∧ IsCompact E ∧ MeasureTheory.volume (K \ E) < ENNReal.ofReal ε ∧
      ∃ F : (Space n) → ℝ, ContDiff ℝ 1 F ∧ EqOn F f E ∧
        ∀ x ∈ E, HasGradientAt f (gradient f x) x ∧ HasGradientAt F (gradient f x) x := by
  obtain ⟨E, hE, hEK, hVolume, hGrad, _, _, hCompatible⟩ :=
    exists_compact_whitney_compatible_gradient hf hK hε
  refine ⟨E, hEK, hE, hVolume, ?_⟩
  by_cases hne : E.Nonempty
  · obtain ⟨hC1, hValue, hJet, _⟩ := dyadicWhitneyExtension_spec hE hne f (gradient f) hCompatible
    exact ⟨_, hC1, hValue, fun x hx => ⟨hGrad x hx, hJet x hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0, contDiff_const, by simp, by simp⟩

end

end MathLibrary.Analysis.Whitney
