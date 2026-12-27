import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import MathLibrary.Analysis.CoareaFormula.ScalarHeightCoordinates
import MathLibrary.Analysis.Area.NearLinearBorelPartition

namespace MathLibrary.Analysis

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Function

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A scalar coarea coordinate piece and the globally Lipschitz extension of
its inverse's missing coordinate. -/
structure ScalarCoareaChart {m : ℕ} (u : 𝔼[m + 1] → ℝ) where
  coordinate : Fin (m + 1)
  source : Set 𝔼[m + 1]
  source_borel : MeasurableSet source
  missing : 𝔼[m + 1] → ℝ
  forward_lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K (scalar_chart_replace coordinate u) source
  missing_lipschitz : ∃ K : ℝ≥0, LipschitzWith K missing
  left_inverse : LeftInvOn (scalar_chart_replace coordinate missing) (scalar_chart_replace coordinate u) source
  differentiable : ∀ x ∈ source, DifferentiableAt ℝ u x
  partial_ne_zero : ∀ x ∈ source, fderiv ℝ u x (EuclideanSpace.single coordinate 1) ≠ 0

namespace ScalarCoareaChart

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} (C : ScalarCoareaChart u)

/-- The coordinate chart on the source piece. -/
noncomputable def forward : 𝔼[m + 1] → 𝔼[m + 1] := scalar_chart_replace C.coordinate u

/-- The actual image of the source piece in height coordinates. -/
def target : Set 𝔼[m + 1] := C.forward '' C.source

/-- The globally defined inverse extension inserts the missing coordinate. -/
noncomputable def inverse : 𝔼[m + 1] → 𝔼[m + 1] := scalar_chart_replace C.coordinate C.missing

/-- The extended inverse is globally Lipschitz. -/
theorem inverse_lipschitz : ∃ K : ℝ≥0, LipschitzWith K C.inverse := by
  obtain ⟨_, h⟩ := C.missing_lipschitz
  exact exists_lipschitz_scalar_chart_replace C.coordinate h

/-- The two coordinate maps restrict to inverse maps between the source and its actual image. -/
theorem inv_on : InvOn C.inverse C.forward C.source C.target := by
  refine ⟨C.left_inverse, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg C.forward (C.left_inverse hx)

/-- The inverse sends the actual image back into the source piece. -/
theorem inverse_maps_to : MapsTo C.inverse C.target C.source := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [C.inv_on.1 hx]

/-- The chart image is Borel by Lusin–Souslin. -/
theorem target_borel : MeasurableSet C.target := by
  obtain ⟨_, h⟩ := C.forward_lipschitz
  exact C.source_borel.image_of_continuousOn_injOn h.continuousOn C.left_inverse.injOn

/-- The set of retained coordinates at every fixed height is Borel. -/
theorem slice_borel (t : ℝ) :
    MeasurableSet {y : 𝔼[m] | scalar_chart_parameter C.coordinate t y ∈ C.target} :=
  (measurable_scalar_chart_parameter C.coordinate t) C.target_borel

/-- Inserting the extended missing coordinate on the actual slice yields
exactly the part of the original level set in the source piece. -/
theorem inverse_image_slice (t : ℝ) :
    (fun y => C.inverse (scalar_chart_parameter C.coordinate t y)) ''
        {y : 𝔼[m] | scalar_chart_parameter C.coordinate t y ∈ C.target} =
      C.source ∩ {x | u x = t} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨C.inverse_maps_to hy, ?_⟩
    have h := congrArg (fun z : 𝔼[m + 1] => z C.coordinate) (C.inv_on.2 hy)
    simpa only [forward, scalar_chart_replace_same, scalar_chart_parameter_height] using h
  · intro hx
    let z := C.forward x
    let y : 𝔼[m] := WithLp.toLp 2 (C.coordinate.removeNth z.ofLp)
    have hz : z C.coordinate = t := by
      simpa only [z, forward, scalar_chart_replace_same] using hx.2
    have hy : scalar_chart_parameter C.coordinate t y = z := by
      rw [← hz]
      exact scalar_chart_parameter_remove C.coordinate z
    have hzImage : z ∈ C.target := mem_image_of_mem C.forward hx.1
    refine ⟨y, ?_, ?_⟩
    · change scalar_chart_parameter C.coordinate t y ∈ C.target
      rwa [hy]
    · change C.inverse (scalar_chart_parameter C.coordinate t y) = x
      rw [hy]
      exact C.left_inverse hx.1

/-- At almost every point of the Borel image, the extended inverse and missing
coordinate are differentiable and the forward derivative is their inverse
in the chart coordinates. -/
theorem ae_inverse_derivative :
    ∀ᵐ z ∂volume.restrict C.target,
      DifferentiableAt ℝ C.missing z ∧ DifferentiableAt ℝ C.inverse z ∧
      (fderiv ℝ C.forward (C.inverse z)).comp (fderiv ℝ C.inverse z) =
        ContinuousLinearMap.id ℝ 𝔼[m + 1] ∧
      (fderiv ℝ C.inverse z).comp (fderiv ℝ C.forward (C.inverse z)) =
        ContinuousLinearMap.id ℝ 𝔼[m + 1] := by
  classical
  let H := C.forward ∘ C.inverse
  let L (z : 𝔼[m + 1]) := if DifferentiableAt ℝ C.inverse z then
    (fderiv ℝ C.forward (C.inverse z)).comp (fderiv ℝ C.inverse z)
    else ContinuousLinearMap.id ℝ 𝔼[m + 1]
  have hEq : EqOn H id C.target := fun _ hz => C.inv_on.2 hz
  have hForward (z : 𝔼[m + 1]) (hz : z ∈ C.target) : DifferentiableAt ℝ C.forward (C.inverse z) :=
    (has_fderiv_at_scalar_chart_replace C.coordinate
      (C.differentiable _ (C.inverse_maps_to hz)).hasFDerivAt).differentiableAt
  have hWithin (z : 𝔼[m + 1]) (hz : z ∈ C.target) : HasFDerivWithinAt H (L z) C.target z := by
    by_cases hg : DifferentiableAt ℝ C.inverse z
    · simpa only [L, if_pos hg] using ((hForward z hz).hasFDerivAt.comp z hg.hasFDerivAt).hasFDerivWithinAt
    · rw [show L z = ContinuousLinearMap.id ℝ 𝔼[m + 1] from if_neg hg]
      exact (hasFDerivAt_id z).hasFDerivWithinAt.congr (fun _ hx => hEq hx) (hEq hz)
  have hApprox : ApproximatesLinearOn H (ContinuousLinearMap.id ℝ 𝔼[m + 1]) C.target 0 := by
    intro x hx y hy
    simp [hEq hx, hEq hy]
  have hDensity := hApprox.norm_fderiv_sub_le volume C.target_borel L hWithin
  obtain ⟨_, hInvLip⟩ := C.inverse_lipschitz
  obtain ⟨_, hMissingLip⟩ := C.missing_lipschitz
  have hInvDiff := ae_mono (Measure.restrict_le_self (s := C.target))
    (hInvLip.ae_differentiableAt (μ := volume))
  have hMissingDiff := ae_mono (Measure.restrict_le_self (s := C.target))
    (hMissingLip.ae_differentiableAt (μ := volume))
  filter_upwards [hDensity, hInvDiff, hMissingDiff, ae_restrict_mem C.target_borel]
    with z hz hInv hMissing hTarget
  have hComp : (fderiv ℝ C.forward (C.inverse z)).comp (fderiv ℝ C.inverse z) =
      ContinuousLinearMap.id ℝ 𝔼[m + 1] := by
    have hIdentity : L z = ContinuousLinearMap.id ℝ 𝔼[m + 1] :=
      sub_eq_zero.mp (nnnorm_eq_zero.mp (nonpos_iff_eq_zero.mp hz))
    simpa only [L, if_pos hInv] using hIdentity
  refine ⟨hMissing, hInv, hComp, ?_⟩
  have hSource := C.inverse_maps_to hTarget
  have hLin : Function.Injective (fderiv ℝ C.forward (C.inverse z)) := by
    change Function.Injective (fderiv ℝ (scalar_chart_replace C.coordinate u) (C.inverse z))
    rw [fderiv_scalar_chart_replace _ (C.differentiable _ hSource)]
    exact scalar_chart_linear_injective _ (C.partial_ne_zero _ hSource)
  apply ContinuousLinearMap.ext
  intro v
  apply hLin
  exact congrArg (fun T : 𝔼[m + 1] →L[ℝ] 𝔼[m + 1] => T (fderiv ℝ C.forward (C.inverse z) v)) hComp

end ScalarCoareaChart

private theorem relative_chord_lipschitz_bounds {m : ℕ} {f : 𝔼[m + 1] → 𝔼[m + 1]}
    {A : 𝔼[m + 1] →L[ℝ] 𝔼[m + 1]} {P : Set 𝔼[m + 1]} {ε : ℝ≥0}
    (hA : Injective A) (hε : ε < 1)
    (hChord : ∀ x ∈ P, ∀ y ∈ P, ‖f y - f x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖) :
    ∃ K L : ℝ≥0, LipschitzOnWith K f P ∧
      ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ (L : ℝ) * dist (f x) (f y) := by
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hεReal : (ε : ℝ) < 1 := by exact_mod_cast hε
  have hPos : 0 < 1 - (ε : ℝ) := sub_pos.mpr hεReal
  refine ⟨(1 + ε) * ‖A‖₊, K / (1 - ε), lipschitzOnWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro y hy x hx
    have hUpper := norm_add_le (f y - f x - A (y - x)) (A (y - x))
    rw [sub_add_cancel] at hUpper
    calc
      dist (f y) (f x) = ‖f y - f x‖ := dist_eq_norm _ _
      _ ≤ (1 + (ε : ℝ)) * ‖A (y - x)‖ := by linarith only [hUpper, hChord x hx y hy]
      _ ≤ (1 + (ε : ℝ)) * (‖A‖ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)
      _ = _ := by rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm, dist_eq_norm, mul_assoc]
  · intro y hy x hx
    have hLower := norm_sub_le (f y - f x) (f y - f x - A (y - x))
    rw [sub_sub_cancel] at hLower
    have hBound : (1 - (ε : ℝ)) * ‖A (y - x)‖ ≤ ‖f y - f x‖ := by
      linarith only [hLower, hChord x hx y hy]
    have hDiv : ‖A (y - x)‖ ≤ ‖f y - f x‖ / (1 - (ε : ℝ)) :=
      (le_div_iff₀ hPos).mpr (by rwa [mul_comm])
    calc
      dist y x ≤ (K : ℝ) * ‖A (y - x)‖ := by
        simpa only [dist_eq_norm, A.map_sub] using hK.le_mul_dist y x
      _ ≤ (K : ℝ) * (‖f y - f x‖ / (1 - (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hDiv K.coe_nonneg
      _ = _ := by
        rw [NNReal.coe_div, NNReal.coe_sub hε.le, NNReal.coe_one, dist_eq_norm]
        ring

private theorem exists_scalar_chart_missing {m : ℕ} (j : Fin (m + 1))
    (u : 𝔼[m + 1] → ℝ) (P : Set 𝔼[m + 1]) {K : ℝ≥0}
    (hBack : ∀ x ∈ P, ∀ y ∈ P,
      dist x y ≤ (K : ℝ) * dist (scalar_chart_replace j u x) (scalar_chart_replace j u y)) :
    ∃ g : 𝔼[m + 1] → ℝ, LipschitzWith K g ∧
      LeftInvOn (scalar_chart_replace j g) (scalar_chart_replace j u) P := by
  classical
  let F := scalar_chart_replace j u
  let D := F '' P
  have hInj : InjOn F P := by
    intro x hx y hy he
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa only [F, he, dist_self, mul_zero] using hBack x hx y hy) dist_nonneg
  let e : P ≃ D := Equiv.Set.imageOfInjOn F P hInj
  have hE (z : D) : F (e.symm z).val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  let g₀ (z : 𝔼[m + 1]) : ℝ := if hz : z ∈ D then (e.symm ⟨z, hz⟩).val j else 0
  have hg₀ : LipschitzOnWith K g₀ D := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro z hz w hw
    let x := e.symm ⟨z, hz⟩
    let y := e.symm ⟨w, hw⟩
    have hgz : g₀ z = x.val j := dif_pos hz
    have hgw : g₀ w = y.val j := dif_pos hw
    rw [hgz, hgw]
    calc
      dist (x.val j) (y.val j) ≤ dist x.val y.val := PiLp.dist_apply_le _ _ j
      _ ≤ (K : ℝ) * dist (F x.val) (F y.val) := hBack x.val x.property y.val y.property
      _ = _ := by rw [hE ⟨z, hz⟩, hE ⟨w, hw⟩]
  obtain ⟨g, hg, hgEq⟩ := hg₀.extend_real
  refine ⟨g, hg, ?_⟩
  intro x hx
  have hxD : F x ∈ D := mem_image_of_mem F hx
  have hValue₀ : g₀ (F x) = x j := by
    change (if hz : F x ∈ D then (e.symm ⟨F x, hz⟩).val j else 0) = x j
    rw [dif_pos hxD]
    change (e.symm (e ⟨x, hx⟩)).val j = x j
    rw [e.symm_apply_apply]
  have hValue : g (F x) = x j := (hgEq hxD).symm.trans hValue₀
  apply PiLp.ext
  intro i
  change scalar_chart_replace j g (F x) i = x i
  by_cases hi : i = j
  · subst i
    rwa [scalar_chart_replace_same]
  · exact (scalar_chart_replace_other hi g (F x)).trans (scalar_chart_replace_other hi u x)

/-- The regular differentiability set of a scalar height on an open Euclidean
set splits into disjoint Borel coordinate pieces. Each piece uses a coordinate
with nonzero partial derivative. -/
theorem exists_scalar_coarea_charts {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    {U : Set 𝔼[m + 1]} (hU : IsOpen U) :
    ∃ C : ℕ → ScalarCoareaChart u,
      Pairwise (Disjoint on fun i => (C i).source) ∧
      (⋃ i, (C i).source) =
        {x ∈ U | DifferentiableWithinAt ℝ u U x ∧ fderivWithin ℝ u U x ≠ 0} := by
  classical
  let E (j : Fin (m + 1)) := {x ∈ U | DifferentiableAt ℝ u x ∧
    fderiv ℝ u x (EuclideanSpace.single j 1) ≠ 0}
  let F (j : Fin (m + 1)) := scalar_chart_replace j u
  have hMeas (j : Fin (m + 1)) : MeasurableSet (E j) :=
    hU.measurableSet.inter ((measurableSet_of_differentiableAt ℝ u).inter
      ((measurable_fderiv_apply_const ℝ u (EuclideanSpace.single j 1)) (measurableSet_singleton 0)).compl)
  have hRegular (j : Fin (m + 1)) : fullRankDifferentiabilitySet (F j) (E j) = E j := by
    apply Subset.antisymm (fun _ hx => hx.1)
    intro x hx
    have hd := has_fderiv_at_scalar_chart_replace j hx.2.1.hasFDerivAt
    refine ⟨hx, hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact scalar_chart_linear_injective j hx.2.2
  have hFirst (j : Fin (m + 1)) := exists_near_linear_borel_partition (f := F j)
    (hMeas j) (ε := 1 / 2) (by norm_num) (by norm_num)
  choose P A hPMeas hPDisj hPCover hPApprox using hFirst
  have hCover (j : Fin (m + 1)) : (⋃ k, P j k) = E j := (hPCover j).trans (hRegular j)
  obtain ⟨tag, hTag⟩ := exists_surjective_nat (Fin (m + 1) × ℕ)
  let Q (k : ℕ) := P (tag k).1 (tag k).2
  let S := disjointed Q
  have hSub (k : ℕ) : S k ⊆ E (tag k).1 := by
    intro x hx
    rw [← hCover]
    exact mem_iUnion.mpr ⟨(tag k).2, disjointed_subset Q k hx⟩
  have hMeasS (k : ℕ) : MeasurableSet (S k) :=
    MeasurableSet.disjointed (fun i => hPMeas (tag i).1 (tag i).2) k
  have hBounds (k : ℕ) : ∃ K L : ℝ≥0, LipschitzOnWith K (F (tag k).1) (S k) ∧
      ∀ x ∈ S k, ∀ y ∈ S k, dist x y ≤ (L : ℝ) * dist (F (tag k).1 x) (F (tag k).1 y) := by
    rcases (Q k).eq_empty_or_nonempty with he | hn
    · have heS : S k = ∅ := subset_empty_iff.mp ((disjointed_subset Q k).trans he.le)
      exact ⟨0, 0, by simp [heS], by simp [heS]⟩
    · obtain ⟨hA, hChord, _⟩ := hPApprox (tag k).1 (tag k).2 hn
      obtain ⟨K, L, hLip, hBack⟩ :=
        relative_chord_lipschitz_bounds hA (ε := 1 / 2) (by norm_num) hChord
      have hSQ := disjointed_subset Q k
      exact ⟨K, L, hLip.mono hSQ, fun x hx y hy => hBack x (hSQ hx) y (hSQ hy)⟩
  have hMissing (k : ℕ) : ∃ g : 𝔼[m + 1] → ℝ, (∃ K : ℝ≥0, LipschitzWith K g) ∧
      LeftInvOn (scalar_chart_replace (tag k).1 g) (F (tag k).1) (S k) := by
    obtain ⟨_, L, _, hBack⟩ := hBounds k
    obtain ⟨g, hg, hInv⟩ := exists_scalar_chart_missing (tag k).1 u (S k) hBack
    exact ⟨g, ⟨L, hg⟩, hInv⟩
  choose g hLipG hInv using hMissing
  let C (k : ℕ) : ScalarCoareaChart u := {
    coordinate := (tag k).1
    source := S k
    source_borel := hMeasS k
    missing := g k
    forward_lipschitz := by
      obtain ⟨K, _, hLip, _⟩ := hBounds k
      exact ⟨K, hLip⟩
    missing_lipschitz := hLipG k
    left_inverse := hInv k
    differentiable := fun x hx => (hSub k hx).2.1
    partial_ne_zero := fun x hx => (hSub k hx).2.2 }
  refine ⟨C, disjoint_disjointed Q, ?_⟩
  change (⋃ k, S k) = _
  rw [iUnion_disjointed]
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    have hxE : x ∈ E (tag k).1 := by
      rw [← hCover]
      exact mem_iUnion.mpr ⟨(tag k).2, hk⟩
    have hn : fderiv ℝ u x ≠ 0 := fun h => hxE.2.2 (by rw [h, ContinuousLinearMap.zero_apply])
    refine ⟨hxE.1, hxE.2.1.differentiableWithinAt, ?_⟩
    rw [fderivWithin_of_mem_nhds (hU.mem_nhds hxE.1)]
    exact hn
  · rintro ⟨hxU, hxDiff, hxNonzero⟩
    rw [fderivWithin_of_mem_nhds (hU.mem_nhds hxU)] at hxNonzero
    obtain ⟨j, hj⟩ := exists_nonzero_scalar_partial hxNonzero
    have hxE : x ∈ E j := ⟨hxU, hxDiff.differentiableAt (hU.mem_nhds hxU), hj⟩
    rw [← hCover j] at hxE
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxE
    obtain ⟨k, hk⟩ := hTag (j, r)
    exact mem_iUnion.mpr ⟨k, by simpa only [Q, hk] using hr⟩

end MathLibrary.Analysis
