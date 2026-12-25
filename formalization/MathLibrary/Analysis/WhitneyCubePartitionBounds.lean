import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.PartitionOfUnity

/-!
# Scale comparison and normalized derivatives for Whitney cubes

The comparison uses the failed test on the immediate binary parent
and the actual 9/8 enlargement. The derivative estimate uses a locally
finite sum of the original cutoffs on the open complement.
-/

namespace MathLibrary.Analysis.WhitneyCubePartitionBounds

open Filter Function Set
open scoped BigOperators Topology

noncomputable section

local notation "Space" n => EuclideanSpace ℝ (Fin n)

structure Cube (n : ℕ) where
  center : Space n
  side : ℝ
  side_pos : 0 < side

namespace Cube

variable {n : ℕ} {q p : Cube n} {E : Set (Space n)} {x : Space n}

def closed (q : Cube n) : Set (Space n) :=
  {x | ∀ i, |x i - q.center i| ≤ q.side / 2}

def enlarged (q : Cube n) : Set (Space n) :=
  {x | ∀ i, |x i - q.center i| ≤ (9 / 8) * q.side / 2}

/-- The geometry of an immediate binary child and its parent. -/
def IsBinaryChild (q p : Cube n) : Prop :=
  p.side = 2 * q.side ∧ ∀ i, |q.center i - p.center i| = q.side / 2

/-- Cube-to-set distance computed using the closed cube. -/
def gap (q : Cube n) (E : Set (Space n)) : ℝ :=
  sInf ((fun y => Metric.infDist y E) '' q.closed)

/-- The child passes (25.2) and its immediate parent fails the same test. -/
def IsRetained (q p : Cube n) (E : Set (Space n)) : Prop :=
  q.IsBinaryChild p ∧ 4 * Real.sqrt (n : ℝ) * q.side ≤ q.gap E ∧
    ¬ (4 * Real.sqrt (n : ℝ) * p.side ≤ p.gap E)

theorem center_mem_closed (q : Cube n) : q.center ∈ q.closed := by
  intro i
  simp only [sub_self, abs_zero]
  exact (half_pos q.side_pos).le

theorem closed_subset_enlarged (q : Cube n) : q.closed ⊆ q.enlarged := by
  intro y hy i
  exact (hy i).trans (by nlinarith [q.side_pos])

theorem isClosed_enlarged (q : Cube n) : IsClosed q.enlarged := by
  rw [show q.enlarged = ⋂ i : Fin n, {x : Space n |
        |x i - q.center i| ≤ (9 / 8) * q.side / 2} by ext y; simp [enlarged]]
  exact isClosed_iInter fun i =>
    isClosed_le (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const

private theorem dist_le_sqrt_of_coordinate_le {x y : Space n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| ≤ r) : dist x y ≤ Real.sqrt (n : ℝ) * r := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin n, r ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.dist_eq]
      exact (sq_le_sq₀ (abs_nonneg _) hr).mpr (h i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem dist_le_side_of_mem_closed {x y : Space n} (hx : x ∈ q.closed) (hy : y ∈ q.closed) :
    dist x y ≤ Real.sqrt (n : ℝ) * q.side := by
  apply dist_le_sqrt_of_coordinate_le q.side_pos.le
  intro i
  calc
    |x i - y i| = |(x i - q.center i) - (y i - q.center i)| := by rw [sub_sub_sub_cancel_right]
    _ ≤ |x i - q.center i| + |y i - q.center i| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x i - q.center i) (-(y i - q.center i))
    _ ≤ _ := by linarith [hx i, hy i]

theorem IsBinaryChild.closed_subset (h : q.IsBinaryChild p) : q.closed ⊆ p.closed := by
  intro y hy i
  calc
    |y i - p.center i| = |(y i - q.center i) + (q.center i - p.center i)| := by rw [sub_add_sub_cancel]
    _ ≤ |y i - q.center i| + |q.center i - p.center i| := abs_add_le _ _
    _ ≤ p.side / 2 := by rw [h.1, h.2 i]; linarith [hy i]

private theorem gap_le_infDist_of_mem (hx : x ∈ q.closed) : q.gap E ≤ Metric.infDist x E := by
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Metric.infDist_nonneg⟩
    ⟨x, hx, rfl⟩

private theorem infDist_le_gap_add {D : ℝ} (hD : ∀ y ∈ q.closed, dist x y ≤ D) :
    Metric.infDist x E ≤ q.gap E + D := by
  apply sub_le_iff_le_add.mp
  refine le_csInf ((show q.closed.Nonempty from ⟨q.center, q.center_mem_closed⟩).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact sub_le_iff_le_add.mpr
    ((Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := E)).trans
      (add_le_add le_rfl (hD y hy)))

/-- The 4 and 10 constants in (25.3), using the rejected immediate parent. -/
theorem gap_bounds_of_retained (h : q.IsRetained p E) :
    4 * Real.sqrt (n : ℝ) * q.side ≤ q.gap E ∧ q.gap E ≤ 10 * Real.sqrt (n : ℝ) * q.side := by
  refine ⟨h.2.1, ?_⟩
  have hc : q.center ∈ p.closed := h.1.closed_subset q.center_mem_closed
  have hParent := infDist_le_gap_add (q := p) (x := q.center) (E := E)
    (fun _ hy => dist_le_side_of_mem_closed hc hy)
  have hFail := lt_of_not_ge h.2.2
  rw [h.1.1] at hParent hFail
  linarith [gap_le_infDist_of_mem (E := E) q.center_mem_closed]

/-- The radial contraction from a 9/8 enlargement moves a point by at most diameter/16. -/
theorem exists_mem_closed_dist_le_of_mem_enlarged (hx : x ∈ q.enlarged) :
    ∃ y ∈ q.closed, dist x y ≤ Real.sqrt (n : ℝ) * q.side / 16 := by
  let y := q.center + (8 / 9 : ℝ) • (x - q.center)
  have hy : y ∈ q.closed := by
    intro i
    have hi : y i - q.center i = (8 / 9 : ℝ) * (x i - q.center i) := by
      change q.center i + (8 / 9 : ℝ) * (x i - q.center i) - q.center i = _
      ring
    rw [hi, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    linarith [hx i]
  refine ⟨y, hy, ?_⟩
  have hd := dist_le_sqrt_of_coordinate_le (x := x) (y := y) (r := q.side / 16)
    (div_nonneg q.side_pos.le (by norm_num)) (fun i => by
      have hi : x i - y i = (1 / 9 : ℝ) * (x i - q.center i) := by
        change x i - (q.center i + (8 / 9 : ℝ) * (x i - q.center i)) = _
        ring
      rw [hi, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9)]
      linarith [hx i])
  simpa only [mul_div_assoc] using hd

/-- The point-to-set distance has comparable size on the whole enlarged cube. -/
theorem infDist_bounds_of_mem_enlarged
    (hLower : 4 * Real.sqrt (n : ℝ) * q.side ≤ q.gap E)
    (hUpper : q.gap E ≤ 10 * Real.sqrt (n : ℝ) * q.side)
    (hx : x ∈ q.enlarged) :
    (63 / 16) * Real.sqrt (n : ℝ) * q.side ≤ Metric.infDist x E ∧
      Metric.infDist x E ≤ (177 / 16) * Real.sqrt (n : ℝ) * q.side := by
  obtain ⟨y, hy, hd⟩ := exists_mem_closed_dist_le_of_mem_enlarged hx
  have hLo := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := E)
  rw [dist_comm y x] at hLo
  have hHi := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := E)
  have hyUpper := infDist_le_gap_add (q := q) (x := y) (E := E)
    (fun _ hz => dist_le_side_of_mem_closed hy hz)
  constructor <;> linarith [gap_le_infDist_of_mem (E := E) hy]

/-- The common point controls the two true side lengths by explicit universal constants. -/
theorem side_ratio_of_enlarged_intersection {q' p' : Cube n} (hn : 0 < n)
    (hq : q.IsRetained q' E) (hp : p.IsRetained p' E) (hxq : x ∈ q.enlarged) (hxp : x ∈ p.enlarged) :
    (21 / 59 : ℝ) ≤ q.side / p.side ∧ q.side / p.side ≤ (59 / 21 : ℝ) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨hlq, huq⟩ := gap_bounds_of_retained hq
  obtain ⟨hlp, hup⟩ := gap_bounds_of_retained hp
  obtain ⟨hxql, hxqu⟩ := infDist_bounds_of_mem_enlarged hlq huq hxq
  obtain ⟨hxpl, hxpu⟩ := infDist_bounds_of_mem_enlarged hlp hup hxp
  constructor
  · rw [le_div_iff₀ p.side_pos]
    apply le_of_mul_le_mul_left _ hs
    nlinarith [hxqu, hxpl]
  · rw [div_le_iff₀ p.side_pos]
    apply le_of_mul_le_mul_left _ hs
    nlinarith [hxql, hxpu]

end Cube

variable {n : ℕ} {ι : Type*} {E : Set (Space n)} {x : Space n}

def cutoffDenominator (η : ι → (Space n) → ℝ) (x : Space n) : ℝ :=
  ∑ᶠ i, η i x

def normalizedCutoff (η : ι → (Space n) → ℝ) (i : ι) (x : Space n) : ℝ :=
  η i x / cutoffDenominator η x

private theorem exists_finset_enlargements_nhds {cube : ι → Cube n} (hE : IsClosed E) (hx : x ∉ E)
    (hLocal : LocallyFinite fun i => (Subtype.val : (Eᶜ : Set (Space n)) → Space n) ⁻¹' (cube i).enlarged) :
    ∃ A : Finset ι, (∀ i, i ∈ A ↔ x ∈ (cube i).enlarged) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, y ∈ (cube i).enlarged → i ∈ A := by
  classical
  let xs : (Eᶜ : Set (Space n)) := ⟨x, hx⟩
  have hFin : {i | x ∈ (cube i).enlarged}.Finite := hLocal.point_finite xs
  refine ⟨hFin.toFinset, fun _ => hFin.mem_toFinset, ?_⟩
  have hEvent := hLocal.eventually_subset
    (fun i => (cube i).isClosed_enlarged.preimage continuous_subtype_val) xs
  have hMap : Filter.map (Subtype.val : (Eᶜ : Set (Space n)) → Space n) (𝓝 xs) = 𝓝 x := by
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (hE.isOpen_compl.mem_nhds hx)]
  have hNear : ∀ᶠ y in Filter.map (Subtype.val : (Eᶜ : Set (Space n)) → Space n) (𝓝 xs),
      {i | y ∈ (cube i).enlarged} ⊆ {i | x ∈ (cube i).enlarged} := hEvent
  rw [hMap] at hNear
  filter_upwards [hNear] with y hy i hi
  exact hFin.mem_toFinset.mpr (hy hi)

/-- The finite-overlap and scale assumptions control the actual locally finite quotient. -/
theorem normalizedCutoff_gradient_bound {cube parent : ι → Cube n}
    (hE : IsClosed E) (hn : 0 < n) (hx : x ∉ E)
    (hRetained : ∀ i, (cube i).IsRetained (parent i) E)
    (η : ι → (Space n) → ℝ)
    (hLocal : LocallyFinite fun i => (Subtype.val : (Eᶜ : Set (Space n)) → Space n) ⁻¹' (cube i).enlarged)
    (hSupp : ∀ i, support (η i) ⊆ (cube i).enlarged)
    (hCover : ∃ i, x ∈ (cube i).closed)
    (hOne : ∀ i, x ∈ (cube i).closed → η i x = 1)
    (hValues : ∀ i, η i x ∈ Icc (0 : ℝ) 1)
    (hDiff : ∀ i, DifferentiableAt ℝ (η i) x)
    {B : ℝ} (hB : 0 ≤ B) (hGrad : ∀ i, x ∈ (cube i).enlarged →
      ‖gradient (η i) x‖ ≤ B / (cube i).side)
    {N : ℕ} (hOverlap : {i | x ∈ (cube i).enlarged}.ncard ≤ N)
    {q : ι} (hqx : x ∈ (cube q).enlarged) :
    let S := cutoffDenominator η
    1 ≤ S x ∧ (∑ᶠ i, normalizedCutoff η i x) = 1 ∧
      ∃ D : (Space n) →L[ℝ] ℝ, HasFDerivAt S D x ∧
        ‖D‖ ≤ (N : ℝ) * ((59 / 21) * (B / (cube q).side)) ∧
        HasFDerivAt (normalizedCutoff η q)
          ((S x)⁻¹ • fderiv ℝ (η q) x - (η q x / (S x) ^ 2) • D) x ∧
        ‖gradient (normalizedCutoff η q) x‖ ≤ (1 + (N : ℝ) * (59 / 21)) * B / (cube q).side := by
  classical
  let S := cutoffDenominator η
  let Dq := fderiv ℝ (η q) x
  obtain ⟨A, hActive, hNear⟩ := exists_finset_enlargements_nhds hE hx hLocal
  have hAset : (A : Set ι) = {i | x ∈ (cube i).enlarged} := by
    ext i
    exact hActive i
  have hCard : A.card ≤ N := by
    simpa only [← hAset, ncard_coe_finset] using hOverlap
  have hLocalSum : S =ᶠ[𝓝 x] (fun y => ∑ i ∈ A, η i y) := by
    filter_upwards [hNear] with y hy
    exact finsum_eq_sum_of_support_subset _ (fun i hi => hy i (hSupp i hi))
  have hAtLeast : 1 ≤ S x := by
    obtain ⟨i, hi⟩ := hCover
    rw [hLocalSum.eq_of_nhds, ← hOne i hi]
    exact Finset.single_le_sum (fun j _ => (hValues j).1)
      ((hActive i).mpr ((cube i).closed_subset_enlarged hi))
  have hSpos : 0 < S x := zero_lt_one.trans_le hAtLeast
  have hSum : (∑ᶠ i, normalizedCutoff η i x) = 1 := by
    calc
      _ = ∑ i ∈ A, η i x / S x := by
        refine finsum_eq_sum_of_support_subset _ (fun i hi => (hActive i).mpr (hSupp i ?_))
        exact fun hZero => hi (show normalizedCutoff η i x = 0 by simp [normalizedCutoff, hZero])
      _ = (∑ i ∈ A, η i x) / S x := by rw [Finset.sum_div]
      _ = 1 := by rw [← hLocalSum.eq_of_nhds, div_self hSpos.ne']
  let D : (Space n) →L[ℝ] ℝ := ∑ i ∈ A, fderiv ℝ (η i) x
  have hD : HasFDerivAt S D x :=
    (HasFDerivAt.fun_sum fun i (_ : i ∈ A) => (hDiff i).hasFDerivAt).congr_of_eventuallyEq hLocalSum
  have hDerBound (i : ι) (hi : x ∈ (cube i).enlarged) :
      ‖fderiv ℝ (η i) x‖ ≤ B / (cube i).side := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hGrad i hi
  have hDNorm : ‖D‖ ≤ (N : ℝ) * ((59 / 21) * (B / (cube q).side)) := by
    change ‖∑ i ∈ A, fderiv ℝ (η i) x‖ ≤ _
    calc
      _ ≤ ∑ i ∈ A, ‖fderiv ℝ (η i) x‖ := norm_sum_le A _
      _ ≤ ∑ _i ∈ A, (59 / 21) * (B / (cube q).side) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hxi := (hActive i).mp hi
        have hScale := (Cube.side_ratio_of_enlarged_intersection hn (hRetained q) (hRetained i)
          hqx hxi).2
        calc
          _ ≤ B / (cube i).side := hDerBound i hxi
          _ = ((cube q).side / (cube i).side) * (B / (cube q).side) := by
            field_simp [(cube q).side_pos.ne', (cube i).side_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hScale (div_nonneg hB (cube q).side_pos.le)
      _ = (A.card : ℝ) * ((59 / 21) * (B / (cube q).side)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (mul_nonneg (by norm_num) (div_nonneg hB (cube q).side_pos.le))
  have hInv := (hasDerivAt_inv hSpos.ne').comp_hasFDerivAt x hD
  have hQuot : HasFDerivAt (normalizedCutoff η q)
      ((S x)⁻¹ • Dq - (η q x / (S x) ^ 2) • D) x := by
    change HasFDerivAt (fun y => η q y / S y) _ x
    simpa only [Dq, Function.comp_def, div_eq_mul_inv, smul_smul, smul_neg, neg_smul,
      sub_eq_add_neg, add_comm] using (hDiff q).hasFDerivAt.fun_mul hInv
  have hInvBound : |(S x)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos hSpos]
    exact inv_le_one_of_one_le₀ hAtLeast
  have hCoeffBound : |η q x / (S x) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (hValues q).1, abs_of_nonneg (sq_nonneg (S x))]
    exact (div_le_one₀ (pow_pos hSpos 2)).mpr ((hValues q).2.trans (one_le_pow₀ hAtLeast))
  refine ⟨hAtLeast, hSum, D, hD, hDNorm, hQuot, ?_⟩
  calc
    ‖gradient (normalizedCutoff η q) x‖ = ‖(S x)⁻¹ • Dq - (η q x / (S x) ^ 2) • D‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map, hQuot.fderiv]
    _ ≤ ‖(S x)⁻¹ • Dq‖ + ‖(η q x / (S x) ^ 2) • D‖ := norm_sub_le _ _
    _ = |(S x)⁻¹| * ‖Dq‖ + |η q x / (S x) ^ 2| * ‖D‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖Dq‖ + ‖D‖ := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_right hInvBound (norm_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right hCoeffBound (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ B / (cube q).side + (N : ℝ) * ((59 / 21) * (B / (cube q).side)) :=
      add_le_add (hDerBound q hqx) hDNorm
    _ = _ := by ring

end

end MathLibrary.Analysis.WhitneyCubePartitionBounds
