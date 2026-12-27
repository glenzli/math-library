import MathLibrary.Topology.CurveArclength
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Abstract length spaces have approximate midpoints; proper ones have exact midpoints
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MathLibrary.Topology.LengthSpaceMidpoints

open CurveArclength

variable {X : Type*} [MetricSpace X]

/-- The textbook's equivalent quantified definition of length space:
the distance is approached by actual continuous curves of nearly minimal
length. Extended variation is the strict partition length. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X,
    ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + ε)

/-- The intrinsic extended distance, including the empty family case. -/
noncomputable def intrinsicDistance (x y : X) : ℝ≥0∞ :=
  ⨅ γ : {γ : ℝ → X // ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y},
    eVariationOn γ.1 (Icc 0 1)

/-- The textbook quantified length-space definition is exactly the
equality of actual intrinsic distance and the given metric. -/
theorem isLengthSpace_iff_intrinsicDistance :
    IsLengthSpace X ↔ ∀ x y : X, intrinsicDistance x y = ENNReal.ofReal (dist x y) := by
  constructor
  · intro h x y
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨γ, hc, hx, hy, hlen⟩ := h x y ε hε
      have hb : intrinsicDistance x y ≤ eVariationOn γ (Icc 0 1) := by
        unfold intrinsicDistance
        let g : {f : ℝ → X // ContinuousOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y} := ⟨γ, hc, hx, hy⟩
        exact iInf_le (fun f : {f : ℝ → X // ContinuousOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y} => eVariationOn f.1 (Icc 0 1)) g
      have hg := hb.trans hlen
      have heq : ENNReal.ofReal (dist x y + (ε : ℝ)) =
          ENNReal.ofReal (dist x y) + (ε : ENNReal) := by
        rw [ENNReal.ofReal_add (dist_nonneg : 0 ≤ dist x y) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
      exact hg.trans_eq heq
    · apply le_iInf
      intro γ
      have hl := eVariationOn.edist_le γ.1 (s := Icc (0:ℝ) 1) (x := 0) (y := 1)
        (by norm_num) (by norm_num)
      rwa [γ.property.2.1, γ.property.2.2, edist_dist] at hl
  · intro h x y ε hε
    have hl : intrinsicDistance x y < ENNReal.ofReal (dist x y + ε) := by
      rw [h x y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      linarith
    obtain ⟨γ, hg⟩ := iInf_lt_iff.mp hl
    exact ⟨γ.1, γ.property.1, γ.property.2.1, γ.property.2.2, hg.le⟩

/-- Math Workspace anchor: h-b202da64fc9216f8
Arbitrary pairs of points in an abstract length space admit actual
approximate midpoints at each positive error tolerance. -/
theorem exists_approximate_midpoint (hX : IsLengthSpace X) (x y : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : X, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨γ, hc, hx, hy, hlen⟩ := hX x y (2*ε) (by positivity)
  have hf : BoundedVariationOn γ (Icc 0 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
  let L := (eVariationOn γ (Icc 0 1)).toReal
  let s := variationOnFromTo γ (Icc 0 1) 0
  let α := naturalParameterization γ (Icc 0 1) 0
  obtain ⟨hs, _, _, _, hfactor, hlip, _, _⟩ := cumulative_and_arclength h01 hf hc
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLbound : L ≤ dist x y + 2*ε := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ dist x y + 2*ε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have hs0 : s 0 = 0 := variationOnFromTo.self _ _ _
  have hs1 : s 1 = L := hs 1 ⟨h01,le_rfl⟩
  have hαx : α 0 = x := by
    have h : α (s 0) = γ 0 := hfactor ⟨le_rfl,h01⟩
    rwa [hs0,hx] at h
  have hαy : α L = y := by
    have h : α (s 1) = γ 1 := hfactor ⟨h01,le_rfl⟩
    rwa [hs1,hy] at h
  have hmid : L/2 ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have hlip' : LipschitzOnWith 1 α (Icc 0 L) := hlip
  have hdist1 := hlip'.dist_le_mul 0 ⟨le_rfl,hL⟩ (L/2) hmid
  have hdist2 := hlip'.dist_le_mul (L/2) hmid L ⟨hL,le_rfl⟩
  refine ⟨α (L/2), ?_, ?_⟩
  · rw [hαx, NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonpos (by linarith : (0:ℝ) - L/2 ≤ 0)] at hdist1
    linarith
  · rw [hαy, NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonpos (by linarith : L/2 - L ≤ 0)] at hdist2
    linarith

/-- Math Workspace anchor: h-b202da64fc9216f8
For a proper metric length space, actual exact midpoints follow by
taking a convergent subsequence of approximate midpoints in a compact ball. -/
theorem exists_exact_midpoint [ProperSpace X] (hX : IsLengthSpace X) (x y : X) :
    ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  classical
  have hpos (n : ℕ) : (0 : ℝ) < 1 / (n+1 : ℝ) := by positivity
  choose z hzx hzy using fun n : ℕ => exists_approximate_midpoint hX x y (hpos n)
  have hball (n : ℕ) : z n ∈ closedBall x (dist x y / 2 + 1) := by
    rw [mem_closedBall,dist_comm]
    have hle : (1 : ℝ) / (n+1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [hzx n]
  obtain ⟨w, _, k, hk, hconv⟩ := (isCompact_closedBall x (dist x y / 2 + 1)).tendsto_subseq hball
  have hbound : Tendsto (fun n : ℕ => dist x y / 2 + 1 / ((k n : ℝ)+1)) atTop
      (𝓝 (dist x y / 2)) := by
    have hc : Tendsto (fun _ : ℕ => dist x y / 2) atTop (𝓝 (dist x y / 2)) := tendsto_const_nhds
    have he : Tendsto (fun n : ℕ => 1 / ((k n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
    simpa only [add_zero] using hc.add he
  have h1 : dist x w ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hconv) hbound (fun n => hzx (k n))
  have h2 : dist w y ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto' (hconv.dist tendsto_const_nhds) hbound (fun n => hzy (k n))
  have ht := dist_triangle x w y
  exact ⟨w, by linarith, by linarith⟩

end MathLibrary.Topology.LengthSpaceMidpoints
