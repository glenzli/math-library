import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The smooth jet map has no continuous linear right inverse

Smooth functions are continuous maps on the original closed interval, with
smoothness tested by derivatives within that interval. Already the zeroth
uniform norm prevents a continuous linear section.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The domain of the smooth functions in the jet problem. -/
def smoothJetInterval : Set ℝ := Icc (-1) 1

instance : CompactSpace smoothJetInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private theorem smoothJetInterval_uniqueDiffOn : UniqueDiffOn ℝ smoothJetInterval :=
  uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)

/-- An ambient representative for derivatives taken within the original interval. -/
noncomputable def smoothJetZeroExtension (f : C(smoothJetInterval, ℝ)) (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ smoothJetInterval then f ⟨x, hx⟩ else 0

private theorem smoothJetZeroExtension_zero :
    smoothJetZeroExtension (0 : C(smoothJetInterval, ℝ)) = fun _ => 0 := by
  funext x
  by_cases hx : x ∈ smoothJetInterval <;> simp [smoothJetZeroExtension, hx]

/-- The space of smooth functions on the closed interval, identified with
the underlying continuous maps. -/
noncomputable def smoothJetFunctions : Submodule ℝ C(smoothJetInterval, ℝ) where
  carrier := {f | ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension f) smoothJetInterval}
  zero_mem' := by
    change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension (0 : C(smoothJetInterval, ℝ))) smoothJetInterval
    rw [smoothJetZeroExtension_zero]
    exact contDiffOn_const
  add_mem' := by
    intro f g hf hg
    change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension f) smoothJetInterval at hf
    change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension g) smoothJetInterval at hg
    exact (hf.add hg).congr fun x hx => by simp [smoothJetZeroExtension, hx]
  smul_mem' := by
    intro c f hf
    change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension f) smoothJetInterval at hf
    exact (hf.const_smul c).congr fun x hx => by simp [smoothJetZeroExtension, hx]

/-- Any smooth ambient representative gives the same smooth function on
the interval. The zero extension supplies a representative for the converse. -/
theorem mem_smoothJetFunctions_iff (f : C(smoothJetInterval, ℝ)) :
    f ∈ smoothJetFunctions ↔ ∃ g : ℝ → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) g smoothJetInterval ∧
      ∀ x : smoothJetInterval, g x = f x := by
  constructor
  · intro hf
    exact ⟨smoothJetZeroExtension f, hf, fun x => by simp [smoothJetZeroExtension, x.property]⟩
  · rintro ⟨g, hg, hEq⟩
    exact hg.congr fun x hx => by simpa [smoothJetZeroExtension, hx] using (hEq ⟨x, hx⟩).symm

/-- The nth derivative as a continuous function on the closed interval. -/
noncomputable def smoothJetDerivativeRestriction (n : ℕ)
    (f : smoothJetFunctions) : C(smoothJetInterval, ℝ) :=
  ⟨fun x => iteratedDerivWithin n (smoothJetZeroExtension f.val) smoothJetInterval x,
   continuousOn_iff_continuous_restrict.mp
     ((show ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothJetZeroExtension f.val) smoothJetInterval
        from f.property).continuousOn_iteratedDerivWithin
       (WithTop.coe_le_coe.mpr le_top) smoothJetInterval_uniqueDiffOn)⟩

/-- The topology of uniform convergence at each derivative order. The target
continuous-map spaces on the compact interval carry their supremum norm. -/
@[implicit_reducible] noncomputable def smoothJetUniformTopology : TopologicalSpace smoothJetFunctions :=
  ⨅ n : ℕ, TopologicalSpace.induced (smoothJetDerivativeRestriction n) inferInstance

/-- The jet consists of the actual iterated derivatives within the interval at zero. -/
noncomputable def smoothJetAtZero (f : smoothJetFunctions) (n : ℕ) : ℝ :=
  iteratedDerivWithin n (smoothJetZeroExtension f.val) smoothJetInterval 0

theorem smoothJetDerivativeRestriction_zero (f : smoothJetFunctions) :
    smoothJetDerivativeRestriction 0 f = f.val := by
  ext x
  simp [smoothJetDerivativeRestriction, smoothJetZeroExtension]

/-- The zeroth derivative projection is continuous for the all-orders topology. -/
theorem continuous_smoothJet_zero_order :
    @Continuous _ _ smoothJetUniformTopology inferInstance
      (fun f : smoothJetFunctions => (f : C(smoothJetInterval, ℝ))) := by
  have h : @Continuous _ _ smoothJetUniformTopology inferInstance
      (smoothJetDerivativeRestriction 0) :=
    continuous_iff_le_induced.mpr (iInf_le
      (fun n : ℕ => TopologicalSpace.induced (smoothJetDerivativeRestriction n) inferInstance) 0)
  convert h using 1
  funext f
  exact (smoothJetDerivativeRestriction_zero f).symm

private theorem product_to_normed_kills_a_coordinate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : (ℕ → ℝ) →ₗ[ℝ] F) (hT : Continuous T) : ∃ n, T (Pi.single n 1) = 0 := by
  classical
  have hNear : {a : ℕ → ℝ | ‖T a‖ < 1} ∈ 𝓝 (0 : ℕ → ℝ) :=
    (isOpen_lt (continuous_norm.comp hT) continuous_const).mem_nhds (by simp)
  rw [nhds_pi] at hNear
  obtain ⟨s, U, hU, hSub⟩ := Filter.mem_pi'.mp hNear
  let n := s.sup id + 1
  have hn : n ∉ s := by
    intro h
    have hs := Finset.le_sup (f := id) h
    dsimp [n] at hs
    omega
  let e : ℕ → ℝ := Pi.single n 1
  have hSmall (c : ℝ) : ‖T (c • e)‖ < 1 := by
    refine hSub (show c • e ∈ Set.pi (↑s) U from fun i hi => ?_)
    have hi' : i ≠ n := fun h => hn (h ▸ hi)
    have h0 : (c • e) i = 0 := by simp [e, hi']
    rw [h0]
    exact mem_of_mem_nhds (hU i)
  refine ⟨n, ?_⟩
  change T e = 0
  by_contra hne
  have hNorm : 0 < ‖T e‖ := norm_pos_iff.mpr hne
  have h := hSmall ‖T e‖⁻¹
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNorm.le),
    inv_mul_cancel₀ hNorm.ne'] at h
  exact (lt_irrefl _ h)

/-- A linear right inverse to the actual jet map cannot even be continuous
after taking its values in the zeroth supremum-norm space. -/
theorem no_continuous_smooth_jet_section_zero_order :
    ¬ ∃ E : (ℕ → ℝ) →ₗ[ℝ] smoothJetFunctions,
      Continuous (fun a => (E a : C(smoothJetInterval, ℝ))) ∧ Function.RightInverse E smoothJetAtZero := by
  rintro ⟨E, hContinuous, hJet⟩
  let T : (ℕ → ℝ) →ₗ[ℝ] C(smoothJetInterval, ℝ) := smoothJetFunctions.subtype.comp E
  obtain ⟨n, hZero⟩ := product_to_normed_kills_a_coordinate T hContinuous
  let e : ℕ → ℝ := Pi.single n 1
  have hExtension : smoothJetZeroExtension (E e).val = fun _ => 0 := by
    change (E e).val = 0 at hZero
    rw [hZero, smoothJetZeroExtension_zero]
  have h := congrFun (hJet e) n
  change iteratedDerivWithin n (smoothJetZeroExtension (E e).val) smoothJetInterval 0 = e n at h
  simp [hExtension, e] at h

/-- There is no continuous linear right inverse from the product space of
real sequences to the smooth functions with all derivative uniform norms. -/
theorem no_continuous_smooth_jet_section :
    ¬ ∃ E : (ℕ → ℝ) →ₗ[ℝ] smoothJetFunctions,
      @Continuous _ _ inferInstance smoothJetUniformTopology E ∧ Function.RightInverse E smoothJetAtZero := by
  rintro ⟨E, hE, hJet⟩
  letI : TopologicalSpace smoothJetFunctions := smoothJetUniformTopology
  exact no_continuous_smooth_jet_section_zero_order ⟨E, continuous_smoothJet_zero_order.comp hE, hJet⟩

end MathLibrary.Analysis
