import MathLibrary.SheafTheory.PresheafGluing
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Continuous and bounded continuous functions in the chapter 1 exercises -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

/-- An open interval of the real line, as an object of the category of opens.

Math Workspace anchor: h-04087395fdd7d054 -/
def realInterval (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- The two members of the cover in Exercise 1.1, ordered as left then right.

Math Workspace anchor: h-04087395fdd7d054 -/
def intervalCover : Bool → Opens ℝ
  | false => realInterval (-2) 1
  | true => realInterval 0 2

/-- The union of the two intervals in Exercise 1.1 is the open interval `(-2,2)`.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem intervalCover_iSup : iSup intervalCover = realInterval (-2) 2 := by
  ext x
  change x ∈ iSup intervalCover ↔ x ∈ realInterval (-2) 2
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨i, hi⟩
    cases i
    · change -2 < x ∧ x < 1 at hi
      exact ⟨hi.1, by linarith [hi.2]⟩
    · change 0 < x ∧ x < 2 at hi
      exact ⟨by linarith [hi.1], hi.2⟩
  · intro hx
    change -2 < x ∧ x < 2 at hx
    by_cases h : x < 1
    · exact ⟨false, hx.1, h⟩
    · exact ⟨true, by linarith, hx.2⟩

private abbrev realContinuous := TopCat.presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)

/-- The left and right local functions specified in Exercise 1.1.

Math Workspace anchor: h-04087395fdd7d054 -/
noncomputable def intervalSections (i : Bool) : ContinuousMap ↥(intervalCover i) ℝ := by
  cases i
  · exact ⟨fun x => ((x : ℝ) + |(x : ℝ)|) / 2,
      (continuous_subtype_val.add continuous_subtype_val.abs).div_const 2⟩
  · exact ⟨fun x => (x : ℝ) + ((x : ℝ) - 1 + |(x : ℝ) - 1|) / 2,
      continuous_subtype_val.add
        (((continuous_subtype_val.sub continuous_const).add
          (continuous_subtype_val.sub continuous_const).abs).div_const 2)⟩

/-- The continuous function on the union in Exercise 1.1.

Math Workspace anchor: h-04087395fdd7d054 -/
noncomputable def intervalGluing : ContinuousMap ↥(iSup intervalCover : Opens ℝ) ℝ :=
  ⟨fun x => max (x : ℝ) 0 + max ((x : ℝ) - 1) 0,
    (continuous_subtype_val.max continuous_const).add
      ((continuous_subtype_val.sub continuous_const).max continuous_const)⟩

/-- The three branches of the answer's gluing formula, including both boundary points.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem intervalGluing_apply (x : ↥(iSup intervalCover : Opens ℝ)) :
    intervalGluing x =
      if (x : ℝ) ≤ 0 then 0 else if (x : ℝ) ≤ 1 then (x : ℝ) else 2 * (x : ℝ) - 1 := by
  change max (x : ℝ) 0 + max ((x : ℝ) - 1) 0 = _
  split_ifs with h0 h1
  · rw [max_eq_right h0, max_eq_right (by linarith : (x : ℝ) - 1 ≤ 0), add_zero]
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h0)), max_eq_right (sub_nonpos.mpr h1), add_zero]
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h0)), max_eq_left (sub_nonneg.mpr (le_of_not_ge h1))]
    ring

/-- The piecewise answer restricts to both of the original sections.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem intervalGluing_isGluing : realContinuous.IsGluing intervalCover
    (fun i => TopCat.ofHom (intervalSections i)) (TopCat.ofHom intervalGluing) := by
  intro i
  apply TopCat.ext
  intro x
  change ↥(intervalCover i) at x
  cases i
  · change max (x : ℝ) 0 + max ((x : ℝ) - 1) 0 = ((x : ℝ) + |(x : ℝ)|) / 2
    have hx : (x : ℝ) < 1 := x.property.2
    rw [max_eq_right (sub_nonpos.mpr hx.le), add_zero]
    by_cases h : 0 ≤ (x : ℝ)
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (le_of_not_ge h)]
      ring
  · change max (x : ℝ) 0 + max ((x : ℝ) - 1) 0 =
      (x : ℝ) + ((x : ℝ) - 1 + |(x : ℝ) - 1|) / 2
    have hx : 0 < (x : ℝ) := x.property.1
    rw [max_eq_left hx.le]
    by_cases h : 0 ≤ (x : ℝ) - 1
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (le_of_not_ge h)]
      ring

/-- The two unmodified local functions form a matching family and have the displayed
continuous function as their unique gluing.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem intervalSections_glue :
    realContinuous.IsCompatible intervalCover (fun i => TopCat.ofHom (intervalSections i)) ∧
      ∀ f, realContinuous.IsGluing intervalCover (fun i => TopCat.ofHom (intervalSections i)) f →
        f = TopCat.ofHom intervalGluing := by
  have hm : realContinuous.IsCompatible intervalCover (fun i => TopCat.ofHom (intervalSections i)) := by
    have h := (restrictionToMatching realContinuous intervalCover (TopCat.ofHom intervalGluing)).2
    change realContinuous.IsCompatible intervalCover
      (coverRestrictions realContinuous intervalCover (TopCat.ofHom intervalGluing)) at h
    have hr : coverRestrictions realContinuous intervalCover (TopCat.ofHom intervalGluing) =
        fun i => TopCat.ofHom (intervalSections i) :=
      funext intervalGluing_isGluing
    rw [hr] at h
    exact h
  refine ⟨hm, ?_⟩
  have hsh : realContinuous.IsSheaf := (TopCat.sheafToTop (TopCat.of ℝ)).2
  obtain ⟨s, _, hu⟩ := hsh.isSheafUniqueGluing_types _ hm
  exact fun f hf => (hu f hf).trans (hu (TopCat.ofHom intervalGluing) intervalGluing_isGluing).symm

/-- Both original formulas give the coordinate on their overlap.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem intervalSections_overlap (x : ↥(intervalCover false ⊓ intervalCover true : Opens ℝ)) :
    intervalSections false ⟨x, x.property.1⟩ = (x : ℝ) ∧
      intervalSections true ⟨x, x.property.2⟩ = (x : ℝ) := by
  have h₀ : 0 ≤ (x : ℝ) := x.property.2.1.le
  have h₁ : (x : ℝ) - 1 ≤ 0 := sub_nonpos.mpr x.property.1.2.le
  constructor
  · change ((x : ℝ) + |(x : ℝ)|) / 2 = (x : ℝ)
    rw [abs_of_nonneg h₀]
    ring
  · change (x : ℝ) + ((x : ℝ) - 1 + |(x : ℝ) - 1|) / 2 = (x : ℝ)
    rw [abs_of_nonpos h₁]
    ring

/-- The left section and the right section translated by one.

Math Workspace anchor: h-04087395fdd7d054 -/
noncomputable def shiftedIntervalSections (i : Bool) :
    ContinuousMap ↥(intervalCover i) ℝ := by
  cases i
  · exact intervalSections false
  · exact ⟨fun x => intervalSections true x + 1,
      (intervalSections true).continuous.add continuous_const⟩

/-- Adding one to the right function destroys agreement on the actual overlap.

Math Workspace anchor: h-04087395fdd7d054 -/
theorem shiftedIntervalSections_not_compatible :
    ¬ realContinuous.IsCompatible intervalCover (fun i => TopCat.ofHom (shiftedIntervalSections i)) := by
  intro h
  let x : ↥(intervalCover false ⊓ intervalCover true : Opens ℝ) :=
    ⟨(1 / 2 : ℝ), by
      change (-2 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
        (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2)
      norm_num⟩
  have heq := congrArg (fun f : (Opens.toTopCat (TopCat.of ℝ)).obj
    (intervalCover false ⊓ intervalCover true) ⟶ TopCat.of ℝ => f x) (h false true)
  change ((1 / 2 : ℝ) + |(1 / 2 : ℝ)|) / 2 =
    (1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1 + |(1 / 2 : ℝ) - 1|) / 2 + 1 at heq
  norm_num at heq

/-- The presheaf of bounded continuous real functions, using actual function restriction.

Math Workspace anchor: h-b9416790dbf2f770 -/
def boundedRealPresheaf (X : TopCat.{u}) : X.Presheaf (Type u) where
  obj U := BoundedContinuousFunction ↥U.unop ℝ
  map f s := s.compContinuous ((Opens.toTopCat X).map f.unop).hom
  map_id _ := by
    funext s
    exact BoundedContinuousFunction.ext (fun _ => rfl)
  map_comp _ _ := by
    funext s
    exact BoundedContinuousFunction.ext (fun _ => rfl)

/-- Forget the boundedness constraint, keeping the same continuous function.

Math Workspace anchor: h-b9416790dbf2f770 -/
def boundedRealForget (X : TopCat.{0}) :
    boundedRealPresheaf X ⟶ TopCat.presheafToTop X (TopCat.of ℝ) where
  app U f := TopCat.ofHom (show BoundedContinuousFunction ↥U.unop ℝ from f).toContinuousMap
  naturality _ _ _ := rfl

/-- Bounded continuous maps are separated on every open cover.

Math Workspace anchor: h-b9416790dbf2f770 -/
theorem boundedRealPresheaf_isSeparated (X : TopCat.{u}) :
    Presieve.IsSeparated (Opens.grothendieckTopology X) (boundedRealPresheaf X) := by
  apply (isSeparated_iff_coverRestrictions_injective _).mpr
  intro ι U s t h
  change BoundedContinuousFunction ↥(iSup U : Opens X) ℝ at s t
  apply BoundedContinuousFunction.ext
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
  exact congrArg (fun f : BoundedContinuousFunction ↥(U i) ℝ => f ⟨x, hi⟩)
    (congrFun h i)

/-- The intervals with positive integer radii, indexed by their radius minus one.

Math Workspace anchor: h-b9416790dbf2f770 -/
noncomputable def realExhaustion (n : ℕ) : Opens ℝ :=
  realInterval (-((n : ℝ) + 1)) ((n : ℝ) + 1)

/-- These intervals cover the entire real line.

Math Workspace anchor: h-b9416790dbf2f770 -/
theorem realExhaustion_iSup : iSup realExhaustion = ⊤ := by
  ext x
  change x ∈ iSup realExhaustion ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact Opens.mem_iSup.mpr ⟨n, abs_lt.mp (by linarith [hn] : |x| < (n : ℝ) + 1)⟩

/-- The identity on each interval is a section of the bounded presheaf.

Math Workspace anchor: h-b9416790dbf2f770 -/
noncomputable def realExhaustionSections (n : ℕ) :
    BoundedContinuousFunction ↥(realExhaustion n) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun (x : ↥(realExhaustion n)) => (x : ℝ))
    continuous_subtype_val ((n : ℝ) + 1) fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr x.property).le

/-- The local identities agree on every overlap.

Math Workspace anchor: h-b9416790dbf2f770 -/
theorem realExhaustionSections_compatible :
    (boundedRealPresheaf (TopCat.of ℝ)).IsCompatible realExhaustion realExhaustionSections := by
  intro i j
  exact @BoundedContinuousFunction.ext ↥(realExhaustion i ⊓ realExhaustion j : Opens ℝ) ℝ
    _ _ _ _ (fun _ => rfl)

/-- The local identities glue to the continuous identity in the ordinary continuous sheaf.

Math Workspace anchor: h-b9416790dbf2f770 -/
theorem realExhaustion_has_continuousGluing :
    realContinuous.IsGluing realExhaustion
      (fun n => (boundedRealForget (TopCat.of ℝ)).app (op (realExhaustion n))
        (realExhaustionSections n)) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) :=
  fun _ => rfl

/-- No bounded function can glue the local identities on the whole real line.

Math Workspace anchor: h-b9416790dbf2f770 -/
theorem realExhaustion_has_no_boundedGluing :
    ¬ ∃ f, (boundedRealPresheaf (TopCat.of ℝ)).IsGluing realExhaustion realExhaustionSections f := by
  rintro ⟨f, hf⟩
  change BoundedContinuousFunction ↥(iSup realExhaustion : Opens ℝ) ℝ at f
  let x : ℝ := ‖f‖ + 1
  have hx : x ∈ iSup realExhaustion := by rw [realExhaustion_iSup]; trivial
  obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
  have heq := congrArg (fun g : BoundedContinuousFunction ↥(realExhaustion n) ℝ =>
    g ⟨x, hn⟩) (hf n)
  change f (⟨x, hx⟩ : ↥(iSup realExhaustion : Opens ℝ)) = x at heq
  have hbound := f.norm_coe_le_norm (⟨x, hx⟩ : ↥(iSup realExhaustion : Opens ℝ))
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by dsimp [x]; positivity)] at hbound
  dsimp [x] at hbound
  linarith

end MathLibrary.SheafTheory
