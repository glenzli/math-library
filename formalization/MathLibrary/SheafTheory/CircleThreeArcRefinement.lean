import MathLibrary.SheafTheory.CircleAngleShift
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sets.Opens

/-! # The three-arc refinement of the circle's two-arc cover -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace ZeroObject

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The open arc of circular radius `1/5` about the indicated turn coordinate.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleRefinementArc (center : ℝ) : Opens UnitAddCircle :=
  ⟨Metric.ball (center : UnitAddCircle) (1 / 5), Metric.isOpen_ball⟩

local notation "V₀" => circleRefinementArc 0
local notation "V₁" => circleRefinementArc (1 / 3)
local notation "V₂" => circleRefinementArc (2 / 3)

private theorem turn_mem (z : UnitAddCircle) : circleCechAngle 0 z ∈ Ico 0 1 := by
  simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) z).property

private theorem turn_coe {t : ℝ} (ht : t ∈ Ico 0 1) :
    circleCechAngle 0 (t : UnitAddCircle) = t := by
  apply congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) _)
  simpa only [zero_add] using ht

private theorem arc_mem_coe (c t : ℝ) :
    (t : UnitAddCircle) ∈ circleRefinementArc c ↔ ∃ n : ℤ, |t - (c + n)| < 1 / 5 := by
  change (t : UnitAddCircle) ∈ Metric.ball (c : UnitAddCircle) (1 / 5) ↔ _
  rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  constructor
  · intro h
    exact ⟨round (t - c), by simpa only [← sub_sub] using h⟩
  · rintro ⟨n, hn⟩
    exact (round_le (t - c) n).trans_lt (by simpa only [← sub_sub] using hn)

private theorem arc_mem_turn (c : ℝ) (z : UnitAddCircle) (hc : c ∈ Icc 0 (2 / 3)) :
    z ∈ circleRefinementArc c ↔ |circleCechAngle 0 z - c| < 1 / 5 ∨
      |circleCechAngle 0 z - (c + 1)| < 1 / 5 := by
  let t := circleCechAngle 0 z
  have ht : t ∈ Ico 0 1 := turn_mem z
  have hq : (t : UnitAddCircle) = z := circleCechAngle_lift 0 z
  change z ∈ circleRefinementArc c ↔ |t - c| < 1 / 5 ∨ |t - (c + 1)| < 1 / 5
  rw [← hq, arc_mem_coe]
  constructor
  · rintro ⟨n, hn⟩
    have hlo : 0 ≤ n := by
      by_contra! h
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [ht.1, hc.2, (abs_lt.mp hn).2]
    have hhi : n ≤ 1 := by
      by_contra! h
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith [ht.2, hc.1, (abs_lt.mp hn).1]
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl
    · exact Or.inl (by simpa only [Int.cast_zero, add_zero] using hn)
    · exact Or.inr (by simpa only [Int.cast_one] using hn)
  · rintro (h | h)
    · exact ⟨0, by simpa only [Int.cast_zero, add_zero] using h⟩
    · exact ⟨1, by simpa only [Int.cast_one] using h⟩

/-- The open arc about zero wraps around the end of the turn interval.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_zero_iff (z : UnitAddCircle) :
    z ∈ V₀ ↔ circleCechAngle 0 z ∈ Ico 0 (1 / 5) ∪ Ioo (4 / 5) 1 := by
  have ht := turn_mem z
  rw [arc_mem_turn 0 z (by norm_num)]
  simp only [sub_zero, zero_add, abs_lt, mem_union, mem_Ico, mem_Ioo]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨by linarith, ht.2⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨by linarith, h₂⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

private theorem circleThreeArc_middle_iff (c : ℝ) (z : UnitAddCircle)
    (hc : c ∈ Icc (1 / 3) (2 / 3)) :
    z ∈ circleRefinementArc c ↔ circleCechAngle 0 z ∈ Ioo (c - 1 / 5) (c + 1 / 5) := by
  have ht := turn_mem z
  rw [arc_mem_turn c z ⟨by linarith [hc.1], hc.2⟩]
  simp only [abs_lt, mem_Ioo]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, _⟩)
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      linarith [hc.1, ht.2]
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- The arc about `1/3` is the interval `(2/15, 8/15)` in turn coordinates.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_one_iff (z : UnitAddCircle) :
    z ∈ V₁ ↔ circleCechAngle 0 z ∈ Ioo (2 / 15) (8 / 15) := by
  have hlo : (1 / 3 : ℝ) - 1 / 5 = 2 / 15 := by norm_num
  have hhi : (1 / 3 : ℝ) + 1 / 5 = 8 / 15 := by norm_num
  simpa only [hlo, hhi] using circleThreeArc_middle_iff (1 / 3) z (by norm_num)

/-- The arc about `2/3` is the interval `(7/15, 13/15)` in turn coordinates.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_two_iff (z : UnitAddCircle) :
    z ∈ V₂ ↔ circleCechAngle 0 z ∈ Ioo (7 / 15) (13 / 15) := by
  have hlo : (2 / 3 : ℝ) - 1 / 5 = 7 / 15 := by norm_num
  have hhi : (2 / 3 : ℝ) + 1 / 5 = 13 / 15 := by norm_num
  simpa only [hlo, hhi] using circleThreeArc_middle_iff (2 / 3) z (by norm_num)

/-- The three metric arcs cover the whole circle.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_cover : V₀ ⊔ V₁ ⊔ V₂ = ⊤ := by
  ext z
  change ((z ∈ V₀ ∨ z ∈ V₁) ∨ z ∈ V₂) ↔ True
  rw [circleThreeArc_zero_iff, circleThreeArc_one_iff, circleThreeArc_two_iff]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have ht := turn_mem z
  by_cases h₀ : circleCechAngle 0 z < 1 / 5
  · exact Or.inl (Or.inl (Or.inl ⟨ht.1, h₀⟩))
  by_cases h₁ : circleCechAngle 0 z < 8 / 15
  · exact Or.inl (Or.inr ⟨by linarith, h₁⟩)
  by_cases h₂ : circleCechAngle 0 z < 13 / 15
  · exact Or.inr ⟨by linarith, h₂⟩
  exact Or.inl (Or.inl (Or.inr ⟨by linarith, ht.2⟩))

/-- The first two arcs meet on the interval `(2/15, 1/5)`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_overlap₀₁ (z : UnitAddCircle) :
    z ∈ V₀ ⊓ V₁ ↔ circleCechAngle 0 z ∈ Ioo (2 / 15) (1 / 5) := by
  change z ∈ V₀ ∧ z ∈ V₁ ↔ _
  rw [circleThreeArc_zero_iff, circleThreeArc_one_iff]
  constructor
  · rintro ⟨(h₀ | h₀), h₁⟩
    · exact ⟨h₁.1, h₀.2⟩
    · exfalso
      linarith [h₀.1, h₁.2]
  · intro h
    exact ⟨Or.inl ⟨by linarith [h.1], h.2⟩, ⟨h.1, by linarith [h.2]⟩⟩

/-- The first and third arcs meet on the interval `(4/5, 13/15)`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_overlap₀₂ (z : UnitAddCircle) :
    z ∈ V₀ ⊓ V₂ ↔ circleCechAngle 0 z ∈ Ioo (4 / 5) (13 / 15) := by
  change z ∈ V₀ ∧ z ∈ V₂ ↔ _
  rw [circleThreeArc_zero_iff, circleThreeArc_two_iff]
  constructor
  · rintro ⟨(h₀ | h₀), h₂⟩
    · exfalso
      linarith [h₀.2, h₂.1]
    · exact ⟨h₀.1, h₂.2⟩
  · intro h
    exact ⟨Or.inr ⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩⟩

/-- The last two arcs meet on the interval `(7/15, 8/15)`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_overlap₁₂ (z : UnitAddCircle) :
    z ∈ V₁ ⊓ V₂ ↔ circleCechAngle 0 z ∈ Ioo (7 / 15) (8 / 15) := by
  change z ∈ V₁ ∧ z ∈ V₂ ↔ _
  rw [circleThreeArc_one_iff, circleThreeArc_two_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.1, h₁.2⟩,
    fun h => ⟨⟨by linarith [h.1], h.2⟩, ⟨h.1, by linarith [h.2]⟩⟩⟩

/-- There is no triple overlap in the three-arc cover.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_triple_empty : V₀ ⊓ V₁ ⊓ V₂ = ⊥ := by
  ext z
  change z ∈ V₀ ⊓ V₁ ∧ z ∈ V₂ ↔ False
  rw [circleThreeArc_overlap₀₁, circleThreeArc_two_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => by linarith [h₁.2, h₂.1], False.elim⟩

private theorem circleRefinementArc_image (c : ℝ) : (circleRefinementArc c : Set UnitAddCircle) =
    (fun t : ℝ => (t : UnitAddCircle)) '' Ioo (c - 1 / 5) (c + 1 / 5) := by
  ext z
  constructor
  · intro hz
    have hq := circleCechAngle_lift 0 z
    have hz' : (circleCechAngle 0 z : UnitAddCircle) ∈ circleRefinementArc c := by rwa [hq]
    obtain ⟨n, hn⟩ := (arc_mem_coe c _).mp hz'
    refine ⟨circleCechAngle 0 z - n, ⟨by linarith [(abs_lt.mp hn).1],
      by linarith [(abs_lt.mp hn).2]⟩, ?_⟩
    simpa only [Int.cast_neg, ← sub_eq_add_neg] using circleCechAngle_shift_lift 0 z (-n)
  · rintro ⟨t, ht, rfl⟩
    refine (arc_mem_coe c t).mpr ⟨0, ?_⟩
    simp only [Int.cast_zero, add_zero]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem circleRefinementArc_connected (c : ℝ) :
    IsConnected (circleRefinementArc c : Set UnitAddCircle) := by
  rw [circleRefinementArc_image]
  exact (isConnected_Ioo (by linarith : c - 1 / 5 < c + 1 / 5)).image _
    (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

private theorem circleThreeArc_connected_of_interval {U : Opens UnitAddCircle} {l u : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlt : l < u)
    (hU : ∀ z : UnitAddCircle, z ∈ U ↔ circleCechAngle 0 z ∈ Ioo l u) :
    IsConnected (U : Set UnitAddCircle) := by
  have hImage : (U : Set UnitAddCircle) = (fun t : ℝ => (t : UnitAddCircle)) '' Ioo l u := by
    ext z
    change z ∈ U ↔ _
    rw [hU]
    constructor
    · exact fun h => ⟨_, h, circleCechAngle_lift 0 z⟩
    · rintro ⟨t, ht, rfl⟩
      rwa [turn_coe ⟨hl.trans ht.1.le, ht.2.trans_le hu⟩]
  rw [hImage]
  exact (isConnected_Ioo hlt).image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- All three arcs and all three pairwise overlaps are connected and nonempty.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_connected :
    IsConnected (V₀ : Set UnitAddCircle) ∧ IsConnected (V₁ : Set UnitAddCircle) ∧
    IsConnected (V₂ : Set UnitAddCircle) ∧ IsConnected (↑(V₀ ⊓ V₁) : Set UnitAddCircle) ∧
    IsConnected (↑(V₀ ⊓ V₂) : Set UnitAddCircle) ∧ IsConnected (↑(V₁ ⊓ V₂) : Set UnitAddCircle) :=
  ⟨circleRefinementArc_connected _, circleRefinementArc_connected _, circleRefinementArc_connected _,
    circleThreeArc_connected_of_interval (by norm_num) (by norm_num) (by norm_num) circleThreeArc_overlap₀₁,
    circleThreeArc_connected_of_interval (by norm_num) (by norm_num) (by norm_num) circleThreeArc_overlap₀₂,
    circleThreeArc_connected_of_interval (by norm_num) (by norm_num) (by norm_num) circleThreeArc_overlap₁₂⟩

/-- The three arcs refine the old cover with assignment `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_refines :
    (V₀ : Set UnitAddCircle) ⊆ ({((-1 / 2 : ℝ) : UnitAddCircle)}ᶜ) ∧
    (V₁ : Set UnitAddCircle) ⊆ ({((0 : ℝ) : UnitAddCircle)}ᶜ) ∧
    (V₂ : Set UnitAddCircle) ⊆ ({((0 : ℝ) : UnitAddCircle)}ᶜ) := by
  have hhalf : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have h : -1 / 2 + 1 = (1 / 2 : ℝ) := by norm_num
    simpa only [h] using (AddCircle.coe_add_period (p := (1 : ℝ)) (-1 / 2 : ℝ)).symm
  have hcut : circleCechAngle 0 ((-1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [hhalf, turn_coe (by norm_num)]
  have hzero : circleCechAngle 0 ((0 : ℝ) : UnitAddCircle) = 0 := turn_coe (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz h
    change z = ((-1 / 2 : ℝ) : UnitAddCircle) at h
    have h' := (circleThreeArc_zero_iff z).mp hz
    rw [h, hcut] at h'
    norm_num at h'
  · intro z hz h
    change z = ((0 : ℝ) : UnitAddCircle) at h
    have h' := (circleThreeArc_one_iff z).mp hz
    rw [h, hzero] at h'
    norm_num at h'
  · intro z hz h
    change z = ((0 : ℝ) : UnitAddCircle) at h
    have h' := (circleThreeArc_two_iff z).mp hz
    rw [h, hzero] at h'
    norm_num at h'

/-- The `01` overlap lies on the old upper arc and the `02` overlap on the old lower arc.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_refinement_signs (z : UnitAddCircle) :
    let y : ℂ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero z : Circle)
    (z ∈ V₀ ⊓ V₁ → 0 < y.im) ∧ (z ∈ V₀ ⊓ V₂ → y.im < 0) := by
  constructor
  · intro h
    have h' := (circleThreeArc_overlap₀₁ z).mp h
    exact (circleCech_overlap_arcSigns z).1 ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · intro h
    have h' := (circleThreeArc_overlap₀₂ z).mp h
    exact (circleCech_overlap_arcSigns z).2 ⟨by linarith [h'.1], by linarith [h'.2]⟩

private def connectedIntegerSections (U : Opens UnitAddCircle) (h : IsConnected (U : Set UnitAddCircle)) :
    ℤ ≃+ LocallyConstant U ℤ := by
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp h
  let x : U := Classical.choice (inferInstance : Nonempty U)
  exact { LocallyConstant.constAddMonoidHom with
    invFun := fun f => f x
    left_inv := fun _ => rfl
    right_inv := fun f => (f.eq_const x).symm }

/-- The zeroth Čech cochains are the locally constant integer sections on the three arcs.

Math Workspace anchor: h-ed8ead54214a3b78 -/
abbrev circleThreeArcCochainZero :=
  LocallyConstant V₀ ℤ × LocallyConstant V₁ ℤ × LocallyConstant V₂ ℤ

/-- The first Čech cochains are the sections on the overlaps in the order `01`, `02`, `12`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
abbrev circleThreeArcCochainOne :=
  LocallyConstant (V₀ ⊓ V₁ : Opens UnitAddCircle) ℤ ×
  LocallyConstant (V₀ ⊓ V₂ : Opens UnitAddCircle) ℤ ×
  LocallyConstant (V₁ ⊓ V₂ : Opens UnitAddCircle) ℤ

/-- An integer in every degree-zero coordinate corresponds to a constant section.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcConstantsZero : (ℤ × ℤ × ℤ) ≃+ circleThreeArcCochainZero :=
  (connectedIntegerSections V₀ circleThreeArc_connected.1).prodCongr
    ((connectedIntegerSections V₁ circleThreeArc_connected.2.1).prodCongr
      (connectedIntegerSections V₂ circleThreeArc_connected.2.2.1))

/-- An integer in every overlap coordinate corresponds to a constant section on that overlap.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcConstantsOne : (ℤ × ℤ × ℤ) ≃+ circleThreeArcCochainOne :=
  (connectedIntegerSections (V₀ ⊓ V₁) circleThreeArc_connected.2.2.2.1).prodCongr
    ((connectedIntegerSections (V₀ ⊓ V₂) circleThreeArc_connected.2.2.2.2.1).prodCongr
      (connectedIntegerSections (V₁ ⊓ V₂) circleThreeArc_connected.2.2.2.2.2))

/-- There is only the zero section on the triple intersection.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_cochainTwo_subsingleton :
    Subsingleton (LocallyConstant (V₀ ⊓ V₁ ⊓ V₂ : Opens UnitAddCircle) ℤ) := by
  rw [circleThreeArc_triple_empty]
  exact ⟨fun f g => LocallyConstant.ext fun z => False.elim z.property⟩

private def restrictIntegerSections {U V : Opens UnitAddCircle} (h : U ≤ V) :
    LocallyConstant V ℤ →+ LocallyConstant U ℤ :=
  LocallyConstant.comapAddMonoidHom (ContinuousMap.inclusion h)

/-- The actual differential subtracts the first restriction from the second on each overlap.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcDifferential : circleThreeArcCochainZero →+ circleThreeArcCochainOne where
  toFun s := (restrictIntegerSections inf_le_right s.2.1 - restrictIntegerSections inf_le_left s.1,
    restrictIntegerSections inf_le_right s.2.2 - restrictIntegerSections inf_le_left s.1,
    restrictIntegerSections inf_le_right s.2.2 - restrictIntegerSections inf_le_left s.2.1)
  map_zero' := by simp
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals abel_nf

private def firstInteger : ℤ × ℤ × ℤ →+ ℤ := AddMonoidHom.fst _ _

private def secondInteger : ℤ × ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))

private def thirdInteger : ℤ × ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))

/-- The Čech coboundary in constant-section coordinates, ordered `01`, `02`, `12`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcCoboundary : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) :=
  (secondInteger - firstInteger).prod ((thirdInteger - firstInteger).prod (thirdInteger - secondInteger))

/-- Restricting actual sections gives the stated coordinate coboundary.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_differential_coordinates (a : ℤ × ℤ × ℤ) :
    circleThreeArcDifferential (circleThreeArcConstantsZero a) =
      circleThreeArcConstantsOne (circleThreeArcCoboundary a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals exact LocallyConstant.ext (fun _ => rfl)

/-- The boundaries are exactly the triples satisfying the stated compatibility equation.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_boundary_iff (d : ℤ × ℤ × ℤ) :
    d ∈ circleThreeArcCoboundary.range ↔ d.1 + d.2.2 = d.2.1 := by
  constructor
  · rintro ⟨a, rfl⟩
    change a.2.1 - a.1 + (a.2.2 - a.2.1) = a.2.2 - a.1
    ring
  · intro h
    refine ⟨(0, d.1, d.2.1), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact sub_zero _
    · exact sub_zero _
    · change d.2.1 - d.1 = d.2.2
      omega

private def circleThreeArcCoordinate : ℤ × ℤ × ℤ →+ ℤ := firstInteger + thirdInteger - secondInteger

private def sectionCoordinate : circleThreeArcCochainOne →+ ℤ :=
  circleThreeArcCoordinate.comp circleThreeArcConstantsOne.symm.toAddMonoidHom

private theorem circleThreeArc_range_eq_ker : circleThreeArcDifferential.range = sectionCoordinate.ker := by
  ext d
  let d' := circleThreeArcConstantsOne.symm d
  have hd : circleThreeArcConstantsOne d' = d := circleThreeArcConstantsOne.apply_symm_apply d
  rw [← hd]
  change circleThreeArcConstantsOne d' ∈ circleThreeArcDifferential.range ↔
    circleThreeArcCoordinate (circleThreeArcConstantsOne.symm (circleThreeArcConstantsOne d')) = 0
  rw [AddEquiv.symm_apply_apply]
  change circleThreeArcConstantsOne d' ∈ circleThreeArcDifferential.range ↔ d'.1 + d'.2.2 - d'.2.1 = 0
  rw [sub_eq_zero, ← circleThreeArc_boundary_iff]
  constructor
  · rintro ⟨f, hf⟩
    let a := circleThreeArcConstantsZero.symm f
    have ha : circleThreeArcConstantsZero a = f := circleThreeArcConstantsZero.apply_symm_apply f
    rw [← ha, circleThreeArc_differential_coordinates] at hf
    exact ⟨a, circleThreeArcConstantsOne.injective hf⟩
  · rintro ⟨a, ha⟩
    exact ⟨circleThreeArcConstantsZero a, by rw [circleThreeArc_differential_coordinates, ha]⟩

/-- The Čech cokernel is obtained from actual sections and is isomorphic to `ℤ`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcCokernelIso : (circleThreeArcCochainOne ⧸ circleThreeArcDifferential.range) ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq circleThreeArc_range_eq_ker).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse sectionCoordinate
      (fun n => circleThreeArcConstantsOne (n, 0, 0)) (by
        intro n
        change circleThreeArcCoordinate (circleThreeArcConstantsOne.symm
          (circleThreeArcConstantsOne (n, 0, 0))) = n
        rw [AddEquiv.symm_apply_apply]
        change n + 0 - 0 = n
        simp))

/-- The cokernel coordinate of an overlap triple is `d₀₁ + d₁₂ - d₀₂`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArcCokernelIso_mk (d : ℤ × ℤ × ℤ) :
    circleThreeArcCokernelIso (QuotientAddGroup.mk (circleThreeArcConstantsOne d)) =
      d.1 + d.2.2 - d.2.1 := by
  change circleThreeArcCoordinate (circleThreeArcConstantsOne.symm (circleThreeArcConstantsOne d)) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

private def circleThreeArcCechTerm : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of circleThreeArcCochainZero
  | 1 => AddCommGrpCat.of circleThreeArcCochainOne
  | _ + 2 => 0

private def circleThreeArcCechD : (n : ℕ) → circleThreeArcCechTerm n ⟶ circleThreeArcCechTerm (n + 1)
  | 0 => AddCommGrpCat.ofHom circleThreeArcDifferential
  | _ + 1 => 0

/-- The Čech cochain complex for the three arcs, with zero terms from degree two onward.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcCechComplex : CochainComplex AddCommGrpCat ℕ :=
  CochainComplex.of circleThreeArcCechTerm circleThreeArcCechD (by
    rintro (_ | n)
    · exact CategoryTheory.Limits.comp_zero
    · exact CategoryTheory.Limits.comp_zero)

/-- The first cohomology of the three-arc Čech complex is the integer group.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcCechHOneIso : circleThreeArcCechComplex.homology 1 ≅ AddCommGrpCat.of ℤ := by
  let K := circleThreeArcCechComplex
  let S := K.sc' 0 1 2
  have hg : S.g = 0 := by
    change K.d 1 2 = 0
    exact CochainComplex.of_d _ _ _ 1
  have hf : S.f = AddCommGrpCat.ofHom circleThreeArcDifferential := by
    change K.d 0 1 = AddCommGrpCat.ofHom circleThreeArcDifferential
    exact CochainComplex.of_d _ _ _ 0
  have hr : S.f.hom.range = circleThreeArcDifferential.range :=
    congrArg (fun f => f.hom.range) hf
  exact K.homologyIsoSc' 0 1 2 (CochainComplex.prev_nat_succ 0) (by simp [CochainComplex.next]) ≪≫
    (ShortComplex.LeftHomologyData.ofHasCokernel S hg).homologyIso ≪≫
    AddCommGrpCat.cokernelIsoQuotient S.f ≪≫
    ((QuotientAddGroup.quotientAddEquivOfEq hr).trans circleThreeArcCokernelIso).toAddCommGrpIso

/-- Refinement sends the two-arc overlap cochain `(u,v)` to the three-arc cochain `(u,v,0)`.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcRefinementOnCochains : (ℤ × ℤ) →+ circleThreeArcCochainOne :=
  circleThreeArcConstantsOne.toAddMonoidHom.comp
    ((AddMonoidHom.fst ℤ ℤ).prod ((AddMonoidHom.snd ℤ ℤ).prod 0))

private theorem circleThreeArc_refinement_boundary (a b : ℤ) :
    circleThreeArcRefinementOnCochains (circleCechCoboundary (a, b)) =
      circleThreeArcDifferential (circleThreeArcConstantsZero (a, b, b)) := by
  rw [circleThreeArc_differential_coordinates]
  apply congrArg circleThreeArcConstantsOne
  change (-(a - b), -(a - b), 0) = (b - a, b - a, b - b)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals ring

/-- The three-arc refinement carries two-arc boundaries to three-arc boundaries.

Math Workspace anchor: h-ed8ead54214a3b78 -/
def circleThreeArcRefinementOnClasses :
    ((ℤ × ℤ) ⧸ circleCechCoboundary.range) →+
      (circleThreeArcCochainOne ⧸ circleThreeArcDifferential.range) :=
  QuotientAddGroup.map _ _ circleThreeArcRefinementOnCochains (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨circleThreeArcConstantsZero (a, b, b), (circleThreeArc_refinement_boundary a b).symm⟩)

/-- The refinement preserves the coordinate `u - v` on every first cohomology class.

Math Workspace anchor: h-ed8ead54214a3b78 -/
theorem circleThreeArc_refinement_coordinate (q : (ℤ × ℤ) ⧸ circleCechCoboundary.range) :
    circleThreeArcCokernelIso (circleThreeArcRefinementOnClasses q) = circleCechCokernelIso q := by
  induction q using QuotientAddGroup.induction_on with
  | H uv =>
    rcases uv with ⟨u, v⟩
    change circleThreeArcCokernelIso (QuotientAddGroup.mk (circleThreeArcConstantsOne (u, v, 0))) =
      circleCechCokernelIso (QuotientAddGroup.mk (u, v))
    rw [circleThreeArcCokernelIso_mk, circleCechCokernelIso_mk, add_zero]

end

end MathLibrary.SheafTheory
