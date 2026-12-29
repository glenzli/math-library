import MathLibrary.AlgebraicTopology.CWHomotopyExtension
import MathLibrary.AlgebraicTopology.PuncturedDiskDeformation

namespace MathLibrary.AlgebraicTopology.CellularApproximation

open Set Topology unitInterval
open DiskCellAttachment (Interior Boundary)
open DiskCylinderRetraction (Disk)
open PuncturedDiskDeformation (PuncturedDisk radialEndpoint radialDeformation boundaryInclusion)

noncomputable section

/-- Math Workspace anchor: h-3063f0861210b071. A cellular map sends each skeleton
into the skeleton of the same dimension. -/
def IsCellular {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] (f : C(X, Y)) : Prop :=
  ∀ n : ℕ, MapsTo f (RelCWComplex.skeleton (univ : Set X) (n : ℕ∞) : Set X)
    (RelCWComplex.skeleton (univ : Set Y) (n : ℕ∞) : Set Y)

variable {E : Type*} [NormedAddCommGroup E]
variable {B : Type*} [TopologicalSpace B]

/-- The image of the interior point removed from a characteristic disk. -/
def removedPoint (ψ : C(Disk E, B)) (q : Interior E) : B :=
  ψ (inclusion Metric.ball_subset_closedBall q)

/-- The target with the image of the puncture removed. -/
abbrev PuncturedSpace (ψ : C(Disk E, B)) (q : Interior E) :=
  ↥(({removedPoint ψ q} : Set B)ᶜ)

private def puncturedCellSet (ψ : C(Disk E, B)) (q : Interior E) : Set (range ψ) :=
  (Subtype.val : range ψ → B) ⁻¹' ({removedPoint ψ q} : Set B)ᶜ

private abbrev PuncturedCell (ψ : C(Disk E, B)) (q : Interior E) :=
  ↥(puncturedCellSet ψ q)

private def cellInclusion (ψ : C(Disk E, B)) (q : Interior E) :
    C(PuncturedCell ψ q, PuncturedSpace ψ q) :=
  ⟨fun z => ⟨(z.val : B), z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private def characteristicRange (ψ : C(Disk E, B)) : C(Disk E, range ψ) :=
  ⟨fun z => ⟨ψ z, mem_range_self z⟩, ψ.continuous.subtype_mk _⟩

private theorem characteristic_fiber (ψ : C(Disk E, B)) {e : Set B}
    (hmap : ∀ d : Disk E, ψ d ∈ e ↔ (d : E) ∈ Metric.ball 0 1)
    (hinj : InjOn ψ (Subtype.val ⁻¹' Metric.ball 0 1)) (q : Interior E) (d : Disk E) :
    ψ d = removedPoint ψ q ↔ (d : E) = (q : E) := by
  let qd := inclusion Metric.ball_subset_closedBall q
  refine ⟨fun hd => ?_, fun hd => congrArg ψ (Subtype.ext hd : d = qd)⟩
  have hqe : ψ qd ∈ e := (hmap qd).mpr q.property
  have hd' : ψ d = ψ qd := hd
  have hde := (hmap d).mp (hd'.symm ▸ hqe)
  exact congrArg Subtype.val (hinj hde q.property hd')

private theorem boundary_of_not_interior {d : Disk E} (hd : (d : E) ∉ Metric.ball 0 1) :
    (d : E) ∈ Metric.sphere 0 1 :=
  Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp d.property)
    (le_of_not_gt fun h => hd (Metric.mem_ball.mpr h)))

private theorem not_interior_of_boundary {x : E} (h : x ∈ Metric.sphere 0 1) :
    x ∉ Metric.ball 0 1 :=
  fun h' => (Metric.mem_ball.mp h').ne (Metric.mem_sphere.mp h)

variable [InnerProductSpace ℝ E] [ProperSpace E] [T2Space B]

private theorem push_within_punctured_cell (ψ : C(Disk E, B)) {e : Set B}
    (hmap : ∀ d : Disk E, ψ d ∈ e ↔ (d : E) ∈ Metric.ball 0 1)
    (hinj : InjOn ψ (Subtype.val ⁻¹' Metric.ball 0 1)) (q : Interior E) :
    ∃ H : C(PuncturedCell ψ q × I, PuncturedSpace ψ q),
      (∀ z, H (z, 0) = cellInclusion ψ q z) ∧
      (∀ (z : PuncturedCell ψ q) (t : I), (z.val : B) ∉ e →
        H (z, t) = cellInclusion ψ q z) ∧
      ∀ z, (H (z, 1) : B) ∉ e := by
  let χ := characteristicRange ψ
  have hχ : IsQuotientMap χ :=
    χ.continuous.isClosedMap.isQuotientMap χ.continuous (by
      rintro ⟨x, d, rfl⟩
      exact ⟨d, rfl⟩)
  let T := puncturedCellSet ψ q
  have hT : IsOpen T := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  let d := T.restrictPreimage χ
  have hd : IsQuotientMap d := hχ.restrictPreimage_isOpen hT
  let p := Prod.map d (id : I → I)
  have hp : IsQuotientMap p := isQuotientMap_prod_unitInterval hd

  let before : C((χ ⁻¹' T), PuncturedDisk (q : E)) :=
    ⟨fun x => ⟨(x.val : E), x.val.property, by
      intro he
      exact x.property (mem_singleton_iff.mpr
        ((characteristic_fiber ψ hmap hinj q x.val).mpr (mem_singleton_iff.mp he)))⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let toDisk : C(PuncturedDisk (q : E), Disk E) :=
    ⟨fun x => ⟨(x : E), x.property.1⟩, continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  have hψP (x : PuncturedDisk (q : E)) : ψ (toDisk x) ∈ ({removedPoint ψ q} : Set B)ᶜ := by
    intro he
    exact x.property.2 (mem_singleton_iff.mpr
      ((characteristic_fiber ψ hmap hinj q (toDisk x)).mp (mem_singleton_iff.mp he)))
  let after : C(PuncturedDisk (q : E), PuncturedSpace ψ q) :=
    ⟨fun x => ⟨ψ (toDisk x), hψP x⟩, (ψ.continuous.comp toDisk.continuous).subtype_mk hψP⟩
  let raw : C((χ ⁻¹' T) × I, PuncturedSpace ψ q) :=
    ⟨fun x => after (radialDeformation q (x.2, before x.1)),
      after.continuous.comp ((radialDeformation q).continuous.comp
        (continuous_snd.prodMk (before.continuous.comp continuous_fst)))⟩
  have hraw (x y : (χ ⁻¹' T) × I) (h : p x = p y) : raw x = raw y := by
    have ht : x.2 = y.2 := congrArg (fun z : PuncturedCell ψ q × I => z.2) h
    have he : ψ x.1.val = ψ y.1.val :=
      congrArg (fun w : PuncturedCell ψ q × I => (w.1.val : B)) h
    by_cases hx : (x.1.val : E) ∈ Metric.ball 0 1
    · have hy := (hmap y.1.val).mp (he ▸ (hmap x.1.val).mpr hx)
      exact congrArg raw (Prod.ext (Subtype.ext (hinj hx hy he)) ht)
    · have hy : (y.1.val : E) ∉ Metric.ball 0 1 :=
        fun hy => hx ((hmap x.1.val).mp (he.symm ▸ (hmap y.1.val).mpr hy))
      change after (radialDeformation q (x.2, before x.1)) =
        after (radialDeformation q (y.2, before y.1))
      rw [(radialDeformation q).eq_fst x.2 (boundary_of_not_interior hx),
        (radialDeformation q).eq_fst y.2 (boundary_of_not_interior hy)]
      exact Subtype.ext he

  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  let H := raw ∘ s
  have H_on (x : (χ ⁻¹' T) × I) : H (p x) = raw x :=
    hraw _ _ (hs (p x))
  have hcont : Continuous H := hp.continuous_iff.mpr
    (raw.continuous.congr (fun x => (H_on x).symm))
  refine ⟨⟨H, hcont⟩, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := hd.surjective z
    change H (p (x, 0)) = cellInclusion ψ q (d x)
    rw [H_on]
    change after (radialDeformation q (0, before x)) = cellInclusion ψ q (d x)
    rw [(radialDeformation q).apply_zero]
    rfl
  · intro z t hz
    obtain ⟨x, rfl⟩ := hd.surjective z
    have hx : (x.val : E) ∉ Metric.ball 0 1 := fun he => hz ((hmap x.val).mpr he)
    change H (p (x, t)) = cellInclusion ψ q (d x)
    rw [H_on]
    change after (radialDeformation q (t, before x)) = cellInclusion ψ q (d x)
    rw [(radialDeformation q).eq_fst t (boundary_of_not_interior hx)]
    rfl
  · intro z
    obtain ⟨x, rfl⟩ := hd.surjective z
    change (H (p (x, 1)) : B) ∉ e
    rw [H_on]
    change (after (radialDeformation q (1, before x)) : B) ∉ e
    rw [(radialDeformation q).apply_one]
    intro he
    exact not_interior_of_boundary (radialEndpoint q (before x)).property
      ((hmap _).mp he)

/-- Math Workspace anchor: h-0de09fa1d3038cb0. Push across a round characteristic disk
whose open cell is open in the target. The homotopy on the punctured target fixes the
complement of the open cell and ends with its entire image in that complement. -/
theorem push_off_open_cell (ψ : C(Disk E, B)) {e : Set B} (he : IsOpen e) (hcover : e ⊆ range ψ)
    (hmap : ∀ d : Disk E, ψ d ∈ e ↔ (d : E) ∈ Metric.ball 0 1)
    (hinj : InjOn ψ (Subtype.val ⁻¹' Metric.ball 0 1)) (q : Interior E) :
    ∃ H : C(PuncturedSpace ψ q × I, PuncturedSpace ψ q),
      (∀ x, H (x, 0) = x) ∧
      (∀ (x : PuncturedSpace ψ q) (t : I), (x : B) ∉ e → H (x, t) = x) ∧
      ∀ x, (H (x, 1) : B) ∉ e := by
  obtain ⟨localH, localZero, localFixed, localOne⟩ := push_within_punctured_cell ψ hmap hinj q
  let cover : Bool → Set (PuncturedSpace ψ q × I)
    | false => {p | (p.1 : B) ∈ range ψ}
    | true => {p | (p.1 : B) ∉ e}
  have hclosed (i : Bool) : IsClosed (cover i) := by
    cases i
    · exact (isCompact_range ψ.continuous).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst)
    · exact he.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)
  have hcover' : (⋃ i, cover i) = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : (p.1 : B) ∈ e
    · exact mem_iUnion.mpr ⟨false, hcover hp⟩
    · exact mem_iUnion.mpr ⟨true, hp⟩
  let toPatch : C(cover false, PuncturedCell ψ q × I) :=
    ⟨fun p => (⟨⟨(p.val.1 : B), p.property⟩, p.val.1.property⟩, p.val.2), by
      have ht := continuous_snd.comp (continuous_subtype_val :
        Continuous (Subtype.val : cover false → PuncturedSpace ψ q × I))
      have hx : Continuous fun p : cover false => (p.val.1 : B) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      exact ((hx.subtype_mk _).subtype_mk _).prodMk ht⟩
  let pieces : ∀ i, C(cover i, PuncturedSpace ψ q)
    | false => localH.comp toPatch
    | true => ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩
  have overlap (p : PuncturedSpace ψ q × I) (hc : p ∈ cover false) (ho : p ∈ cover true) :
      pieces false ⟨p, hc⟩ = pieces true ⟨p, ho⟩ :=
    localFixed (toPatch ⟨p, hc⟩).1 p.2 ho
  have agree (i j : Bool) (p : PuncturedSpace ψ q × I) (hi : p ∈ cover i) (hj : p ∈ cover j) :
      pieces i ⟨p, hi⟩ = pieces j ⟨p, hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact overlap p hi hj
    · exact (overlap p hj hi).symm
    · rfl
  obtain ⟨H, hH, _⟩ := existsUnique_continuousMap_finite_closed_cover cover hclosed hcover' pieces agree
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : (x : B) ∈ e
    · exact (hH false ⟨(x, 0), hcover hx⟩).trans (localZero (toPatch ⟨(x, 0), hcover hx⟩).1)
    · exact hH true ⟨(x, 0), hx⟩
  · intro x t hx
    exact hH true ⟨(x, t), hx⟩
  · intro x
    by_cases hx : (x : B) ∈ e
    · rw [hH false ⟨(x, 1), hcover hx⟩]
      exact localOne (toPatch ⟨(x, 1), hcover hx⟩).1
    · have hfx : H (x, 1) = x := hH true ⟨(x, 1), hx⟩
      rw [hfx]
      exact hx

/-- Precomposition pushes a map off the open cell while fixing any part of its domain
whose image already lies outside the cell. -/
theorem push_map_off_open_cell {Z : Type*} [TopologicalSpace Z]
    (ψ : C(Disk E, B)) {e : Set B} (he : IsOpen e) (hcover : e ⊆ range ψ)
    (hmap : ∀ d : Disk E, ψ d ∈ e ↔ (d : E) ∈ Metric.ball 0 1)
    (hinj : InjOn ψ (Subtype.val ⁻¹' Metric.ball 0 1)) (q : Interior E)
    (f : C(Z, PuncturedSpace ψ q)) (A : Set Z) (hA : ∀ z ∈ A, (f z : B) ∉ e) :
    ∃ G : C(Z × I, PuncturedSpace ψ q), (∀ z, G (z, 0) = f z) ∧
      (∀ z ∈ A, ∀ t : I, G (z, t) = f z) ∧ ∀ z, (G (z, 1) : B) ∉ e := by
  obtain ⟨H, hzero, hfixed, hone⟩ := push_off_open_cell ψ he hcover hmap hinj q
  exact ⟨H.comp (f.prodMap (ContinuousMap.id I)), fun z => hzero (f z),
    fun z hz t => hfixed (f z) t (hA z hz), fun z => hone (f z)⟩

end

end MathLibrary.AlgebraicTopology.CellularApproximation
