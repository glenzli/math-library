import MathLibrary.AlgebraicTopology.CellularApproximationTheorem
import MathLibrary.AlgebraicTopology.DiskBoundarySphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace MathLibrary.AlgebraicTopology.SphereCellularConnectivity

open Set Metric Topology unitInterval
open DiskCylinderRetraction (Disk)
open RelCWComplex (skeleton)
open scoped InnerProductSpace

noncomputable section

/-- The unit `k`-sphere in the Euclidean orthogonal sum of `ℝᵏ` and `ℝ`. -/
abbrev Sphere (k : ℕ) := DiskBoundarySphere.Sphere (EuclideanSpace ℝ (Fin k))

/-- The vertex of the sphere's standard CW structure. -/
def pole (k : ℕ) : Sphere k := DiskBoundarySphere.northPole

private def openDiskChart (k : ℕ) : DiskCellAttachment.Interior (Fin k → ℝ) ≃ₜ
    {x : Sphere k // x ≠ pole k} :=
  (CWCellRemoval.roundInteriorEquiv k).symm.trans
    (DiskBoundarySphere.radialHomeomorph.trans DiskBoundarySphere.stereographicHomeomorph)

private def characteristic (k : ℕ) (x : Fin k → ℝ) : Sphere k := by
  classical
  exact if hx : x ∈ closedBall 0 1 then DiskBoundarySphere.diskSphereMap
    ((CWCellRemoval.roundDiskEquiv k).symm ⟨x, hx⟩) else pole k

private theorem characteristic_of_disk (k : ℕ) (x : Disk (Fin k → ℝ)) :
    characteristic k x = DiskBoundarySphere.diskSphereMap ((CWCellRemoval.roundDiskEquiv k).symm x) := by
  unfold characteristic
  exact dif_pos x.property

private theorem characteristic_of_interior (k : ℕ) (x : DiskCellAttachment.Interior (Fin k → ℝ)) :
    characteristic k x = (openDiskChart k x).val := by
  rw [characteristic_of_disk k ⟨x, ball_subset_closedBall x.property⟩]
  exact DiskBoundarySphere.diskSphereMap_interior ((CWCellRemoval.roundInteriorEquiv k).symm x)

private theorem characteristic_of_boundary (k : ℕ) (x : Fin k → ℝ) (hx : x ∈ sphere 0 1) :
    characteristic k x = pole k := by
  let d : Disk (Fin k → ℝ) := ⟨x, sphere_subset_closedBall hx⟩
  let y := (CWCellRemoval.roundDiskEquiv k).symm d
  have hy₀ : ‖(y : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using y.property
  have hy₁ : ¬ ‖(y : EuclideanSpace ℝ (Fin k))‖ < 1 := by
    intro h
    have hb : (y : EuclideanSpace ℝ (Fin k)) ∈ ball 0 1 := by
      simpa only [mem_ball, dist_zero_right] using h
    have hd := (CWCellRemoval.roundDiskEquiv_mem_interior k y).mpr hb
    rw [Homeomorph.apply_symm_apply] at hd
    exact (not_lt_of_ge (mem_sphere.mp hx).ge) (mem_ball.mp hd)
  exact (characteristic_of_disk k d).trans
    (DiskBoundarySphere.diskSphereMap_boundary y (le_antisymm hy₀ (le_of_not_gt hy₁)))

private def chartInv (k : ℕ) (z : Sphere k) : Fin k → ℝ :=
  if hz : z ≠ pole k then ((openDiskChart k).symm ⟨z, hz⟩).val else 0

private theorem chartInv_value (k : ℕ) (z : {x : Sphere k // x ≠ pole k}) :
    chartInv k z = ((openDiskChart k).symm z).val := dif_pos z.property

private def topCell (k : ℕ) : PartialEquiv (Fin k → ℝ) (Sphere k) where
  toFun := characteristic k
  invFun := chartInv k
  source := ball 0 1
  target := {z | z ≠ pole k}
  map_source' := by
    intro x hx
    rw [characteristic_of_interior k ⟨x, hx⟩]
    exact (openDiskChart k ⟨x, hx⟩).property
  map_target' := by
    intro z hz
    rw [chartInv_value k ⟨z, hz⟩]
    exact ((openDiskChart k).symm ⟨z, hz⟩).property
  left_inv' := by
    intro x hx
    let d : DiskCellAttachment.Interior (Fin k → ℝ) := ⟨x, hx⟩
    rw [characteristic_of_interior k d, chartInv_value, Homeomorph.symm_apply_apply]
  right_inv' := by
    intro z hz
    let q : {x : Sphere k // x ≠ pole k} := ⟨z, hz⟩
    rw [chartInv_value k q, characteristic_of_interior k ((openDiskChart k).symm q),
      Homeomorph.apply_symm_apply]

private theorem topCell_continuousOn (k : ℕ) : ContinuousOn (topCell k) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_restrict]
  exact (DiskBoundarySphere.continuous_diskSphereMap.comp (CWCellRemoval.roundDiskEquiv k).symm.continuous).congr
    fun x => (characteristic_of_disk k x).symm

private theorem topCell_symm_continuousOn (k : ℕ) : ContinuousOn (topCell k).symm (topCell k).target := by
  rw [continuousOn_iff_continuous_restrict]
  exact (continuous_subtype_val.comp (openDiskChart k).symm.continuous).congr
    fun x => (chartInv_value k x).symm

private theorem topCell_open (k : ℕ) : topCell k '' ball 0 1 = {x | x ≠ pole k} :=
  (topCell k).image_source_eq_target

private theorem topCell_image (k : ℕ) (hk : 0 < k) :
    topCell k '' closedBall 0 1 = (univ : Set (Sphere k)) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, hx⟩ := DiskBoundarySphere.diskSphereMap_surjective (E := EuclideanSpace ℝ (Fin k)) z
  let y := CWCellRemoval.roundDiskEquiv k x
  refine ⟨y, y.property, ?_⟩
  rw [show topCell k y = characteristic k y from rfl, characteristic_of_disk k y,
    Homeomorph.symm_apply_apply, hx]

private def vertexCell (k : ℕ) : PartialEquiv (Fin 0 → ℝ) (Sphere k) where
  toFun := fun _ => pole k
  invFun := fun _ => 0
  source := ball 0 1
  target := {pole k}
  map_source' := fun {_} _ => mem_singleton _
  map_target' := fun {_} _ => mem_ball_self zero_lt_one
  left_inv' := fun {_} _ => Subsingleton.elim _ _
  right_inv' := fun {_} h => (mem_singleton_iff.mp h).symm

private theorem vertexCell_open (k : ℕ) : vertexCell k '' ball 0 1 = {pole k} :=
  (vertexCell k).image_source_eq_target

private theorem vertexCell_image (k : ℕ) : vertexCell k '' closedBall 0 1 = {pole k} := by
  ext x
  exact ⟨fun ⟨_, _, he⟩ => he.symm, fun h =>
    ⟨0, mem_closedBall_self zero_le_one, (mem_singleton_iff.mp h).symm⟩⟩

private abbrev Cell (k d : ℕ) := PLift (d = 0 ∨ d = k)

private def cellMap (k d : ℕ) (i : Cell k d) : PartialEquiv (Fin d → ℝ) (Sphere k) :=
  if h : d = 0 then cast (congrArg (fun m => PartialEquiv (Fin m → ℝ) (Sphere k)) h.symm) (vertexCell k)
  else cast (congrArg (fun m => PartialEquiv (Fin m → ℝ) (Sphere k)) (i.down.resolve_left h).symm) (topCell k)

private theorem cellMap_zero (k : ℕ) (i : Cell k 0) : cellMap k 0 i = vertexCell k := by
  simp [cellMap]

private theorem cellMap_top (k : ℕ) (hk : 0 < k) (i : Cell k k) : cellMap k k i = topCell k := by
  simp [cellMap, hk.ne']

/-- The standard CW decomposition has one vertex and one `k`-dimensional open cell. -/
@[implicit_reducible]
def sphereCW (k : ℕ) (hk : 0 < k) : CWComplex (univ : Set (Sphere k)) := by
  classical
  refine CWComplex.mkFiniteType univ (Cell k) (cellMap k) (fun _ => Finite.of_subsingleton) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro d i
    rcases i.down with hd | hd <;> subst d
    · rw [cellMap_zero]
      rfl
    · rw [cellMap_top k hk]
      rfl
  · intro d i
    rcases i.down with hd | hd <;> subst d
    · rw [cellMap_zero]
      exact continuousOn_const
    · rw [cellMap_top k hk]
      exact topCell_continuousOn k
  · intro d i
    rcases i.down with hd | hd <;> subst d
    · rw [cellMap_zero]
      exact continuousOn_const
    · rw [cellMap_top k hk]
      exact topCell_symm_continuousOn k
  · rintro ⟨d, i⟩ - ⟨e, j⟩ - hne
    have hde : d ≠ e := by
      intro h
      subst e
      exact hne (congrArg (Sigma.mk d) (Subsingleton.elim _ _))
    have hdj : Disjoint ({pole k} : Set (Sphere k)) {z | z ≠ pole k} := by
      simp
    rcases i.down with hd | hd <;> rcases j.down with he | he
    · exact (hde (hd.trans he.symm)).elim
    · subst d
      subst e
      change Disjoint (cellMap k 0 i '' ball 0 1) (cellMap k k j '' ball 0 1)
      simpa only [cellMap_zero, cellMap_top k hk, vertexCell_open, topCell_open] using hdj
    · subst d
      subst e
      change Disjoint (cellMap k k i '' ball 0 1) (cellMap k 0 j '' ball 0 1)
      simpa only [cellMap_zero, cellMap_top k hk, vertexCell_open, topCell_open] using hdj.symm
    · exact (hde (hd.trans he.symm)).elim
  · intro d i
    rcases i.down with hd | hd <;> subst d
    · simp [sphere_eq_empty_of_subsingleton (show (1 : ℝ) ≠ 0 by norm_num)]
    · intro x hx
      rw [cellMap_top k hk, show topCell k x = characteristic k x from rfl, characteristic_of_boundary k x hx]
      refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr ⟨⟨Or.inl rfl⟩, ?_⟩⟩⟩
      rw [cellMap_zero, vertexCell_image]
      exact mem_singleton _
  · intro A _ hA
    simpa only [cellMap_top k hk, topCell_image k hk, inter_univ] using hA k ⟨Or.inr rfl⟩
  · refine eq_univ_of_forall fun z => mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨Or.inr rfl⟩, ?_⟩⟩
    rw [cellMap_top k hk, topCell_image k hk]
    exact mem_univ _

/-- Below dimension `k`, each skeleton of the standard CW sphere is its vertex. -/
theorem skeleton_eq_pole (k : ℕ) (hk : 0 < k) (d : ℕ) (hd : d < k) :
    letI := sphereCW k hk
    (skeleton (univ : Set (Sphere k)) (d : ℕ∞) : Set (Sphere k)) = {pole k} := by
  letI := sphereCW k hk
  ext x
  rw [show x ∈ (skeleton (univ : Set (Sphere k)) (d : ℕ∞) : Set (Sphere k)) ↔
      ∃ (m : ℕ) (_ : (m : ℕ∞) ≤ (d : ℕ∞)) (i : Cell k m), x ∈ cellMap k m i '' ball 0 1
    from CWComplex.exists_mem_openCell_of_mem_skeleton]
  constructor
  · rintro ⟨m, hm, i, hxi⟩
    rcases i.down with hm' | hm' <;> subst m
    · simpa only [cellMap_zero, vertexCell_open] using hxi
    · exact ((ENat.coe_le_coe.mp hm).not_gt hd).elim
  · intro hx
    let i : Cell k 0 := ⟨Or.inl rfl⟩
    refine ⟨0, ENat.coe_le_coe.mpr (Nat.zero_le d), i, ?_⟩
    rw [cellMap_zero, vertexCell_open]
    exact hx

private theorem mem_top_skeleton (k : ℕ) (hk : 0 < k) (x : Sphere k) :
    letI := sphereCW k hk
    x ∈ skeleton (univ : Set (Sphere k)) (k : ℕ∞) := by
  letI := sphereCW k hk
  apply CWComplex.exists_mem_openCell_of_mem_skeleton.mpr
  by_cases h : x = pole k
  · refine ⟨0, ENat.coe_le_coe.mpr (Nat.zero_le k), (⟨Or.inl rfl⟩ : Cell k 0), ?_⟩
    change x ∈ cellMap k 0 _ '' ball 0 1
    rw [cellMap_zero, vertexCell_open]
    exact h
  · refine ⟨k, le_rfl, (⟨Or.inr rfl⟩ : Cell k k), ?_⟩
    change x ∈ cellMap k k _ '' ball 0 1
    rw [cellMap_top k hk, topCell_open]
    exact h

/-- Every based map from a positive-dimensional sphere to a higher-dimensional sphere is
homotopic to the constant map through maps that preserve the basepoint. -/
theorem based_nullhomotopic (n k : ℕ) (hn : 0 < n) (hnk : n < k)
    (f : C(Sphere n, Sphere k)) (hf : f (pole n) = pole k) :
    Nonempty (f.HomotopyRel (ContinuousMap.const _ (pole k)) {pole n}) := by
  have hk := hn.trans hnk
  letI := sphereCW n hn
  letI := sphereCW k hk
  let A := skeleton (univ : Set (Sphere n)) (0 : ℕ∞)
  have hA : (A : Set (Sphere n)) = {pole n} := skeleton_eq_pole n hn 0 hn
  have hfA : ∀ d : ℕ, MapsTo f (skeleton (A : Set (Sphere n)) (d : ℕ∞) : Set (Sphere n))
      (skeleton (univ : Set (Sphere k)) (d : ℕ∞) : Set (Sphere k)) := by
    intro d x hx
    have hxa := (skeleton (A : Set (Sphere n)) (d : ℕ∞)).subset_complex hx
    rw [hA, mem_singleton_iff] at hxa
    have hp : pole k ∈ skeleton (univ : Set (Sphere k)) (0 : ℕ∞) := by
      change pole k ∈ (skeleton (univ : Set (Sphere k)) (0 : ℕ∞) : Set (Sphere k))
      rw [show (skeleton (univ : Set (Sphere k)) (0 : ℕ∞) : Set (Sphere k)) = {pole k}
        from skeleton_eq_pole k hk 0 hk]
      exact mem_singleton _
    rw [hxa, hf]
    exact RelCWComplex.skeleton_mono (C := (univ : Set (Sphere k))) bot_le hp
  obtain ⟨g, H, hg⟩ := CellularApproximation.cellular_approximation A f hfA
  have hgconst : g = ContinuousMap.const _ (pole k) := by
    apply ContinuousMap.ext
    intro x
    have hx := hg n (mem_top_skeleton n hn x)
    rw [skeleton_eq_pole k hk n hnk] at hx
    exact mem_singleton_iff.mp hx
  rw [← hA]
  exact ⟨H.some.cast rfl hgconst⟩

private abbrev Ambient (k : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)

private def sendToPole {k : ℕ} (x : Sphere k) : Sphere k ≃ₜ Sphere k :=
  let e := Submodule.reflection (ℝ ∙ ((x : Ambient k) - (pole k : Ambient k)))ᗮ
  e.toHomeomorph.subtype fun y => by
    simp only [mem_sphere, dist_zero_right]
    change ‖y‖ = 1 ↔ ‖e y‖ = 1
    rw [e.norm_map]

private theorem sendToPole_apply {k : ℕ} (x : Sphere k) : sendToPole x x = pole k := by
  apply Subtype.ext
  change Submodule.reflection (ℝ ∙ ((x : Ambient k) - (pole k : Ambient k)))ᗮ (x : Ambient k) = _
  apply Submodule.reflection_sub
  simpa only [mem_sphere, dist_zero_right] using
    (mem_sphere.mp x.property).trans (mem_sphere.mp (pole k).property).symm

/-- Math Workspace anchor: h-a4e91cc8978619cf. A based map between spheres of strictly increasing
positive dimensions is null-homotopic relative to its chosen basepoint. -/
theorem based_nullhomotopic_at (n k : ℕ) (hn : 0 < n) (hnk : n < k)
    (f : C(Sphere n, Sphere k)) (a : Sphere n) :
    Nonempty (f.HomotopyRel (ContinuousMap.const _ (f a)) {a}) := by
  let eX := sendToPole a
  let eY := sendToPole (f a)
  have hX : eX a = pole n := sendToPole_apply a
  have hY : eY (f a) = pole k := sendToPole_apply (f a)
  let F : C(Sphere n, Sphere k) :=
    ⟨fun x => eY (f (eX.symm x)), eY.continuous.comp (f.continuous.comp eX.symm.continuous)⟩
  have hF : F (pole n) = pole k := by
    change eY (f (eX.symm (pole n))) = pole k
    rw [← hX, Homeomorph.symm_apply_apply, hY]
  let H := (based_nullhomotopic n k hn hnk F hF).some
  refine ⟨{
    toContinuousMap := ⟨fun p => eY.symm (H (p.1, eX p.2)), eY.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (eX.continuous.comp continuous_snd)))⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro x
    change eY.symm (H (0, eX x)) = f x
    rw [H.apply_zero]
    change eY.symm (eY (f (eX.symm (eX x)))) = f x
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  · intro x
    change eY.symm (H (1, eX x)) = f a
    rw [H.apply_one]
    change eY.symm (pole k) = f a
    rw [← hY, Homeomorph.symm_apply_apply]
  · intro t x hx
    have hx' : x = a := hx
    subst x
    change eY.symm (H (t, eX a)) = f a
    rw [hX, H.eq_snd t (mem_singleton (pole n))]
    change eY.symm (pole k) = f a
    rw [← hY, Homeomorph.symm_apply_apply]

end

end MathLibrary.AlgebraicTopology.SphereCellularConnectivity
