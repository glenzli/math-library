import MathLibrary.AlgebraicTopology.ClosedCoverHomotopy
import MathLibrary.AlgebraicTopology.DiskCellAttachment
import MathLibrary.AlgebraicTopology.QuotientInterval
import Mathlib.Topology.CWComplex.Classical.Subcomplex

namespace MathLibrary.AlgebraicTopology.CWHomotopyExtension

open Set Topology unitInterval
open DiskCylinderRetraction (Disk Cylinder lowerBoundary)
open DiskCellAttachment (Boundary Interior)
open RelCWComplex (Subcomplex cell map openCell closedCell cellFrontier skeletonLT)

noncomputable section

universe u v

/-- Math Workspace anchor: h-78bd7501a361be55. The homotopy extension property of a
subspace inclusion, with an arbitrary topological target. -/
def HasHomotopyExtension {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] (f : C(X, Y)) (h : C(A × I, Y)),
    (∀ a : A, h (a, 0) = f a) →
      ∃ H : C(X × I, Y), (∀ x, H (x, 0) = f x) ∧
        ∀ (a : A) (t : I), H (a, t) = h (a, t)

section Disk

variable {E : Type*} [NormedAddCommGroup E]
variable {Y : Type*} [TopologicalSpace Y]

private def cylinderCover : Bool → Set (lowerBoundary E)
  | false => {p | (p : Cylinder E).2 = 0}
  | true => {p | ((p : Cylinder E).1 : E) ∈ Metric.sphere 0 1}

private theorem cylinderCover_closed (b : Bool) :
    IsClosed (cylinderCover (E := E) b) := by
  cases b
  · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  · exact Metric.isClosed_sphere.preimage (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))

private theorem cylinderCover_union : (⋃ b, cylinderCover (E := E) b) = univ := by
  refine eq_univ_of_forall fun p => ?_
  rcases p.property with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

private def cylinderCoverData (f : C(Disk E, Y)) (h : C(Boundary E × I, Y)) :
    ∀ b, C(cylinderCover (E := E) b, Y)
  | false => f.comp ⟨fun p => ((p : lowerBoundary E) : Cylinder E).1,
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  | true => h.comp ⟨fun p =>
      (⟨(((p : lowerBoundary E) : Cylinder E).1 : E), p.property⟩,
        ((p : lowerBoundary E) : Cylinder E).2), by
      have hc : Continuous fun p : cylinderCover (E := E) true =>
          ((p : lowerBoundary E) : Cylinder E) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ((continuous_subtype_val.comp hc.fst).subtype_mk _).prodMk hc.snd⟩

private theorem cylinderCoverData_agree (f : C(Disk E, Y)) (h : C(Boundary E × I, Y))
    (hh : ∀ b : Boundary E, h (b, 0) = f (inclusion Metric.sphere_subset_closedBall b))
    (i j : Bool) (p : lowerBoundary E) (hi : p ∈ cylinderCover (E := E) i)
    (hj : p ∈ cylinderCover (E := E) j) :
    cylinderCoverData f h i ⟨p, hi⟩ = cylinderCoverData f h j ⟨p, hj⟩ := by
  have eqOnOverlap (hb : p ∈ cylinderCover (E := E) false)
      (hs : p ∈ cylinderCover (E := E) true) :
      cylinderCoverData f h false ⟨p, hb⟩ = cylinderCoverData f h true ⟨p, hs⟩ := by
    change f (p : Cylinder E).1 = h (⟨((p : Cylinder E).1 : E), hs⟩, (p : Cylinder E).2)
    rw [show (p : Cylinder E).2 = 0 from hb]
    exact (hh ⟨((p : Cylinder E).1 : E), hs⟩).symm
  cases i <;> cases j
  · rfl
  · exact eqOnOverlap hi hj
  · exact (eqOnOverlap hj hi).symm
  · rfl

variable [NormedSpace ℝ E]

/-- Compatible bottom and side data extend over the disk cylinder by closed-cover pasting
followed by the disk-cylinder retraction. -/
theorem extend_disk (f : C(Disk E, Y)) (h : C(Boundary E × I, Y))
    (hh : ∀ b : Boundary E, h (b, 0) = f (inclusion Metric.sphere_subset_closedBall b)) :
    ∃ H : C(Cylinder E, Y), (∀ x, H (x, 0) = f x) ∧
      ∀ (b : Boundary E) (t : I), H (inclusion Metric.sphere_subset_closedBall b, t) = h (b, t) := by
  obtain ⟨g, hg, _⟩ := existsUnique_continuousMap_finite_closed_cover
    (cylinderCover (E := E)) cylinderCover_closed cylinderCover_union
    (cylinderCoverData f h) (cylinderCoverData_agree f h hh)
  have fixes (p : lowerBoundary E) : DiskCylinderRetraction.retraction (p : Cylinder E) = p :=
    DFunLike.congr_fun DiskCylinderRetraction.retraction_comp_inclusion p
  refine ⟨g.comp DiskCylinderRetraction.retraction, ?_, ?_⟩
  · intro x
    let p : lowerBoundary E := ⟨(x, 0), Or.inl rfl⟩
    change g (DiskCylinderRetraction.retraction (p : Cylinder E)) = f x
    rw [fixes p]
    exact hg false ⟨p, rfl⟩
  · intro b t
    let p : lowerBoundary E := ⟨(inclusion Metric.sphere_subset_closedBall b, t), Or.inr b.property⟩
    change g (DiskCylinderRetraction.retraction (p : Cylinder E)) = h (b, t)
    rw [fixes p]
    exact hg true ⟨p, b.property⟩

/-- The same extension on a characteristic disk, with the constant homotopy in dimension zero. -/
theorem extend_cell (n : ℕ) (f : C(Disk (Fin n → ℝ), Y))
    (h : C(Boundary (Fin n → ℝ) × I, Y))
    (hh : ∀ b : Boundary (Fin n → ℝ), h (b, 0) = f (inclusion Metric.sphere_subset_closedBall b)) :
    ∃ H : C(Cylinder (Fin n → ℝ), Y), (∀ x, H (x, 0) = f x) ∧
      (∀ (b : Boundary (Fin n → ℝ)) (t : I), H (inclusion Metric.sphere_subset_closedBall b, t) =
        h (b, t)) ∧ (n = 0 → ∀ x t, H (x, t) = f x) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨f.comp ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun b _ => ?_, fun _ _ _ => rfl⟩
    have hb : (b : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
    have h01 : (0 : ℝ) = 1 := by simpa only [Metric.mem_sphere, hb, dist_self] using b.property
    exact (zero_ne_one h01).elim
  · obtain ⟨H, hH₀, hH⟩ := extend_disk f h hh
    exact ⟨H, hH₀, hH, fun hn' => (hn hn').elim⟩

end Disk

section CharacteristicMaps

variable {X : Type*} [TopologicalSpace X]
variable (C : Set X) [CWComplex C]

/-- A characteristic map with codomain the underlying CW subspace. -/
def characteristic (n : ℕ) (i : cell C n) : C(Disk (Fin n → ℝ), C) :=
  ⟨fun d => ⟨map n i d, RelCWComplex.closedCell_subset_complex n i ⟨d, d.property, rfl⟩⟩,
    ((RelCWComplex.continuousOn n i).restrict).subtype_mk _⟩

/-- The map out of the disjoint union of all characteristic disks. -/
def characteristicSum : (Σ ni : Σ n : ℕ, cell C n, Disk (Fin ni.1 → ℝ)) → C
  | ⟨⟨n, i⟩, d⟩ => characteristic C n i d

private theorem continuous_characteristicSum : Continuous (characteristicSum C) :=
  continuous_sigma_iff.mpr fun x => (characteristic C x.1 x.2).continuous

private theorem characteristicSum_surjective : Function.Surjective (characteristicSum C) := by
  intro x
  have hx : (x : X) ∈ ⋃ n, ⋃ i : cell C n, closedCell n i := by
    rw [CWComplex.union]
    exact x.property
  obtain ⟨n, hx⟩ := mem_iUnion.mp hx
  obtain ⟨i, d, hd, h⟩ := mem_iUnion.mp hx
  exact ⟨⟨⟨n, i⟩, ⟨d, hd⟩⟩, Subtype.ext h⟩

variable [T2Space X]

/-- The CW weak topology is the quotient topology for the disjoint union of characteristic disks. -/
theorem characteristicSum_isQuotientMap : IsQuotientMap (characteristicSum C) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨characteristicSum_surjective C, fun F => ?_⟩
  constructor
  · intro hF
    exact hF.preimage (continuous_characteristicSum C)
  · intro hF
    have hclosed : IsClosed ((Subtype.val : C → X) '' F) := by
      refine (CWComplex.closed C _ (image_subset_iff.mpr fun x _ => x.property)).mpr fun n i => ?_
      let Fdisk := characteristic C n i ⁻¹' F
      have hi : IsClosed Fdisk := isClosed_sigma_iff.mp hF ⟨n, i⟩
      have himage : (Subtype.val : C → X) '' F ∩ closedCell n i =
          (fun d : Disk (Fin n → ℝ) => map n i (d : Fin n → ℝ)) '' Fdisk := by
        ext x
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, d, hd, he⟩
          exact ⟨⟨d, hd⟩, show characteristic C n i ⟨d, hd⟩ ∈ F from
            (Subtype.ext he : characteristic C n i ⟨d, hd⟩ = y).symm ▸ hy, he⟩
        · rintro ⟨d, hd, rfl⟩
          exact ⟨⟨characteristic C n i d, hd, rfl⟩, ⟨d, d.property, rfl⟩⟩
      rw [himage]
      exact (hi.isCompact.image (continuous_subtype_val.comp (characteristic C n i).continuous)).isClosed
    have hpre := hclosed.preimage (continuous_subtype_val : Continuous (Subtype.val : C → X))
    rwa [preimage_image_eq _ Subtype.val_injective] at hpre

/-- Continuity on a CW cylinder can be checked on the characteristic cylinders. -/
theorem continuous_of_characteristic_prod {Y : Type*} [TopologicalSpace Y]
    {f : C × I → Y}
    (h : ∀ n i, Continuous fun p : Disk (Fin n → ℝ) × I =>
      f (characteristic C n i p.1, p.2)) : Continuous f := by
  let e := Homeomorph.sigmaProdDistrib
    (X := fun ni : Σ n, cell C n => Disk (Fin ni.1 → ℝ)) (Y := I)
  have hh : Continuous (fun p : Σ ni : Σ n, cell C n, Disk (Fin ni.1 → ℝ) × I =>
      f (characteristic C p.1.1 p.1.2 p.2.1, p.2.2)) :=
    continuous_sigma_iff.mpr fun ni => h ni.1 ni.2
  exact (isQuotientMap_prod_unitInterval (characteristicSum_isQuotientMap C)).continuous_iff.mpr
    (hh.comp e.continuous)

end CharacteristicMaps

section Skeleta

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- The subcomplex consisting of `A` and the cells of dimension strictly below `n`. -/
def stage (A : Subcomplex C) (n : ℕ) : Subcomplex C where
  carrier := (A : Set X) ∪ (skeletonLT C (n : ℕ∞) : Set X)
  «I» m := A.I m ∪ (skeletonLT C (n : ℕ∞)).I m
  closed' := A.closed.union (skeletonLT C (n : ℕ∞)).closed
  union' := by
    rw [empty_union, ← _root_.Topology.CWComplex.Subcomplex.union (E := A),
      ← _root_.Topology.CWComplex.Subcomplex.union (E := skeletonLT C (n : ℕ∞))]
    ext x
    simp only [mem_iUnion, mem_union, SetCoe.exists]
    aesop

private abbrev Stage (A : Subcomplex C) (n : ℕ) := ↥(stage A n : Set X)

/-- The indices of the `n`-cells outside the given subcomplex. -/
abbrev NewCell (A : Subcomplex C) (n : ℕ) := {i : cell C n // i ∉ A.I n}

private theorem stage_mono (A : Subcomplex C) {m n : ℕ} (h : m ≤ n) :
    (stage A m : Set X) ⊆ stage A n :=
  union_subset_union_right _ (RelCWComplex.skeletonLT_mono (ENat.coe_le_coe.mpr h))

private theorem stage_zero (A : Subcomplex C) : (stage A 0 : Set X) = A := by
  change (A : Set X) ∪ (skeletonLT C 0 : Set X) = A
  rw [CWComplex.skeletonLT_zero_eq_empty, union_empty]

private theorem mem_stage_cell (A : Subcomplex C) (n m : ℕ) (i : cell C m) :
    i ∈ (stage A n).I m ↔ i ∈ A.I m ∨ m < n := by
  change i ∈ A.I m ∪ (skeletonLT C (n : ℕ∞)).I m ↔ _
  rw [RelCWComplex.skeletonLT_I]
  simp only [mem_union, mem_setOf_eq, ENat.coe_lt_coe]

private def characteristicInto {A : Subcomplex C} {n m : ℕ} (i : cell C m)
    (hi : closedCell m i ⊆ stage A n) : C(Disk (Fin m → ℝ), Stage A n) :=
  ⟨fun d => ⟨map m i d, hi ⟨d, d.property, rfl⟩⟩,
    ((RelCWComplex.continuousOn m i).restrict).subtype_mk _⟩

private def characteristicNext (A : Subcomplex C) (n : ℕ) (i : cell C n) :
    C(Disk (Fin n → ℝ), Stage A (n + 1)) :=
  characteristicInto i fun _ hx => Or.inr
    (show _ ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) by
      rw [Nat.cast_add, Nat.cast_one]
      exact RelCWComplex.closedCell_subset_skeletonLT n i hx)

private def boundaryInto (A : Subcomplex C) (n : ℕ) (i : cell C n) :
    C(Boundary (Fin n → ℝ), Stage A n) :=
  ⟨fun b => ⟨map n i b, Or.inr
      (RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨b, b.property, rfl⟩)⟩,
    ((RelCWComplex.continuousOn n i).mono Metric.sphere_subset_closedBall).restrict.subtype_mk _⟩

private theorem openCell_disjoint_old (A : Subcomplex C) (n : ℕ) (i : NewCell A n) :
    Disjoint (openCell n (i : cell C n)) (stage A n : Set X) :=
  disjoint_union_right.mpr ⟨RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem A i.property,
    (RelCWComplex.disjoint_skeletonLT_openCell (n := (n : ℕ∞)) le_rfl).symm⟩

private theorem exists_new_cell (A : Subcomplex C) (n : ℕ) (x : Stage A (n + 1))
    (hx : (x : X) ∉ stage A n) :
    ∃ (i : NewCell A n) (d : Interior (Fin n → ℝ)), map n (i : cell C n) d = (x : X) := by
  have hxA : (x : X) ∉ A := fun h => hx (Or.inl h)
  have hxS : (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) :=
    (show (x : X) ∈ A ∨ (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) from x.property).resolve_left hxA
  obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeletonLT_iff.mp hxS
  have hlt := ENat.coe_lt_coe.mp hm
  have hge : n ≤ m := le_of_not_gt fun h =>
    hx (Or.inr (CWComplex.mem_skeletonLT_iff.mpr ⟨m, ENat.coe_lt_coe.mpr h, i, hi⟩))
  have hn : m = n := by omega
  subst m
  have hiA : i ∉ A.I n := fun h => hxA (CWComplex.Subcomplex.openCell_subset_of_mem A h hi)
  obtain ⟨d, hd, he⟩ := hi
  exact ⟨⟨i, hiA⟩, ⟨d, hd⟩, he⟩

variable {Y : Type*} [TopologicalSpace Y]

open scoped Classical in
private def glueValue (A : Subcomplex C) (n : ℕ) (g : C(Stage A n × I, Y))
    (w : NewCell A n → C(Disk (Fin n → ℝ) × I, Y)) (p : Stage A (n + 1) × I) : Y :=
  if hp : (p.1 : X) ∈ stage A n then g (⟨(p.1 : X), hp⟩, p.2)
  else
    let h := exists_new_cell A n p.1 hp
    w h.choose (inclusion Metric.ball_subset_closedBall h.choose_spec.choose, p.2)

private theorem glueValue_old (A : Subcomplex C) (n : ℕ) (g : C(Stage A n × I, Y))
    (w : NewCell A n → C(Disk (Fin n → ℝ) × I, Y)) (x : Stage A (n + 1))
    (hx : (x : X) ∈ stage A n) (t : I) :
    glueValue A n g w (x, t) = g (⟨(x : X), hx⟩, t) := by
  simp only [glueValue, dif_pos hx]

private theorem glueValue_new (A : Subcomplex C) (n : ℕ) (g : C(Stage A n × I, Y))
    (w : NewCell A n → C(Disk (Fin n → ℝ) × I, Y))
    (agree : ∀ (i : NewCell A n) b t, w i (inclusion Metric.sphere_subset_closedBall b, t) =
      g (boundaryInto A n i b, t))
    (i : NewCell A n) (d : Disk (Fin n → ℝ)) (t : I) :
    glueValue A n g w (characteristicNext A n i d, t) = w i (d, t) := by
  let x := characteristicNext A n i d
  by_cases hd : (d : Fin n → ℝ) ∈ Metric.ball 0 1
  · have hxi : (x : X) ∈ openCell n (i : cell C n) := ⟨d, hd, rfl⟩
    have hx : (x : X) ∉ stage A n := (openCell_disjoint_old A n i).notMem_of_mem_left hxi
    change glueValue A n g w (x, t) = _
    rw [glueValue, dif_neg hx]
    let e := exists_new_cell A n x hx
    let j := e.choose
    let z := e.choose_spec.choose
    have hzx : map n (j : cell C n) z = (x : X) := e.choose_spec.choose_spec
    have hxj : (x : X) ∈ openCell n (j : cell C n) := ⟨z, z.property, hzx⟩
    have hij : i = j := by
      apply Subtype.ext
      by_contra hn
      have hne : (⟨n, (i : cell C n)⟩ : Σ n, cell C n) ≠ ⟨n, (j : cell C n)⟩ := by
        intro he
        exact hn (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      exact (RelCWComplex.disjoint_openCell_of_ne hne).notMem_of_mem_left hxi hxj
    have heq : map n (i : cell C n) z = map n (i : cell C n) d := by
      change map n (i : cell C n) z = (x : X)
      rw [hij]
      exact hzx
    have hdEq : inclusion Metric.ball_subset_closedBall z = d := by
      apply Subtype.ext
      exact (map n (i : cell C n)).injOn
        (by rw [RelCWComplex.source_eq]; exact z.property)
        (by rw [RelCWComplex.source_eq]; exact hd) heq
    change w j (inclusion Metric.ball_subset_closedBall z, t) = w i (d, t)
    rw [← hij, hdEq]
  · let b : Boundary (Fin n → ℝ) := ⟨d,
      Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp d.property)
        (le_of_not_gt fun h => hd (Metric.mem_ball.mpr h)))⟩
    have hx : (x : X) ∈ stage A n := (boundaryInto A n i b).property
    exact (glueValue_old A n g w x hx t).trans (agree i b t).symm

private theorem continuous_glueValue (A : Subcomplex C) (n : ℕ) (g : C(Stage A n × I, Y))
    (w : NewCell A n → C(Disk (Fin n → ℝ) × I, Y))
    (agree : ∀ (i : NewCell A n) b t, w i (inclusion Metric.sphere_subset_closedBall b, t) =
      g (boundaryInto A n i b, t)) :
    Continuous (glueValue A n g w) := by
  apply continuous_of_characteristic_prod (stage A (n + 1) : Set X)
  intro m j
  let k : (stage A (n + 1)).I m := j
  by_cases hOld : (k : cell C m) ∈ A.I m ∨ m < n
  · have hk : closedCell m (k : cell C m) ⊆ stage A n := by
      rcases hOld with hA | hS
      · exact fun _ h => Or.inl (CWComplex.Subcomplex.closedCell_subset_of_mem A hA h)
      · exact fun _ h => Or.inr
          (RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hS)
            (RelCWComplex.closedCell_subset_skeletonLT m k h))
    have hc : Continuous fun p : Disk (Fin m → ℝ) × I =>
        g (characteristicInto k hk p.1, p.2) :=
      g.continuous.comp
        (((characteristicInto (k : cell C m) hk).continuous.comp continuous_fst).prodMk continuous_snd)
    refine hc.congr fun p => ?_
    let x := characteristic (stage A (n + 1) : Set X) m j p.1
    have hx : (x : X) ∈ stage A n := hk ⟨p.1, p.1.property, rfl⟩
    exact (glueValue_old A n g w x hx p.2).symm
  · have hk := (mem_stage_cell A (n + 1) m (k : cell C m)).mp k.property
    have hm : m = n := by
      have hlt := hk.resolve_left (fun h => hOld (Or.inl h))
      have hge : n ≤ m := le_of_not_gt fun h => hOld (Or.inr h)
      omega
    subst m
    let i : NewCell A n := ⟨k, fun h => hOld (Or.inl h)⟩
    exact (w i).continuous.congr fun p => (glueValue_new A n g w agree i p.1 p.2).symm

end Skeleta

section Extension

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
variable {Y : Type*} [TopologicalSpace Y]

private abbrev StageHomotopy (A : Subcomplex C) (f : C(C, Y)) (n : ℕ) :=
  {g : C(Stage A n × I, Y) //
    ∀ x : Stage A n, g (x, 0) = f ⟨(x : X), (stage A n).subset_complex x.property⟩}

private def initialStage (A : Subcomplex C) (f : C(C, Y)) (h : C(↥(A : Set X) × I, Y))
    (h₀ : ∀ a : (A : Set X), h (a, 0) = f ⟨(a : X), A.subset_complex a.property⟩) :
    StageHomotopy A f 0 := by
  let toBase : C(Stage A 0, (A : Set X)) :=
    ⟨inclusion (stage_zero A).le, continuous_inclusion _⟩
  exact ⟨h.comp (toBase.prodMap (ContinuousMap.id I)), fun x => h₀ (toBase x)⟩

private def extendStage (A : Subcomplex C) (f : C(C, Y)) (n : ℕ) (g : StageHomotopy A f n) :
    {g' : StageHomotopy A f (n + 1) //
      ∀ (x : Stage A n) (t : I),
        g'.val (inclusion (stage_mono A (Nat.le_succ n)) x, t) = g.val (x, t)} := by
  let bottom (i : NewCell A n) := f.comp (characteristic C n i)
  let side (i : NewCell A n) := g.val.comp ((boundaryInto A n i).prodMap (ContinuousMap.id I))
  have hcompat (i : NewCell A n) (b : Boundary (Fin n → ℝ)) :
      side i (b, 0) = bottom i (inclusion Metric.sphere_subset_closedBall b) :=
    g.property (boundaryInto A n i b)
  let extensions (i : NewCell A n) := extend_cell n (bottom i) (side i) (hcompat i)
  let w (i : NewCell A n) := (extensions i).choose
  have w_agree (i : NewCell A n) (b : Boundary (Fin n → ℝ)) (t : I) :
      w i (inclusion Metric.sphere_subset_closedBall b, t) = g.val (boundaryInto A n i b, t) :=
    (extensions i).choose_spec.2.1 b t
  have w_bottom (i : NewCell A n) (d : Disk (Fin n → ℝ)) : w i (d, 0) = bottom i d :=
    (extensions i).choose_spec.1 d
  refine ⟨⟨⟨glueValue A n g.val w, continuous_glueValue A n g.val w w_agree⟩, ?_⟩, ?_⟩
  · intro x
    change glueValue A n g.val w (x, 0) = _
    by_cases hx : (x : X) ∈ stage A n
    · exact (glueValue_old A n g.val w x hx 0).trans (g.property ⟨(x : X), hx⟩)
    · rw [glueValue, dif_neg hx]
      let ex := exists_new_cell A n x hx
      change w ex.choose (inclusion Metric.ball_subset_closedBall ex.choose_spec.choose, 0) = _
      exact (w_bottom _ _).trans (congrArg f (Subtype.ext ex.choose_spec.choose_spec))
  · intro x t
    exact glueValue_old A n g.val w _ x.property t

private def stages (A : Subcomplex C) (f : C(C, Y)) (h : C(↥(A : Set X) × I, Y))
    (h₀ : ∀ a : (A : Set X), h (a, 0) = f ⟨(a : X), A.subset_complex a.property⟩) :
    ∀ n, StageHomotopy A f n
  | 0 => initialStage A f h h₀
  | n + 1 => (extendStage A f n (stages A f h h₀ n)).val

private theorem stages_agree (A : Subcomplex C) (f : C(C, Y)) (h : C(↥(A : Set X) × I, Y))
    (h₀ : ∀ a : (A : Set X), h (a, 0) = f ⟨(a : X), A.subset_complex a.property⟩)
    {m n : ℕ} (hmn : m ≤ n) (x : Stage A m) (t : I) :
    (stages A f h h₀ n).val (inclusion (stage_mono A hmn) x, t) =
      (stages A f h h₀ m).val (x, t) := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    exact ((extendStage A f k (stages A f h h₀ k)).property
      (inclusion (stage_mono A hmk) x) t).trans ih

private theorem exists_stage (A : Subcomplex C) (x : C) : ∃ n : ℕ, (x : X) ∈ stage A n := by
  have hx : (x : X) ∈ ⋃ n : ℕ, (skeletonLT C (n : ℕ∞) : Set X) := by
    rw [RelCWComplex.iUnion_skeletonLT_eq_complex]
    exact x.property
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact ⟨n, Or.inr hn⟩

/-- Math Workspace anchor: h-e3e95d385054430d. The extension is built inductively on the
skeleta and descends through the product quotient. -/
theorem extend_cw_subcomplex (A : Subcomplex C) (f : C(C, Y)) (h : C(↥(A : Set X) × I, Y))
    (h₀ : ∀ a : (A : Set X), h (a, 0) = f ⟨(a : X), A.subset_complex a.property⟩) :
    ∃ H : C(C × I, Y), (∀ x, H (x, 0) = f x) ∧
      ∀ (a : (A : Set X)) (t : I), H (⟨(a : X), A.subset_complex a.property⟩, t) = h (a, t) := by
  let H : C × I → Y := fun p =>
    let e := exists_stage A p.1
    (stages A f h h₀ e.choose).val (⟨(p.1 : X), e.choose_spec⟩, p.2)
  have agrees (n : ℕ) (x : Stage A n) (t : I) :
      H (⟨(x : X), (stage A n).subset_complex x.property⟩, t) =
        (stages A f h h₀ n).val (x, t) := by
    let p : C := ⟨(x : X), (stage A n).subset_complex x.property⟩
    let e := exists_stage A p
    let m := e.choose
    let y : Stage A m := ⟨(x : X), e.choose_spec⟩
    change (stages A f h h₀ m).val (y, t) = (stages A f h h₀ n).val (x, t)
    rcases le_total m n with hmn | hnm
    · exact (stages_agree A f h h₀ hmn y t).symm
    · exact stages_agree A f h h₀ hnm x t
  have hc : Continuous H := by
    apply continuous_of_characteristic_prod C
    intro n i
    have hk : Continuous fun p : Disk (Fin n → ℝ) × I =>
        (stages A f h h₀ (n + 1)).val (characteristicNext A n i p.1, p.2) :=
      (stages A f h h₀ (n + 1)).val.continuous.comp
        ((characteristicNext A n i).continuous.prodMap continuous_id)
    exact hk.congr fun p => (agrees (n + 1) (characteristicNext A n i p.1) p.2).symm
  refine ⟨⟨H, hc⟩, ?_, ?_⟩
  · intro x
    obtain ⟨n, hx⟩ := exists_stage A x
    exact (agrees n ⟨(x : X), hx⟩ 0).trans ((stages A f h h₀ n).property _)
  · intro a t
    let x : Stage A 0 := ⟨(a : X), (stage_zero A).symm ▸ a.property⟩
    exact agrees 0 x t

end Extension

/-- In a CW space, inclusion of a subcomplex has the homotopy extension property. -/
theorem subcomplex_hasHomotopyExtension {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (A : Subcomplex (univ : Set X)) :
    HasHomotopyExtension.{u, v} (A : Set X) := by
  intro Y _ f h h₀
  let f' := f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
  obtain ⟨H, hH₀, hHA⟩ := extend_cw_subcomplex A f' h h₀
  let toUniv : C(X, (univ : Set X)) :=
    ⟨fun x => ⟨x, mem_univ _⟩, continuous_id.subtype_mk _⟩
  exact ⟨H.comp (toUniv.prodMap (ContinuousMap.id I)),
    fun x => hH₀ (toUniv x), fun a t => hHA a t⟩

theorem skeleton_hasHomotopyExtension {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (n : ℕ∞) :
    HasHomotopyExtension.{u, v} (RelCWComplex.skeleton (univ : Set X) n : Set X) :=
  subcomplex_hasHomotopyExtension (RelCWComplex.skeleton (univ : Set X) n)

/-- Homotopies on the new disks of one skeleton, fixed on their boundaries, extend
together to the CW space while fixing the preceding stage. -/
theorem extend_stage_cell_homotopies {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [TopologicalSpace Y] (A : Subcomplex (univ : Set X))
    (n : ℕ) (f : C(X, Y)) (w : NewCell A n → C(Disk (Fin n → ℝ) × I, Y))
    (hzero : ∀ (i : NewCell A n) (d : Disk (Fin n → ℝ)),
      w i (d, 0) = f (map n (i : cell (univ : Set X) n) d))
    (hboundary : ∀ (i : NewCell A n) (b : Boundary (Fin n → ℝ)) (t : I),
      w i (inclusion Metric.sphere_subset_closedBall b, t) = f (map n (i : cell (univ : Set X) n) b)) :
    ∃ H : C(X × I, Y), (∀ x, H (x, 0) = f x) ∧
      (∀ x ∈ (stage A n : Set X), ∀ t : I, H (x, t) = f x) ∧
      ∀ (i : NewCell A n) (d : Disk (Fin n → ℝ)) (t : I),
        H (map n (i : cell (univ : Set X) n) d, t) = w i (d, t) := by
  let base : C(Stage A n × I, Y) :=
    f.comp ⟨fun p => (p.1 : X), continuous_subtype_val.comp continuous_fst⟩
  have agree (i : NewCell A n) (b : Boundary (Fin n → ℝ)) (t : I) :
      w i (inclusion Metric.sphere_subset_closedBall b, t) = base (boundaryInto A n i b, t) :=
    hboundary i b t
  let glued : C(Stage A (n + 1) × I, Y) :=
    ⟨glueValue A n base w, continuous_glueValue A n base w agree⟩
  have hglued0 (x : Stage A (n + 1)) : glued (x, 0) = f (x : X) := by
    by_cases hx : (x : X) ∈ stage A n
    · exact glueValue_old A n base w x hx 0
    · obtain ⟨i, d, hd⟩ := exists_new_cell A n x hx
      let z := inclusion Metric.ball_subset_closedBall d
      have hz : characteristicNext A n i z = x := Subtype.ext hd
      rw [← hz]
      exact (glueValue_new A n base w agree i z 0).trans (hzero i z)
  obtain ⟨H, H0, Hstage⟩ :=
    subcomplex_hasHomotopyExtension (stage A (n + 1)) Y f glued hglued0
  refine ⟨H, H0, ?_, ?_⟩
  · intro x hx t
    let p : Stage A (n + 1) := ⟨x, stage_mono A (Nat.le_succ n) hx⟩
    exact (Hstage p t).trans (glueValue_old A n base w p hx t)
  · intro i d t
    exact (Hstage (characteristicNext A n i d) t).trans (glueValue_new A n base w agree i d t)

end

end MathLibrary.AlgebraicTopology.CWHomotopyExtension
