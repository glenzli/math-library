import MathLibrary.AlgebraicTopology.CellularAvoidance
import MathLibrary.AlgebraicTopology.FiniteCWSubcomplex

namespace MathLibrary.AlgebraicTopology.CWCellRemoval

open Set Topology unitInterval
open RelCWComplex (Subcomplex cell map openCell closedCell cellFrontier skeleton skeletonLT)
open DiskCellAttachment (Interior)
open DiskCylinderRetraction (Disk)
open FiniteCWSubcomplex (CellIndex openCellUnion subcomplexOfCellUnion)

noncomputable section

section RoundDisks

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def normTransfer (e : V ≃L[ℝ] W) (x : V) : W :=
  (‖x‖ / ‖e x‖) • e x

private theorem normTransfer_zero (e : V ≃L[ℝ] W) : normTransfer e 0 = 0 := by
  simp [normTransfer]

private theorem norm_normTransfer (e : V ≃L[ℝ] W) (x : V) : ‖normTransfer e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, normTransfer_zero]
  · have hd : 0 < ‖e x‖ := norm_pos_iff.mpr fun h => hx (e.injective (by simpa using h))
    rw [normTransfer, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hd.le),
      div_mul_cancel₀ _ hd.ne']

private theorem continuous_normTransfer (e : V ≃L[ℝ] W) : Continuous (normTransfer e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun y hy => ?_⟩
    simpa only [normTransfer_zero, dist_zero_right, norm_normTransfer] using hy
  · have hd : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hx (e.injective (by simpa using h))
    have he : ContinuousAt (fun z => ‖e z‖) x := e.continuous.continuousAt.norm
    exact (continuous_norm.continuousAt.div he hd).smul e.continuous.continuousAt

private theorem normTransfer_inverse (e : V ≃L[ℝ] W) (x : V) :
    normTransfer e.symm (normTransfer e x) = x := by
  by_cases hx : x = 0
  · simp [hx, normTransfer_zero]
  · let a := ‖x‖ / ‖e x‖
    have hxPos := norm_pos_iff.mpr hx
    have he : e x ≠ 0 := fun h => hx (e.injective (by simpa using h))
    have ha : 0 < a := div_pos hxPos (norm_pos_iff.mpr he)
    have hs : e.symm (normTransfer e x) = a • x := by simp [normTransfer, a]
    change (‖normTransfer e x‖ / ‖e.symm (normTransfer e x)‖) •
        e.symm (normTransfer e x) = x
    rw [norm_normTransfer, hs, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
    have hh : (‖x‖ / (a * ‖x‖)) * a = 1 := by field_simp [ha.ne', hxPos.ne']
    rw [hh, one_smul]

private def radialHomeomorph (e : V ≃L[ℝ] W) : V ≃ₜ W where
  toFun := normTransfer e
  invFun := normTransfer e.symm
  left_inv := normTransfer_inverse e
  right_inv x := normTransfer_inverse e.symm x
  continuous_toFun := continuous_normTransfer e
  continuous_invFun := continuous_normTransfer e.symm

private def roundToMax (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
  radialHomeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))

private theorem norm_roundToMax (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖roundToMax n x‖ = ‖x‖ := norm_normTransfer _ x

/-- The round Euclidean disk and the maximum-norm disk have a norm-preserving
homeomorphism that also identifies their interiors. -/
def roundDiskEquiv (n : ℕ) : Disk (EuclideanSpace ℝ (Fin n)) ≃ₜ Disk (Fin n → ℝ) :=
  (roundToMax n).subtype fun x => by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_roundToMax]

/-- The norm-preserving identification restricted to the open disks. -/
def roundInteriorEquiv (n : ℕ) :
    Interior (EuclideanSpace ℝ (Fin n)) ≃ₜ Interior (Fin n → ℝ) :=
  (roundToMax n).subtype fun x => by
    simp only [Metric.mem_ball, dist_zero_right, norm_roundToMax]

/-- The closed-disk identification carries exactly the interior to the interior. -/
theorem roundDiskEquiv_mem_interior (n : ℕ) (d : Disk (EuclideanSpace ℝ (Fin n))) :
    ((roundDiskEquiv n d : Disk (Fin n → ℝ)) : Fin n → ℝ) ∈ Metric.ball 0 1 ↔
      (d : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 := by
  change roundToMax n (d : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 ↔ _
  simp only [Metric.mem_ball, dist_zero_right, norm_roundToMax]

end RoundDisks

section Cells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

omit [T2Space X] in
private theorem openCell_eq_target (n : ℕ) (i : cell C n) :
    openCell n i = (map n i).target := by
  rw [openCell, ← RelCWComplex.source_eq n i, (map n i).image_source_eq_target]

private def chartInAmbient (n : ℕ) (i : cell C n) :
    Interior (Fin n → ℝ) ≃ₜ ↥(openCell n i) := by
  let φ := map n i
  have hsource : φ.source = Metric.ball 0 1 := RelCWComplex.source_eq n i
  have htarget : openCell n i = φ.target := openCell_eq_target n i
  let h : φ.source ≃ₜ φ.target := {
    toEquiv := φ.toEquiv
    continuous_toFun :=
      ((RelCWComplex.continuousOn n i).mono
        (by rw [hsource]; exact Metric.ball_subset_closedBall)).restrict.subtype_mk _
    continuous_invFun := (RelCWComplex.continuousOn_symm n i).restrict.subtype_mk _
  }
  exact ((Homeomorph.setCongr hsource.symm).trans h).trans (Homeomorph.setCongr htarget.symm)

private def intoCarrier (A : Set X) (hA : A ⊆ C) :
    A ≃ₜ ↥((Subtype.val : C → X) ⁻¹' A) where
  toFun x := ⟨⟨(x : X), hA x.property⟩, x.property⟩
  invFun x := ⟨((x.val : C) : X), x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Coordinates on the open cell induced by the Euclidean unit disk. -/
def roundOpenCellChart (n : ℕ) (i : cell C n) :
    Interior (EuclideanSpace ℝ (Fin n)) ≃ₜ ↥((Subtype.val : C → X) ⁻¹' openCell n i) :=
  ((roundInteriorEquiv n).trans (chartInAmbient n i)).trans
    (intoCarrier (openCell n i) (RelCWComplex.openCell_subset_complex n i))

/-- The same characteristic map parametrized by the round unit disk. -/
def roundCharacteristic (n : ℕ) (i : cell C n) : C(Disk (EuclideanSpace ℝ (Fin n)), C) :=
  ⟨fun d => CWHomotopyExtension.characteristicSum C ⟨⟨n, i⟩, roundDiskEquiv n d⟩,
    (CWHomotopyExtension.characteristicSum_isQuotientMap C).continuous.comp
      (continuous_sigmaMk.comp (roundDiskEquiv n).continuous)⟩

theorem roundOpenCellChart_apply (n : ℕ) (i : cell C n)
    (x : Interior (EuclideanSpace ℝ (Fin n))) :
    ((roundOpenCellChart n i x).val : C) =
      roundCharacteristic n i (inclusion Metric.ball_subset_closedBall x) := rfl

private theorem characteristic_mem_openCell (n : ℕ) (i : cell C n) (d : Disk (Fin n → ℝ)) :
    map n i d ∈ openCell n i ↔ (d : Fin n → ℝ) ∈ Metric.ball 0 1 := by
  refine ⟨fun h => ?_, fun h => ⟨d, h, rfl⟩⟩
  by_contra hn
  have hd : (d : Fin n → ℝ) ∈ Metric.sphere 0 1 :=
    Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp d.property)
      (le_of_not_gt fun ht => hn (Metric.mem_ball.mpr ht)))
  have hs : map n i d ∈ skeletonLT C (n : ℕ∞) :=
    RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨d, hd, rfl⟩
  exact (RelCWComplex.disjoint_skeletonLT_openCell (C := C) (j := i) (n := (n : ℕ∞))
    le_rfl).notMem_of_mem_left hs h

theorem roundCharacteristic_mem_openCell (n : ℕ) (i : cell C n)
    (d : Disk (EuclideanSpace ℝ (Fin n))) :
    (roundCharacteristic n i d : X) ∈ openCell n i ↔ (d : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 :=
  (characteristic_mem_openCell n i (roundDiskEquiv n d)).trans (roundDiskEquiv_mem_interior n d)

omit [T2Space X] in
private theorem mem_openCellUnion {S : Set (CellIndex C)} {x : X} :
    x ∈ openCellUnion S ↔ ∃ i ∈ S, x ∈ openCell i.1 i.2 := by
  simp only [openCellUnion, mem_iUnion, exists_prop]

omit [T2Space X] in
private theorem eq_of_mem_openCell {i j : CellIndex C} {x : X}
    (hi : x ∈ openCell i.1 i.2) (hj : x ∈ openCell j.1 j.2) : i = j := by
  by_contra h
  exact (RelCWComplex.disjoint_openCell_of_ne h).notMem_of_mem_left hi hj

/-- Removing the open cell of maximal dimension leaves a CW subcomplex. -/
def removeHighestCell (i : CellIndex C) (hmax : ∀ j : CellIndex C, j.1 ≤ i.1) : Subcomplex C :=
  subcomplexOfCellUnion {j | j ≠ i} fun j hj => by
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
    rintro x (hx | hx)
    · obtain ⟨_, hcover⟩ := CWComplex.cellFrontier_subset_finite_openCell j.1 j.2
      have h := hcover hx
      simp only [mem_iUnion, exists_prop] at h
      obtain ⟨m, hm, k, _, hk⟩ := h
      have hne : (⟨m, k⟩ : CellIndex C) ≠ i := by
        intro heq
        have he := congrArg Sigma.fst heq
        exact ((hm.trans_le (hmax j)).ne he)
      exact mem_openCellUnion.mpr ⟨⟨m, k⟩, hne, hk⟩
    · exact mem_openCellUnion.mpr ⟨j, hj, hx⟩

theorem removeHighestCell_carrier (i : CellIndex C) (hmax : ∀ j : CellIndex C, j.1 ≤ i.1) :
    (removeHighestCell i hmax : Set X) = C \ openCell i.1 i.2 := by
  ext x
  change x ∈ openCellUnion {j : CellIndex C | j ≠ i} ↔ _
  rw [mem_openCellUnion]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨RelCWComplex.openCell_subset_complex j.1 j.2 hx, fun hi => hj (eq_of_mem_openCell hx hi)⟩
  · rintro ⟨hxC, hxi⟩
    have hx : x ∈ ⋃ n, ⋃ j : cell C n, openCell n j := by
      rwa [CWComplex.iUnion_openCell_eq_complex]
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact ⟨⟨m, j⟩, fun h => hxi (h ▸ hj), hj⟩

private theorem mem_subcomplex_skeleton (A : Subcomplex C) (n : ℕ∞) (x : X) :
    x ∈ skeleton (A : Set X) n ↔ x ∈ A ∧ x ∈ skeleton C n := by
  constructor
  · intro hx
    obtain ⟨m, hm, j, hj⟩ := CWComplex.exists_mem_openCell_of_mem_skeleton.mp hx
    let k : A.I m := j
    exact ⟨CWComplex.Subcomplex.openCell_subset_of_mem A k.property hj,
      CWComplex.exists_mem_openCell_of_mem_skeleton.mpr ⟨m, hm, k, hj⟩⟩
  · rintro ⟨hx, hsk⟩
    obtain ⟨m, hm, j, hj⟩ := CWComplex.exists_mem_openCell_of_mem_skeleton.mp hsk
    have hk : j ∈ A.I m := by
      by_contra h
      exact (CWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem A h).notMem_of_mem_left hj hx
    exact CWComplex.exists_mem_openCell_of_mem_skeleton.mpr ⟨m, hm, (⟨j, hk⟩ : A.I m), hj⟩

/-- The skeleton of a subcomplex agrees with the restriction of the ambient skeleton. -/
theorem subcomplex_skeleton_eq_inter (A : Subcomplex C) (n : ℕ∞) :
    (skeleton (A : Set X) n : Set X) = (A : Set X) ∩ (skeleton C n : Set X) :=
  Set.ext (mem_subcomplex_skeleton A n)

theorem removeHighestCell_preserves_skeleton (i : CellIndex C)
    (hmax : ∀ j : CellIndex C, j.1 ≤ i.1) {n : ℕ} (hn : n < i.1) :
    (skeleton (removeHighestCell i hmax : Set X) (n : ℕ∞) : Set X) =
      (skeleton C (n : ℕ∞) : Set X) := by
  rw [subcomplex_skeleton_eq_inter, inter_eq_right, removeHighestCell_carrier]
  intro x hx
  exact ⟨(skeleton C (n : ℕ∞)).subset_complex hx,
    (RelCWComplex.disjoint_skeleton_openCell (j := i.2)
      (ENat.coe_lt_coe.mpr hn)).notMem_of_mem_left hx⟩

private theorem card_removeHighestCell_lt [CWComplex.Finite C] (i : CellIndex C)
    (hmax : ∀ j : CellIndex C, j.1 ≤ i.1) :
    Nat.card (CellIndex (removeHighestCell i hmax : Set X)) < Nat.card (CellIndex C) := by
  classical
  let D := removeHighestCell i hmax
  letI : Finite (CellIndex C) := (CWComplex.finite_iff_finite_cells (C := C)).mp inferInstance
  letI : Finite (CellIndex (D : Set X)) :=
    (CWComplex.finite_iff_finite_cells (C := (D : Set X))).mp inferInstance
  letI := Fintype.ofFinite (CellIndex C)
  letI := Fintype.ofFinite (CellIndex (D : Set X))
  let inc : CellIndex (D : Set X) → CellIndex C :=
    fun ⟨n, j⟩ => ⟨n, (j : D.I n).val⟩
  have hi : Function.Injective inc := by
    rintro ⟨n, a⟩ ⟨m, b⟩ h
    have hn : n = m := congrArg Sigma.fst h
    subst m
    have hab : (a : D.I n).val = (b : D.I n).val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk n) (show a = b from Subtype.ext hab)
  have hn : ¬ Function.Surjective inc := by
    intro h
    obtain ⟨j, hj⟩ := h i
    have hs : (inc j).2 ∈ D.I (inc j).1 := (j.2 : D.I j.1).property
    rw [hj] at hs
    exact (show i ≠ i from hs) rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective inc hi hn

end Cells

section FiniteDescent

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem finite_into_skeleton_aux (s : Set E) (hs : IsCompact s) (n : ℕ)
    (hdim : Module.finrank ℝ E ≤ n) (A : Set s) (N : ℕ) :
    ∀ (C : Set X) [CWComplex C] [CWComplex.Finite C], Nat.card (CellIndex C) = N →
      ∀ (f : C(s, C)), (∀ x ∈ A, (f x : X) ∈ skeleton C (n : ℕ∞)) →
        ∃ g : C(s, C), Nonempty (f.HomotopyRel g A) ∧ ∀ x, (g x : X) ∈ skeleton C (n : ℕ∞) := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro C _ _ hCard f hA
    by_cases hall : ∀ j : CellIndex C, j.1 ≤ n
    · refine ⟨f, ⟨ContinuousMap.HomotopyRel.refl f A⟩, fun x => ?_⟩
      have hx : (f x : X) ∈ ⋃ m, ⋃ j : cell C m, openCell m j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact (f x).property
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hm
      exact CWComplex.exists_mem_openCell_of_mem_skeleton.mpr
        ⟨m, ENat.coe_le_coe.mpr (hall ⟨m, j⟩), j, hj⟩
    · obtain ⟨l, hl⟩ := not_forall.mp hall
      letI : Finite (CellIndex C) := (CWComplex.finite_iff_finite_cells (C := C)).mp inferInstance
      letI := Fintype.ofFinite (CellIndex C)
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (CellIndex C))
        Sigma.fst ⟨l, Finset.mem_univ _⟩
      have hmax (j : CellIndex C) : j.1 ≤ i.1 := hi j (Finset.mem_univ _)
      have hn : n < i.1 := (lt_of_not_ge hl).trans_le (hmax l)
      let D := removeHighestCell i hmax
      let e : Set C := Subtype.val ⁻¹' openCell i.1 i.2
      have he : IsOpen e := by
        have heq : e = (Subtype.val ⁻¹' (D : Set X))ᶜ := by
          ext x
          change (x : X) ∈ openCell i.1 i.2 ↔ (x : X) ∉ (D : Set X)
          rw [removeHighestCell_carrier]
          simp [x.property]
        rw [heq]
        exact (D.closed.preimage continuous_subtype_val).isOpen_compl
      have hrank : Module.finrank ℝ E < Module.finrank ℝ (EuclideanSpace ℝ (Fin i.1)) := by
        rw [finrank_euclideanSpace_fin]
        exact hdim.trans_lt hn
      have heA (x : s) (hx : x ∈ A) : f x ∉ e :=
        (RelCWComplex.disjoint_skeleton_openCell (j := i.2)
          (ENat.coe_lt_coe.mpr hn)).notMem_of_mem_left (hA x hx)
      obtain ⟨g, hfg, hg⟩ := CellularAvoidance.remove_open_cell s hs he
        (roundOpenCellChart i.1 i.2) (roundCharacteristic i.1 i.2)
        (roundOpenCellChart_apply i.1 i.2) (roundCharacteristic_mem_openCell i.1 i.2)
        f hrank A heA
      have hD (x : s) : (g x : X) ∈ (D : Set X) := by
        change (g x : X) ∈ (removeHighestCell i hmax : Set X)
        rw [removeHighestCell_carrier]
        exact ⟨(g x).property, hg x⟩
      let gD : C(s, (D : Set X)) :=
        ⟨fun x => ⟨(g x : X), hD x⟩, (continuous_subtype_val.comp g.continuous).subtype_mk hD⟩
      have hDA (x : s) (hx : x ∈ A) : (gD x : X) ∈ skeleton (D : Set X) (n : ℕ∞) := by
        change (g x : X) ∈ (skeleton (removeHighestCell i hmax : Set X) (n : ℕ∞) : Set X)
        rw [removeHighestCell_preserves_skeleton i hmax hn, ← hfg.some.fst_eq_snd hx]
        exact hA x hx
      have hcard : Nat.card (CellIndex (D : Set X)) < N := by
        rw [← hCard]
        exact card_removeHighestCell_lt i hmax
      obtain ⟨g', hgg', hg'⟩ := ih (Nat.card (CellIndex (D : Set X))) hcard (D : Set X) rfl gD hDA
      let inc : C((D : Set X), C) :=
        ⟨inclusion D.subset_complex, continuous_inclusion _⟩
      refine ⟨inc.comp g', ⟨hfg.some.trans (hgg'.some.compContinuousMap inc)⟩, fun x => ?_⟩
      have hx : (g' x : X) ∈ (skeleton (removeHighestCell i hmax : Set X) (n : ℕ∞) : Set X) :=
        hg' x
      rw [removeHighestCell_preserves_skeleton i hmax hn] at hx
      exact hx

/-- A map from a compact subset of rank at most `n` into a finite CW complex
can be pushed into the `n`-skeleton, keeping fixed every prescribed point
already mapped there. -/
theorem finite_into_skeleton (s : Set E) (hs : IsCompact s) (n : ℕ)
    (hdim : Module.finrank ℝ E ≤ n) {C : Set X} [CWComplex C] [CWComplex.Finite C]
    (f : C(s, C)) (A : Set s) (hA : ∀ x ∈ A, (f x : X) ∈ skeleton C (n : ℕ∞)) :
    ∃ g : C(s, C), Nonempty (f.HomotopyRel g A) ∧ ∀ x, (g x : X) ∈ skeleton C (n : ℕ∞) :=
  finite_into_skeleton_aux s hs n hdim A (Nat.card (CellIndex C)) C rfl f hA

/-- Math Workspace anchor: h-6d4371e649ca2c63. The disk-dimensional pushing step into the
`n`-skeleton holds in an arbitrary CW complex, since the image lies in a finite CW subcomplex. -/
theorem compact_source_into_skeleton (s : Set E) (hs : IsCompact s) (n : ℕ)
    (hdim : Module.finrank ℝ E ≤ n) {C : Set X} [CWComplex C]
    (f : C(s, C)) (A : Set s) (hA : ∀ x ∈ A, (f x : X) ∈ skeleton C (n : ℕ∞)) :
    ∃ g : C(s, C), Nonempty (f.HomotopyRel g A) ∧ ∀ x, (g x : X) ∈ skeleton C (n : ℕ∞) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let imageMap : C(s, X) := ⟨fun x => (f x : X), continuous_subtype_val.comp f.continuous⟩
  have hKC : range imageMap ⊆ C := by rintro x ⟨z, rfl⟩; exact (f z).property
  obtain ⟨B, hBC, hfinite⟩ :=
    FiniteCWSubcomplex.compact_subset_finite_subcomplex (isCompact_range imageMap.continuous) hKC
  letI : CWComplex.Finite (B : Set X) := hfinite
  let fB : C(s, (B : Set X)) :=
    ⟨fun x => ⟨imageMap x, hBC (mem_range_self x)⟩, imageMap.continuous.subtype_mk _⟩
  have hAB (x : s) (hx : x ∈ A) : (fB x : X) ∈ skeleton (B : Set X) (n : ℕ∞) := by
    exact (mem_subcomplex_skeleton B (n : ℕ∞) _).mpr ⟨(fB x).property, hA x hx⟩
  obtain ⟨gB, hhom, hg⟩ := finite_into_skeleton s hs n hdim fB A hAB
  let inc : C((B : Set X), C) :=
    ⟨inclusion B.subset_complex, continuous_inclusion _⟩
  refine ⟨inc.comp gB, ⟨hhom.some.compContinuousMap inc⟩, fun x => ?_⟩
  exact ((mem_subcomplex_skeleton B (n : ℕ∞) _).mp (hg x)).2

end FiniteDescent

end

end MathLibrary.AlgebraicTopology.CWCellRemoval
