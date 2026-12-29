import MathLibrary.AlgebraicTopology.CWHomotopyExtension

namespace MathLibrary.AlgebraicTopology.FiniteCWSubcomplex

open Set Topology
open RelCWComplex (Subcomplex cell map openCell closedCell cellFrontier)
open DiskCylinderRetraction (Disk)

noncomputable section

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

abbrev CellIndex (C : Set X) [CWComplex C] := Σ n : ℕ, cell C n

/-- The union of the open cells in the specified family. -/
def openCellUnion (S : Set (CellIndex C)) : Set X :=
  ⋃ i ∈ S, openCell i.1 i.2

private theorem mem_openCellUnion {S : Set (CellIndex C)} {x : X} :
    x ∈ openCellUnion S ↔ ∃ i ∈ S, x ∈ openCell i.1 i.2 := by
  simp only [openCellUnion, mem_iUnion, exists_prop]

private theorem openCellUnion_mono {S T : Set (CellIndex C)} (h : S ⊆ T) :
    openCellUnion S ⊆ openCellUnion T := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_openCellUnion.mp hx
  exact mem_openCellUnion.mpr ⟨i, h hi, hxi⟩

private theorem eq_of_mem_openCells {i j : CellIndex C} {x : X}
    (hi : x ∈ openCell i.1 i.2) (hj : x ∈ openCell j.1 j.2) : i = j := by
  by_contra h
  exact (RelCWComplex.disjoint_openCell_of_ne h).notMem_of_mem_left hi hj

private theorem openCellUnion_selected (A : Subcomplex C) :
    openCellUnion {i : CellIndex C | i.2 ∈ A.I i.1} = A := by
  rw [← _root_.Topology.CWComplex.Subcomplex.union (E := A)]
  ext x
  simp only [mem_openCellUnion, mem_iUnion, mem_setOf_eq, Sigma.exists, SetCoe.exists, exists_prop]

variable [T2Space X]

/-- Math Workspace anchor: h-901c20537191da35. A union of open cells that contains the
closed cell of every member is a subcomplex. -/
def subcomplexOfCellUnion (S : Set (CellIndex C))
    (hS : ∀ i ∈ S, closedCell i.1 i.2 ⊆ openCellUnion S) : Subcomplex C :=
  CWComplex.Subcomplex.mk' C (openCellUnion S)
    (fun n => {i : cell C n | (⟨n, i⟩ : CellIndex C) ∈ S})
    (fun n i => hS ⟨n, i.1⟩ i.2) (by
      ext x
      simp only [mem_iUnion, SetCoe.exists, mem_setOf_eq, mem_openCellUnion, Sigma.exists, exists_prop])

/-- A closure-stable union of open cells is closed in the ambient space. -/
theorem isClosed_openCellUnion (S : Set (CellIndex C))
    (hS : ∀ i ∈ S, closedCell i.1 i.2 ⊆ openCellUnion S) :
    IsClosed (openCellUnion S) :=
  (subcomplexOfCellUnion S hS).closed

/-- Closedness on a closure-stable cell union is tested using exactly the selected
characteristic disks. -/
theorem cellUnion_isClosed_iff (S : Set (CellIndex C))
    (hS : ∀ i ∈ S, closedCell i.1 i.2 ⊆ openCellUnion S) {F : Set X}
    (hF : F ⊆ openCellUnion S) :
    IsClosed F ↔ ∀ i ∈ S,
      IsClosed ((fun d : Disk (Fin i.1 → ℝ) => map i.1 i.2 d) ⁻¹' F) := by
  let A := subcomplexOfCellUnion S hS
  let G : Set ↥(openCellUnion S) := Subtype.val ⁻¹' F
  have hrel : IsClosed F ↔ IsClosed G :=
    (isClosed_openCellUnion S hS).isClosedEmbedding_subtypeVal.isClosed_iff_preimage_isClosed
      (fun x hx => ⟨⟨x, hF hx⟩, rfl⟩)
  have hq : IsClosed G ↔ IsClosed (CWHomotopyExtension.characteristicSum (A : Set X) ⁻¹' G) :=
    (CWHomotopyExtension.characteristicSum_isQuotientMap (A : Set X)).isClosed_preimage.symm
  rw [hrel, hq, isClosed_sigma_iff]
  constructor
  · intro h i hi
    exact h ⟨i.1, ⟨i.2, hi⟩⟩
  · rintro h ⟨n, i⟩
    exact h ⟨n, i.1⟩ i.2

/-- An arbitrary union of subcomplexes inherits a CW subcomplex structure. -/
theorem union_subcomplexes {ι : Type*} (A : ι → Subcomplex C) :
    ∃ B : Subcomplex C, (B : Set X) = ⋃ a, (A a : Set X) := by
  let selected (a : ι) : Set (CellIndex C) := {i | i.2 ∈ (A a).I i.1}
  let S := ⋃ a, selected a
  have hu : openCellUnion S = ⋃ a, (A a : Set X) := by
    simp_rw [← openCellUnion_selected]
    ext x
    simp only [S, mem_openCellUnion, mem_iUnion]
    aesop
  have hs (i : CellIndex C) (hi : i ∈ S) : closedCell i.1 i.2 ⊆ openCellUnion S := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp hi
    rw [hu]
    exact (CWComplex.Subcomplex.closedCell_subset_of_mem (A a) ha).trans
      (subset_iUnion (fun a => (A a : Set X)) a)
  exact ⟨subcomplexOfCellUnion S hs, hu⟩

omit [T2Space X] in
private theorem finite_frontier_cover (i : CellIndex C) :
    ∃ T : Finset (CellIndex C), (∀ j ∈ T, j.1 < i.1) ∧
      cellFrontier i.1 i.2 ⊆ openCellUnion (↑T : Set (CellIndex C)) := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell i.1 i.2
  let T := (Finset.range i.1).sigma I
  refine ⟨T, fun j hj => Finset.mem_range.mp (Finset.mem_sigma.mp hj).1, ?_⟩
  intro x hx
  have hxI := hI hx
  simp only [mem_iUnion, exists_prop] at hxI
  obtain ⟨n, hn, j, hj, hxj⟩ := hxI
  exact mem_openCellUnion.mpr ⟨⟨n, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hn, hj⟩, hxj⟩

omit [T2Space X] in
/-- A closed cell meets only finitely many open cells, including its own. -/
theorem finite_openCells_meeting_closedCell (i : CellIndex C) :
    {j : CellIndex C | (openCell j.1 j.2 ∩ closedCell i.1 i.2).Nonempty}.Finite := by
  obtain ⟨T, _, hT⟩ := finite_frontier_cover i
  refine (T.finite_toSet.insert i).subset fun j hj => ?_
  obtain ⟨x, hxj, hxi⟩ := hj
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxi
  rcases hxi with hxf | hxi
  · obtain ⟨k, hk, hxk⟩ := mem_openCellUnion.mp (hT hxf)
    have h := eq_of_mem_openCells hxj hxk
    exact Or.inr (h.symm ▸ hk)
  · exact Or.inl (eq_of_mem_openCells hxj hxi)

private def cellsMeeting (K : Set X) : Set (CellIndex C) :=
  {i | (K ∩ openCell i.1 i.2).Nonempty}

/-- The open cells that meet a compact set are finite. A choice of one point per such cell
has all its subsets closed, and is therefore a closed discrete subset of the compact set. -/
theorem finite_cellsMeeting_of_isCompact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    {i : CellIndex C | (K ∩ openCell i.1 i.2).Nonempty}.Finite := by
  let S := cellsMeeting (C := C) K
  let point : S → X := fun i => i.property.choose
  have hpoint (i : S) : point i ∈ K ∩ openCell i.1.1 i.1.2 := i.property.choose_spec
  have hpinj : Function.Injective point := by
    intro i j he
    exact Subtype.ext (eq_of_mem_openCells (hpoint i).2 (he.symm ▸ (hpoint j).2))
  have hPK : range point ⊆ K := by
    rintro x ⟨i, rfl⟩
    exact (hpoint i).1
  have hclosed (F : Set X) (hF : F ⊆ range point) : IsClosed F := by
    refine (CWComplex.closed C F (hF.trans (hPK.trans hKC))).mpr fun n i => ?_
    let M := {j : CellIndex C | (openCell j.1 j.2 ∩ closedCell n i).Nonempty}
    have hM : M.Finite := finite_openCells_meeting_closedCell ⟨n, i⟩
    have hfin : ((Subtype.val : S → CellIndex C) ⁻¹' M).Finite :=
      hM.preimage Subtype.val_injective.injOn
    refine ((hfin.image point).subset ?_).isClosed
    intro x hx
    obtain ⟨j, rfl⟩ := hF hx.1
    exact ⟨j, ⟨point j, (hpoint j).2, hx.2⟩, rfl⟩
  have hdisc : IsDiscrete (range point) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_forall_isClosed]
    intro F
    have hF := hclosed (Subtype.val '' F) (image_subset_iff.mpr (fun x _ => x.property))
    have hpre := hF.preimage (continuous_subtype_val : Continuous (Subtype.val : range point → X))
    rwa [preimage_image_eq _ Subtype.val_injective] at hpre
  have hcompact := hK.of_isClosed_subset (hclosed _ Subset.rfl) hPK
  letI : _root_.Finite (range point) := (hcompact.finite hdisc).to_subtype
  exact finite_coe_iff.mp
    (Finite.of_injective (fun x : S => (⟨point x, mem_range_self x⟩ : range point))
      (fun _ _ h => hpinj (congrArg Subtype.val h)))

omit [T2Space X] in
/-- A single cell belongs to a finite family closed under taking the boundaries of its cells. -/
theorem finite_closed_cell_family (n : ℕ) (i : cell C n) :
    ∃ S : Set (CellIndex C), S.Finite ∧ (⟨n, i⟩ : CellIndex C) ∈ S ∧
      ∀ j ∈ S, closedCell j.1 j.2 ⊆ openCellUnion S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let root : CellIndex C := ⟨n, i⟩
    obtain ⟨T, hT, hFront⟩ := finite_frontier_cover root
    have child (j : ↥(↑T : Set (CellIndex C))) := ih j.1.1 (hT j.1 j.2) j.1.2
    choose family finite_family mem_family closed_family using child
    let U : Set (CellIndex C) := insert root (⋃ j, family j)
    letI : _root_.Finite ↥(↑T : Set (CellIndex C)) := T.finite_toSet.to_subtype
    have hU (j : ↥(↑T : Set (CellIndex C))) : family j ⊆ U :=
      (subset_iUnion family j).trans (subset_insert _ _)
    have hsub : (↑T : Set (CellIndex C)) ⊆ U :=
      fun j hj => hU ⟨j, hj⟩ (mem_family ⟨j, hj⟩)
    refine ⟨U, (Set.finite_iUnion finite_family).insert root, mem_insert _ _, ?_⟩
    intro j hj
    rcases mem_insert_iff.mp hj with rfl | hj
    · rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
      exact union_subset (hFront.trans (openCellUnion_mono hsub))
        (fun _ hx => mem_openCellUnion.mpr ⟨root, mem_insert _ _, hx⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hj
      exact (closed_family k j hk).trans (openCellUnion_mono (hU k))

omit [T2Space X] in
private theorem exists_openCell_of_mem {x : X} (hx : x ∈ C) :
    ∃ i : CellIndex C, x ∈ openCell i.1 i.2 := by
  have hx' : x ∈ ⋃ n, ⋃ i : cell C n, openCell n i := by
    rwa [CWComplex.iUnion_openCell_eq_complex]
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  exact ⟨⟨n, i⟩, hi⟩

/-- Math Workspace anchor: h-eb5fc964eb0a39b9. Every compact subset of a CW complex lies
in a finite subcomplex. -/
theorem compact_subset_finite_subcomplex {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ A : Subcomplex C, K ⊆ A ∧ CWComplex.Finite (A : Set X) := by
  let S := cellsMeeting (C := C) K
  letI : _root_.Finite S := (finite_cellsMeeting_of_isCompact hK hKC).to_subtype
  have hcell (i : S) := finite_closed_cell_family i.1.1 i.1.2
  choose family finite_family mem_family closed_family using hcell
  let U := ⋃ i, family i
  have hU : U.Finite := Set.finite_iUnion finite_family
  have hclosed (j : CellIndex C) (hj : j ∈ U) : closedCell j.1 j.2 ⊆ openCellUnion U := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hj
    exact (closed_family i j hi).trans (openCellUnion_mono (subset_iUnion family i))
  let A := subcomplexOfCellUnion U hclosed
  have hKA : K ⊆ A := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_openCell_of_mem (hKC hx)
    let j : S := ⟨i, ⟨x, hx, hi⟩⟩
    exact mem_openCellUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_family j⟩, hi⟩
  letI : _root_.Finite U := hU.to_subtype
  let toSupport (p : CellIndex (A : Set X)) : U :=
    let i : A.I p.1 := p.2
    ⟨⟨p.1, i.1⟩, i.2⟩
  have hinj : Function.Injective toSupport := by
    rintro ⟨n, i⟩ ⟨m, j⟩ h
    have hval := congrArg Subtype.val h
    have hnm : n = m := congrArg Sigma.fst hval
    subst m
    have hij : (i : A.I n).val = (j : A.I n).val := eq_of_heq (Sigma.mk.inj_iff.mp hval).2
    exact congrArg (Sigma.mk n) (show i = j from Subtype.ext hij)
  exact ⟨A, hKA, (CWComplex.finite_iff_finite_cells (C := (A : Set X))).mpr
    (Finite.of_injective toSupport hinj)⟩

end

end MathLibrary.AlgebraicTopology.FiniteCWSubcomplex
