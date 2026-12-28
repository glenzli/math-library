import MathLibrary.UniversalAlgebra.PlaneSeparatingCongruences

namespace MathLibrary.UniversalAlgebra.PlaneModularCongruence

open FirstOrder CubeCongruenceGluing PlaneSeparatingCongruences
attribute [local instance] fieldModuleStructure
universe u v
variable (K : Type u) [Field K]

local notation "MCon" M => AlgebraCongruence (interpretedFinitaryOperations (fieldModuleLanguage K) M)

/-- Math Workspace anchor: h-80235264efa43156 fieldModuleMalcevTerm. -/
def fieldModuleMalcevTerm : (fieldModuleLanguage K).Term (Fin 3) :=
  Language.Term.func FieldModuleSymbol.add ![
    Language.Term.func FieldModuleSymbol.add ![Language.Term.var 0,
      Language.Term.func (FieldModuleSymbol.smul (-1 : K)) ![Language.Term.var 1] ],
    Language.Term.var 2]

/-- Math Workspace anchor: h-80235264efa43156 field_module_malcev_identities. -/
theorem field_module_malcev_identities (M : Type v) [AddCommGroup M] [Module K M] :
    MalcevIdentities (B:=M) (fieldModuleMalcevTerm K) := by
  constructor
  · intro x y
    change x + (-1:K) • y + y = x
    simp [add_assoc]
  · intro x y
    change x + (-1:K) • x + y = y
    simp

/-- Math Workspace anchor: h-80235264efa43156 field_module_congruences_permute. -/
theorem field_module_congruences_permute (M : Type v) [AddCommGroup M] [Module K M] :
    PairwiseLanguageCongruencePermutes (fieldModuleLanguage K) M :=
  malcev_term_congruences_permute (fieldModuleMalcevTerm K) (field_module_malcev_identities K M)

/-- Math Workspace anchor: h-80235264efa43156 field_module_congruence_modular_law. -/
theorem field_module_congruence_modular_law {M : Type v} [AddCommGroup M] [Module K M]
    (A B C : MCon M) (h : A ≤ C) : A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ C := by
  apply Subtype.ext
  rw [congruence_sup_val,congruence_inf_val,congruence_inf_val,congruence_sup_val]
  exact permutable_congruence_modular_law (field_module_congruences_permute K M)
    A.val B.val C.val A.property B.property h

/-- Math Workspace anchor: h-80235264efa43156 field_module_congruence_modular_lattice. -/
theorem field_module_congruence_modular_lattice (M : Type v) [AddCommGroup M] [Module K M] :
    IsModularLattice (MCon M) := by
  constructor
  intro A B C h
  rw [field_module_congruence_modular_law K A B C h]

/-- Math Workspace anchor: h-80235264efa43156 subspace_congruence_intersection. -/
theorem subspace_congruence_intersection {M : Type v} [AddCommGroup M] [Module K M]
    (U V : Submodule K M) :
    subspaceCongruence K (U ⊓ V) = subspaceCongruence K U ⊓ subspaceCongruence K V :=
  (moduleCongruenceSubspaceIso K).symm.map_inf U V

/-- Math Workspace anchor: h-80235264efa43156 subspace_congruence_sum. -/
theorem subspace_congruence_sum {M : Type v} [AddCommGroup M] [Module K M]
    (U V : Submodule K M) :
    subspaceCongruence K (U ⊔ V) = subspaceCongruence K U ⊔ subspaceCongruence K V :=
  (moduleCongruenceSubspaceIso K).symm.map_sup U V

/-- Math Workspace anchor: h-80235264efa43156 subspace_congruence_zero. -/
theorem subspace_congruence_zero {M : Type v} [AddCommGroup M] [Module K M] :
    subspaceCongruence K (⊥ : Submodule K M) = ⊥ :=
  (moduleCongruenceSubspaceIso K).symm.map_bot

/-- Math Workspace anchor: h-80235264efa43156 subspace_congruence_whole. -/
theorem subspace_congruence_whole {M : Type v} [AddCommGroup M] [Module K M] :
    subspaceCongruence K (⊤ : Submodule K M) = ⊤ :=
  (moduleCongruenceSubspaceIso K).symm.map_top

/-- Math Workspace anchor: h-80235264efa43156 horizontalLine. -/
def horizontalLine : Submodule K (Plane K) := Submodule.span K {(1,0)}

/-- Math Workspace anchor: h-80235264efa43156 verticalLine. -/
def verticalLine : Submodule K (Plane K) := slopeLine K 0

/-- Math Workspace anchor: h-80235264efa43156 diagonalLine. -/
def diagonalLine : Submodule K (Plane K) := slopeLine K 1

/-- Math Workspace anchor: h-80235264efa43156 horizontal_line_iff. -/
theorem horizontal_line_iff (x : Plane K) : x ∈ horizontalLine K ↔ x.2=0 := by
  rw [horizontalLine,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    have hs := congrArg Prod.snd hr
    change r*0=x.2 at hs
    simpa using hs.symm
  · intro h
    refine ⟨x.1,Prod.ext ?_ ?_⟩
    · change x.1*1=x.1
      simp
    · change x.1*0=x.2
      simp [h]

/-- Math Workspace anchor: h-80235264efa43156 vertical_line_iff. -/
theorem vertical_line_iff (x : Plane K) : x ∈ verticalLine K ↔ x.1=0 := by
  rw [verticalLine,slope_line_iff,zero_mul]

/-- Math Workspace anchor: h-80235264efa43156 diagonal_line_iff. -/
theorem diagonal_line_iff (x : Plane K) : x ∈ diagonalLine K ↔ x.1=x.2 := by
  rw [diagonalLine,slope_line_iff,one_mul]

/-- Math Workspace anchor: h-80235264efa43156 vertical_diagonal_sum_whole. -/
theorem vertical_diagonal_sum_whole : verticalLine K ⊔ diagonalLine K = ⊤ := by
  apply le_antisymm le_top
  intro x _
  rw [Submodule.mem_sup]
  refine ⟨(0,x.2-x.1), (vertical_line_iff K _).2 rfl,
    (x.1,x.1),(diagonal_line_iff K _).2 rfl, Prod.ext ?_ ?_⟩
  · change 0+x.1=x.1
    simp
  · change x.2-x.1+x.1=x.2
    simp

/-- Math Workspace anchor: h-80235264efa43156 horizontal_vertical_intersection_zero. -/
theorem horizontal_vertical_intersection_zero : horizontalLine K ⊓ verticalLine K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x h
  have h2 := (horizontal_line_iff K x).1 h.1
  have h1 := (vertical_line_iff K x).1 h.2
  exact (Submodule.mem_bot K).2 (Prod.ext h1 h2)

/-- Math Workspace anchor: h-80235264efa43156 horizontal_diagonal_intersection_zero. -/
theorem horizontal_diagonal_intersection_zero : horizontalLine K ⊓ diagonalLine K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x h
  have h2 := (horizontal_line_iff K x).1 h.1
  have h1 := (diagonal_line_iff K x).1 h.2
  exact (Submodule.mem_bot K).2 (Prod.ext (h1.trans h2) h2)

/-- Math Workspace anchor: h-80235264efa43156 horizontal_line_nonzero. -/
theorem horizontal_line_nonzero : horizontalLine K ≠ ⊥ := by
  intro h
  have hx : ((1,0) : Plane K) ∈ horizontalLine K := (horizontal_line_iff K _).2 rfl
  rw [h,Submodule.mem_bot] at hx
  exact one_ne_zero (congrArg Prod.fst hx)

/-- Math Workspace anchor: h-80235264efa43156 plane_subspace_distributivity_left. -/
theorem plane_subspace_distributivity_left :
    horizontalLine K ⊓ (verticalLine K ⊔ diagonalLine K) = horizontalLine K := by
  rw [vertical_diagonal_sum_whole,inf_top_eq]

/-- Math Workspace anchor: h-80235264efa43156 plane_subspace_distributivity_right. -/
theorem plane_subspace_distributivity_right :
    (horizontalLine K ⊓ verticalLine K) ⊔ (horizontalLine K ⊓ diagonalLine K) = ⊥ := by
  rw [horizontal_vertical_intersection_zero,horizontal_diagonal_intersection_zero,sup_idem]

/-- Math Workspace anchor: h-80235264efa43156 plane_subspace_distributivity_fails. -/
theorem plane_subspace_distributivity_fails :
    horizontalLine K ⊓ (verticalLine K ⊔ diagonalLine K) ≠
      (horizontalLine K ⊓ verticalLine K) ⊔ (horizontalLine K ⊓ diagonalLine K) := by
  rw [plane_subspace_distributivity_left,plane_subspace_distributivity_right]
  exact horizontal_line_nonzero K

/-- Math Workspace anchor: h-80235264efa43156 plane_congruence_distributivity_fails. -/
theorem plane_congruence_distributivity_fails :
    let C := subspaceCongruence K (horizontalLine K)
    let D := subspaceCongruence K (verticalLine K)
    let E := subspaceCongruence K (diagonalLine K)
    C ⊓ (D ⊔ E) ≠ (C ⊓ D) ⊔ (C ⊓ E) := by
  dsimp
  rw [← subspace_congruence_sum,← subspace_congruence_intersection,
      ← subspace_congruence_intersection,← subspace_congruence_intersection,
      ← subspace_congruence_sum]
  intro h
  exact plane_subspace_distributivity_fails K ((moduleCongruenceSubspaceIso K).symm.injective h)

/-- Math Workspace anchor: h-80235264efa43156 binary_plane_modular_nondistributive. -/
theorem binary_plane_modular_nondistributive :
    IsModularLattice (AlgebraCongruence
      (interpretedFinitaryOperations (fieldModuleLanguage (ZMod 2)) (Plane (ZMod 2)))) ∧
      (let C := subspaceCongruence (ZMod 2) (horizontalLine (ZMod 2))
       let D := subspaceCongruence (ZMod 2) (verticalLine (ZMod 2))
       let E := subspaceCongruence (ZMod 2) (diagonalLine (ZMod 2))
       C ⊓ (D ⊔ E) ≠ (C ⊓ D) ⊔ (C ⊓ E)) :=
  ⟨field_module_congruence_modular_lattice (ZMod 2) _,plane_congruence_distributivity_fails (ZMod 2)⟩

end MathLibrary.UniversalAlgebra.PlaneModularCongruence
