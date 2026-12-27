import MathLibrary.Topology.PersistenceComparison.FilteredHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The chain complex and natural homology of a filtered boundary matrix

The chain group in each degree and threshold is the original filtered coordinate subspace.
The comparison with the concrete quotient is obtained from its kernel and cokernel
universal properties, and the inclusions preserve the same representatives.
-/

open CategoryTheory CategoryTheory.Limits Matrix

namespace MathLibrary.Topology.Persistence.BoundaryIntervals.FilteredBoundary

variable {F : Type*} [Field F] {n : ℕ} (C : FilteredBoundary F n)

noncomputable section

private abbrev chain_module (k t : ℕ) := ModuleCat.of F (C.chains k t)

private def matrix_differential (k t : ℕ) : C.chain_module (k + 1) t ⟶ C.chain_module k t :=
  ModuleCat.ofHom ((Submodule.inclusion (show C.cycles k t ≤ C.chains k t from inf_le_left)).comp
    (C.incoming k t))

private theorem matrix_differential_sq (t k : ℕ) :
    C.matrix_differential (k + 1) t ≫ C.matrix_differential k t = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.boundary *ᵥ (C.boundary *ᵥ x.val) = 0
  rw [Matrix.mulVec_mulVec, C.square_zero, Matrix.zero_mulVec]

/-- The actual nonnegative-degree chain complex at the given threshold. -/
def matrix_chain_complex (t : ℕ) : ChainComplex (ModuleCat F) ℕ :=
  ChainComplex.of (fun k => C.chain_module k t) (fun k => C.matrix_differential k t)
    (C.matrix_differential_sq t)

private theorem matrix_chain_complex_d (k t : ℕ) :
    (C.matrix_chain_complex t).d (k + 1) k = C.matrix_differential k t :=
  ChainComplex.of_d _ _ _ _

/-- In the original coordinates the differential is multiplication by the given boundary. -/
@[simp] theorem matrix_chain_complex_d_val (k t : ℕ) (x : C.chains (k + 1) t) :
    ((C.matrix_chain_complex t).d (k + 1) k x).val = C.boundary *ᵥ x.val := by
  rw [C.matrix_chain_complex_d]
  rfl

private theorem chains_mono_of_threshold (k : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    C.chains k r ≤ C.chains k s := by
  rintro x ⟨hdegree, hgrade⟩
  exact ⟨hdegree, fun i h => hgrade i (hrs.trans_lt h)⟩

/-- Threshold inclusion is the identity on the original coordinate vectors. -/
def matrix_chain_transition (r s : ℕ) (hrs : r ≤ s) :
    C.matrix_chain_complex r ⟶ C.matrix_chain_complex s :=
  ChainComplex.ofHom _ _ _ _ _ _
    (fun k => ModuleCat.ofHom (Submodule.inclusion (C.chains_mono_of_threshold k hrs)))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl)

@[simp] theorem matrix_chain_transition_f_val (r s : ℕ) (hrs : r ≤ s) (k : ℕ)
    (x : C.chains k r) : ((C.matrix_chain_transition r s hrs).f k x).val = x.val := rfl

@[simp] theorem matrix_chain_transition_id (t : ℕ) :
    C.matrix_chain_transition t t le_rfl = 𝟙 (C.matrix_chain_complex t) := by
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

theorem matrix_chain_transition_comp (r s t : ℕ) (hrs : r ≤ s) (hst : s ≤ t) :
    C.matrix_chain_transition r s hrs ≫ C.matrix_chain_transition s t hst =
      C.matrix_chain_transition r t (hrs.trans hst) := by
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

/-- The diagram of the actual chain complexes and their threshold inclusions. -/
def matrix_chain_diagram : ℕ ⥤ ChainComplex (ModuleCat F) ℕ where
  obj := C.matrix_chain_complex
  map f := C.matrix_chain_transition _ _ (leOfHom f)
  map_id _ := C.matrix_chain_transition_id _
  map_comp f g := (C.matrix_chain_transition_comp _ _ _ (leOfHom f) (leOfHom g)).symm

private theorem boundary_zero_in_degree_zero (t : ℕ) (x : C.chains 0 t) :
    C.boundary *ᵥ x.val = 0 := by
  funext i
  change ∑ j, C.boundary i j * x.val j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : C.boundary i j = 0
  · rw [hj, zero_mul]
  · have hdegree : C.degree j ≠ 0 := by
      rw [C.boundary_degree i j hj]
      exact Nat.succ_ne_zero _
    rw [x.property.1 j hdegree, mul_zero]

private theorem previous_index (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)

private theorem next_index (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero =>
    apply (ComplexShape.down ℕ).next_eq_self'
    intro j hj
    change j + 1 = 0 at hj
    omega
  | succ i =>
    exact (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)

private abbrev matrix_short (k t : ℕ) : ShortComplex (ModuleCat F) :=
  (C.matrix_chain_complex t).sc' (k + 1) k (k - 1)

private theorem matrix_short_g_eq_zero_iff (k t : ℕ) (x : C.chains k t) :
    (C.matrix_short k t).g x = 0 ↔ C.boundary *ᵥ x.val = 0 := by
  cases k with
  | zero =>
    have hg : (C.matrix_short 0 t).g = 0 :=
      (C.matrix_chain_complex t).shape 0 0 (by
        change ¬(0 : ℕ) + 1 = 0
        decide)
    rw [hg]
    exact ⟨fun _ => C.boundary_zero_in_degree_zero t x, fun _ => rfl⟩
  | succ i =>
    change (C.matrix_chain_complex t).d (i + 1) i x = 0 ↔ C.boundary *ᵥ x.val = 0
    rw [C.matrix_chain_complex_d]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private def matrix_cycle_inclusion (k t : ℕ) :
    ModuleCat.of F (C.cycles k t) ⟶ (C.matrix_short k t).X₂ :=
  ModuleCat.ofHom (Submodule.inclusion (show C.cycles k t ≤ C.chains k t from inf_le_left))

private theorem matrix_cycle_inclusion_injective (k t : ℕ) :
    Function.Injective (C.matrix_cycle_inclusion k t).hom := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : C.chains k t => z.val) h

private theorem matrix_cycle_exact (k t : ℕ) :
    Function.Exact (C.matrix_cycle_inclusion k t).hom (C.matrix_short k t).g.hom := by
  intro x
  constructor
  · intro h
    exact ⟨⟨x.val, x.property, (C.matrix_short_g_eq_zero_iff k t x).mp h⟩, Subtype.ext rfl⟩
  · rintro ⟨z, rfl⟩
    exact (C.matrix_short_g_eq_zero_iff k t ((C.matrix_cycle_inclusion k t).hom z)).mpr
      z.property.2

private theorem matrix_cycle_condition (k t : ℕ) :
    C.matrix_cycle_inclusion k t ≫ (C.matrix_short k t).g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (C.matrix_cycle_exact k t).apply_apply_eq_zero z

private def matrix_cycle_kernel (k t : ℕ) :
    IsLimit (KernelFork.ofι (C.matrix_cycle_inclusion k t) (C.matrix_cycle_condition k t)) :=
  ModuleCat.isLimitKernelFork _ _ (C.matrix_cycle_exact k t) (C.matrix_cycle_inclusion_injective k t)

private abbrev matrix_incoming (k t : ℕ) :
    (C.matrix_short k t).X₁ ⟶ ModuleCat.of F (C.cycles k t) :=
  ModuleCat.ofHom (C.incoming k t)

private theorem matrix_incoming_i (k t : ℕ) :
    C.matrix_incoming k t ≫ C.matrix_cycle_inclusion k t = (C.matrix_short k t).f := by
  change _ = (C.matrix_chain_complex t).d (k + 1) k
  rw [C.matrix_chain_complex_d]
  rfl

private theorem matrix_kernel_lift (k t : ℕ) :
    (C.matrix_cycle_kernel k t).lift (KernelFork.ofι _ (C.matrix_short k t).zero) =
      C.matrix_incoming k t := by
  letI : Mono (C.matrix_cycle_inclusion k t) :=
    (ModuleCat.mono_iff_injective _).mpr (C.matrix_cycle_inclusion_injective k t)
  apply (cancel_mono (C.matrix_cycle_inclusion k t)).mp
  exact ((C.matrix_cycle_kernel k t).fac _ WalkingParallelPair.zero).trans
    (C.matrix_incoming_i k t).symm

private def matrix_cokernel_of_eq (k t : ℕ)
    (f : (C.matrix_short k t).X₁ ⟶ ModuleCat.of F (C.cycles k t))
    (hf : f = C.matrix_incoming k t)
    (w : f ≫ ModuleCat.ofHom (C.incoming k t).range.mkQ = 0) :
    IsColimit (CokernelCofork.ofπ (ModuleCat.ofHom (C.incoming k t).range.mkQ) w) := by
  subst f
  exact ModuleCat.cokernelIsColimit (C.matrix_incoming k t)

private def matrix_left_homology_data (k t : ℕ) : (C.matrix_short k t).LeftHomologyData where
  K := ModuleCat.of F (C.cycles k t)
  H := ModuleCat.of F (C.Homology k t)
  i := C.matrix_cycle_inclusion k t
  π := ModuleCat.ofHom (C.incoming k t).range.mkQ
  wi := C.matrix_cycle_condition k t
  hi := C.matrix_cycle_kernel k t
  wπ := by
    rw [C.matrix_kernel_lift k t]
    exact CokernelCofork.condition (ModuleCat.cokernelCocone (C.matrix_incoming k t))
  hπ := C.matrix_cokernel_of_eq k t _ (C.matrix_kernel_lift k t) _

/-- The homology of the actual chain complex is the published concrete kernel/image quotient. -/
def matrix_homology_iso (k t : ℕ) :
    (C.matrix_chain_complex t).homology k ≅ ModuleCat.of F (C.Homology k t) :=
  (C.matrix_chain_complex t).homologyIsoSc' (k + 1) k (k - 1) (previous_index k) (next_index k) ≪≫
    (C.matrix_left_homology_data k t).homologyIso

private theorem matrix_left_homology_f' (k t : ℕ) :
    (C.matrix_left_homology_data k t).f' = C.matrix_incoming k t :=
  C.matrix_kernel_lift k t

private abbrev matrix_short_transition (k r s : ℕ) (hrs : r ≤ s) :
    C.matrix_short k r ⟶ C.matrix_short k s :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat F) (ComplexShape.down ℕ)
    (k + 1) k (k - 1)).map (C.matrix_chain_transition r s hrs)

private def matrix_left_homology_transition (k r s : ℕ) (hrs : r ≤ s) :
    ShortComplex.LeftHomologyMapData (C.matrix_short_transition k r s hrs)
      (C.matrix_left_homology_data k r) (C.matrix_left_homology_data k s) where
  φK := ModuleCat.ofHom (C.cycleTransition k r s hrs)
  φH := ModuleCat.ofHom (C.homologyTransition k r s hrs)
  commi := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext rfl
  commf' := by
    rw [C.matrix_left_homology_f', C.matrix_left_homology_f']
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact C.homologyTransition_mk k r s hrs z

private theorem matrix_sc_homology_natural (k r s : ℕ) (hrs : r ≤ s) :
    HomologicalComplex.homologyMap (C.matrix_chain_transition r s hrs) k ≫
      ((C.matrix_chain_complex s).homologyIsoSc' (k + 1) k (k - 1)
        (previous_index k) (next_index k)).hom =
    ((C.matrix_chain_complex r).homologyIsoSc' (k + 1) k (k - 1)
      (previous_index k) (next_index k)).hom ≫
        ShortComplex.homologyMap (C.matrix_short_transition k r s hrs) := by
  have h := (HomologicalComplex.natIsoSc' (ModuleCat F) (ComplexShape.down ℕ)
    (k + 1) k (k - 1) (previous_index k) (next_index k)).hom.naturality
      (C.matrix_chain_transition r s hrs)
  simpa only [ShortComplex.homologyMap_comp] using congrArg (fun f => ShortComplex.homologyMap f) h

/-- The quotient identification intertwines the actual Mathlib homology map of a threshold
inclusion and the published map of cycle quotients. -/
theorem matrix_homology_iso_natural (k r s : ℕ) (hrs : r ≤ s) :
    HomologicalComplex.homologyMap (C.matrix_chain_transition r s hrs) k ≫ (C.matrix_homology_iso k s).hom =
      (C.matrix_homology_iso k r).hom ≫ ModuleCat.ofHom (C.homologyTransition k r s hrs) := by
  simp only [matrix_homology_iso, Iso.trans_hom]
  rw [← Category.assoc, C.matrix_sc_homology_natural, Category.assoc]
  have h : ShortComplex.homologyMap (C.matrix_short_transition k r s hrs) ≫
      (C.matrix_left_homology_data k s).homologyIso.hom =
        (C.matrix_left_homology_data k r).homologyIso.hom ≫
          ModuleCat.ofHom (C.homologyTransition k r s hrs) :=
    (C.matrix_left_homology_transition k r s hrs).homologyMap_comm
  simpa only [Category.assoc] using congrArg (fun p =>
    ((C.matrix_chain_complex r).homologyIsoSc' (k + 1) k (k - 1)
      (previous_index k) (next_index k)).hom ≫ p) h

/-- The diagram of the original concrete homology quotients. -/
def concrete_homology_diagram (k : ℕ) : ℕ ⥤ ModuleCat F where
  obj t := ModuleCat.of F (C.Homology k t)
  map f := ModuleCat.ofHom (C.homologyTransition k _ _ (leOfHom f))
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x (fun z => ?_)
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x (fun z => ?_)
    rfl

/-- The Mathlib homology functor of the matrix chain diagram is naturally isomorphic
to the diagram of the concrete filtered quotients.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
def matrix_homology_diagram_iso (k : ℕ) :
    C.matrix_chain_diagram ⋙
      HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k ≅
      C.concrete_homology_diagram k :=
  NatIso.ofComponents (fun t => C.matrix_homology_iso k t)
    (fun f => C.matrix_homology_iso_natural k _ _ (leOfHom f))

end

end MathLibrary.Topology.Persistence.BoundaryIntervals.FilteredBoundary
