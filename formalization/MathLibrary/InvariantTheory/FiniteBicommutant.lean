import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.InvariantTheory

open Module

private abbrev HilbertCopies (ι E : Type*) := PiLp 2 (fun _ : ι => E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def diagonal_end (ι : Type*) (a : Module.End ℂ E) :
    Module.End ℂ (HilbertCopies ι E) :=
  LinearMap.withLpMap 2 (LinearMap.piMap (fun _ : ι => a))

private theorem diagonal_end_apply {ι : Type*} (a : Module.End ℂ E)
    (x : HilbertCopies ι E) (i : ι) : diagonal_end ι a x i = a (x i) := rfl

private theorem diagonal_end_single {ι : Type*} [DecidableEq ι]
    (a : Module.End ℂ E) (i : ι) (v : E) :
    diagonal_end ι a (PiLp.single 2 i v) = PiLp.single 2 i (a v) := by
  ext j
  exact LinearMap.apply_single (fun _ : ι => a) i j v

private theorem diagonal_end_adjoint {ι : Type*} [Fintype ι] [FiniteDimensional ℂ E]
    (a : Module.End ℂ E) : (diagonal_end ι a).adjoint = diagonal_end ι a.adjoint := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, diagonal_end_apply, LinearMap.adjoint_inner_left]

private noncomputable def operator_block {ι : Type*} [DecidableEq ι]
    (Q : Module.End ℂ (HilbertCopies ι E)) (i j : ι) : Module.End ℂ E :=
  (PiLp.projₗ 2 (fun _ : ι => E) i).comp (Q.comp
    ((WithLp.linearEquiv 2 ℂ (ι → E)).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ => E) j)))

private theorem operator_block_apply {ι : Type*} [DecidableEq ι]
    (Q : Module.End ℂ (HilbertCopies ι E)) (i j : ι) (v : E) :
    operator_block Q i j v = Q (PiLp.single 2 j v) i := rfl

private theorem diagonal_commutes_of_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Module.End ℂ E) (Q : Module.End ℂ (HilbertCopies ι E))
    (h : ∀ i j, Commute a (operator_block Q i j)) : Commute (diagonal_end ι a) Q := by
  have onSingle (j : ι) (v : E) :
      diagonal_end ι a (Q (PiLp.single 2 j v)) = Q (diagonal_end ι a (PiLp.single 2 j v)) := by
    ext i
    rw [diagonal_end_apply, diagonal_end_single]
    exact LinearMap.congr_fun (h i j).eq v
  have sumSingle (x : HilbertCopies ι E) : (∑ i, PiLp.single 2 i (x i)) = x := by
    let e := WithLp.linearEquiv 2 ℂ (ι → E)
    apply e.injective
    rw [map_sum]
    exact LinearMap.sum_single_apply (fun _ : ι => E) (fun i => x i)
  show diagonal_end ι a * Q = Q * diagonal_end ι a
  apply LinearMap.ext
  intro x
  change diagonal_end ι a (Q x) = Q (diagonal_end ι a x)
  rw [← sumSingle x]
  simp only [map_sum, onSingle]

private theorem commute_orthogonal_projection [FiniteDimensional ℂ E]
    (L : Submodule ℂ E) (a : Module.End ℂ E)
    (ha : ∀ x ∈ L, a x ∈ L) (hadj : ∀ x ∈ L, a.adjoint x ∈ L) :
    Commute a L.starProjection.toLinearMap := by
  have hPerp (x : E) (hx : x ∈ Lᗮ) : a x ∈ Lᗮ := by
    intro y hy
    rw [← LinearMap.adjoint_inner_left a x y]
    exact hx _ (hadj y hy)
  show a * L.starProjection.toLinearMap = L.starProjection.toLinearMap * a
  ext x
  change a (L.starProjection x) = L.starProjection (a x)
  symm
  apply L.eq_starProjection_of_mem_orthogonal (ha _ (L.starProjection_apply_mem x))
  rw [← map_sub]
  exact hPerp _ (L.sub_starProjection_mem_orthogonal x)

/-- Math Workspace anchor: h-a1402abcb7b78a78

A unital adjoint-closed algebra on a finite-dimensional complex inner product space
equals its double commutant in the algebra of all linear endomorphisms. -/
theorem finite_dimensional_star_bicommutant [FiniteDimensional ℂ E]
    (A : StarSubalgebra ℂ (Module.End ℂ E)) :
    (A : Set (Module.End ℂ E)).centralizer.centralizer = A := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro r hr
  classical
  let ι := Fin (finrank ℂ E)
  let b : Basis ι ℂ E := Module.finBasis ℂ E
  let W := HilbertCopies ι E
  -- Evaluate one algebra element on all basis vectors at once.
  let orbitMap : A →ₗ[ℂ] W :=
    { toFun a := WithLp.toLp 2 (fun i => (a : Module.End ℂ E) (b i))
      map_add' a c := by ext i; rfl
      map_smul' t a := by ext i; rfl }
  let L := orbitMap.range
  let Q : Module.End ℂ W := L.starProjection.toLinearMap
  have invariant (a : Module.End ℂ E) (ha : a ∈ A) (w : W) (hw : w ∈ L) :
      diagonal_end ι a w ∈ L := by
    obtain ⟨s, rfl⟩ := hw
    exact ⟨⟨a * (s : Module.End ℂ E), A.mul_mem ha s.property⟩, by ext i; rfl⟩
  have commuteQ (a : Module.End ℂ E) (ha : a ∈ A) : Commute (diagonal_end ι a) Q := by
    apply commute_orthogonal_projection L _ (invariant a ha)
    rw [diagonal_end_adjoint]
    exact invariant _ (show a.adjoint ∈ A from star_mem ha)
  -- Commuting with the diagonal action makes every projection block a commutant element.
  have blocks (i j : ι) : operator_block Q i j ∈ (A : Set (Module.End ℂ E)).centralizer := by
    intro a ha
    ext v
    have h := congrArg (fun w : W => w i)
      (LinearMap.congr_fun (commuteQ a ha).eq (PiLp.single 2 j v))
    simpa only [Module.End.mul_apply, diagonal_end_apply, diagonal_end_single,
      operator_block_apply] using h
  have hrQ : Commute (diagonal_end ι r) Q :=
    diagonal_commutes_of_blocks r Q (fun i j => (hr _ (blocks i j)).symm)
  let x : W := WithLp.toLp 2 b
  have hx : x ∈ L := ⟨1, rfl⟩
  have hFix : Q x = x := (L.starProjection_eq_self_iff).mpr hx
  have hRfix : Q (diagonal_end ι r x) = diagonal_end ι r x := by
    have h := LinearMap.congr_fun hrQ.eq x
    change diagonal_end ι r (Q x) = Q (diagonal_end ι r x) at h
    rw [hFix] at h
    exact h.symm
  have hMem : diagonal_end ι r x ∈ L := (L.starProjection_eq_self_iff).mp hRfix
  obtain ⟨a, ha⟩ := hMem
  have hEq : (a : Module.End ℂ E) = r := b.ext fun i => congrArg (fun w : W => w i) ha
  exact hEq ▸ a.property

end MathLibrary.InvariantTheory
