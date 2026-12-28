import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.SixThreeChainHomology

abbrev A := ModuleCat ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev B := ModuleCat.of ℤ (ZMod 3)
abbrev E := ModuleCat.of ℤ (ZMod 2)
abbrev six := cyclicIntegerSequence 6
abbrev three := cyclicIntegerSequence 3
abbrev two := cyclicIntegerSequence 2

noncomputable def terms : ℕ → A
  | 0 => B
  | 1 => Z
  | 2 => Z
  | _+3 => 0

noncomputable def differential : ∀ n, terms (n+1) ⟶ terms n
  | 0 => three.g
  | 1 => six.f
  | _+2 => 0

/-- The literal arrows have composites zero. -/
theorem differential_square (n : ℕ) : differential (n+1) ≫ differential n = 0 := by
  rcases n with _|_|n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℤ at x
    change (((6:ℤ)*(x:ℤ) : ℤ) : ZMod 3) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨2*x, by ring⟩
  · simp [differential]
  · simp [differential]

noncomputable def chain : ChainComplex A ℕ := ChainComplex.of terms differential differential_square

theorem chain_d (n : ℕ) : chain.d (n+1) n = differential n :=
  ChainComplex.of_d _ _ _ n

theorem chain_d21 : chain.d 2 1 = six.f := chain_d 1

theorem chain_d10 : chain.d 1 0 = three.g := chain_d 0

theorem chain_zero_above (n : ℕ) : IsZero (chain.X (n+3)) := isZero_zero A

/-- The genuine degree-one cycles are identified with Z by multiplying by 3. -/
noncomputable def cycleCoordinate : chain.cycles 1 ≅ Z :=
  (chain.cyclesIsKernel 1 0 (ChainComplex.next_nat_succ 0)).conePointUniqueUpToIso
    (show IsLimit (KernelFork.ofι three.f (by
      rw [chain_d10]
      exact three.zero)) from by
        exact (cyclicIntegerSequence_shortExact (m := 3) (by decide)).fIsKernel)

theorem cycleCoordinate_comm : cycleCoordinate.hom ≫ three.f = chain.iCycles 1 := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

theorem cycleCoordinate_inverse : cycleCoordinate.inv ≫ chain.iCycles 1 = three.f := by
  rw [← cycleCoordinate_comm, Iso.inv_hom_id_assoc]

/-- In this cycle coordinate, the actual boundary out of degree 2 is
multiplication by 2, since the unnormalised boundary is multiplication by 6. -/
theorem boundaryCoordinate : chain.toCycles 2 1 ≫ cycleCoordinate.hom = two.f := by
  letI : Mono three.f := (cyclicIntegerSequence_shortExact (m := 3) (by decide)).mono_f
  apply (cancel_mono three.f).1
  rw [Category.assoc,cycleCoordinate_comm,chain.toCycles_i,chain_d21]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ℤ at x
  change (6:ℤ)*(x:ℤ) = 3*(2*(x:ℤ))
  ring

noncomputable def cycleQuotient : chain.cycles 1 ⟶ E := cycleCoordinate.hom ≫ two.g

theorem boundary_cycleQuotient : chain.toCycles 2 1 ≫ cycleQuotient = 0 := by
  rw [cycleQuotient,← Category.assoc,boundaryCoordinate,two.zero]

noncomputable def cycleQuotientRow : ShortComplex A :=
  ShortComplex.mk (chain.toCycles 2 1) cycleQuotient boundary_cycleQuotient

noncomputable def cycleQuotientRowIso : cycleQuotientRow ≅ two :=
  ShortComplex.isoMk (Iso.refl _) cycleCoordinate (Iso.refl _)
    (by simpa [cycleQuotientRow] using boundaryCoordinate.symm)
    (by simp [cycleQuotientRow,cycleQuotient])

theorem cycleQuotientExactEpi : cycleQuotientRow.Exact ∧ Epi cycleQuotientRow.g :=
  (ShortComplex.exact_and_epi_g_iff_of_iso cycleQuotientRowIso).2
    ⟨(cyclicIntegerSequence_shortExact (m := 2) (by decide)).exact,
      (cyclicIntegerSequence_shortExact (m := 2) (by decide)).epi_g⟩

/-- The real quotient of cycles by boundaries is Z/2. -/
noncomputable def H1 : chain.homology 1 ≅ E := by
  letI : Epi cycleQuotientRow.g := cycleQuotientExactEpi.2
  exact (chain.homologyIsCokernel (j := 1) (i := 2) (ChainComplex.prev ℕ 1)).coconePointUniqueUpToIso
    cycleQuotientExactEpi.1.gIsCokernel

theorem H1_coordinate : chain.homologyπ 1 ≫ H1.hom = cycleQuotient := by
  letI : Epi cycleQuotientRow.g := cycleQuotientExactEpi.2
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (chain.homologyIsCokernel (j := 1) (i := 2) (ChainComplex.prev ℕ 1))
    cycleQuotientExactEpi.1.gIsCokernel WalkingParallelPair.one

/-- The representative 3t is the actual cycle with normalized coordinate t. -/
noncomputable def representative (t : ℤ) : chain.cycles 1 := cycleCoordinate.inv t

theorem representative_actual (t : ℤ) : chain.iCycles 1 (representative t) = 3*t := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom t) cycleCoordinate_inverse
  exact h

/-- The homology class of the representative 3t is sent to t mod 2. -/
theorem H1_representative (t : ℤ) : H1.hom (chain.homologyπ 1 (representative t)) = (t : ZMod 2) := by
  have h := congrArg (fun f : chain.cycles 1 ⟶ E => f.hom (representative t)) H1_coordinate
  change H1.hom (chain.homologyπ 1 (representative t)) =
    two.g (cycleCoordinate.hom (representative t)) at h
  have h' : cycleCoordinate.hom (representative t) = t := by
    have hh := congrArg (fun f : Z ⟶ Z => f.hom t) cycleCoordinate.inv_hom_id
    exact hh
  rw [h,h']
  rfl

theorem H0_zero : IsZero (chain.homology 0) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' chain 1 0 0 (by simp) (by simp)]
  have hz : chain.d 0 0 = 0 := ChainComplex.of_d_ne _ _ _ (by decide)
  refine (ShortComplex.exact_iff_epi (S := chain.sc' 1 0 0) hz).2 ?_
  change Epi (chain.d 1 0)
  rw [chain_d10]
  exact (cyclicIntegerSequence_shortExact (m := 3) (by decide)).epi_g

theorem H2_zero : IsZero (chain.homology 2) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' chain 3 2 1 (by simp) (by simp)]
  have hz : chain.d 3 2 = 0 := chain_d 2
  refine (ShortComplex.exact_iff_mono (S := chain.sc' 3 2 1) hz).2 ?_
  change Mono (chain.d 2 1)
  rw [chain_d21]
  exact (cyclicIntegerSequence_shortExact (m := 6) (by decide)).mono_f

theorem H_other_zero (n : ℕ) (hn : n ≠ 1) : IsZero (chain.homology n) := by
  rcases n with _|_|_|n
  · exact H0_zero
  · exact (hn rfl).elim
  · exact H2_zero
  · exact (show chain.ExactAt (n+3) from
      (chain.sc (n+3)).exact_of_isZero_X₂ (chain_zero_above n)).isZero_homology

end MathLibrary.HomologicalAlgebra.SixThreeChainHomology
