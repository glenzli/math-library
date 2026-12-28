import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace MathLibrary.HomologicalAlgebra.IntegerFourSixSnake

def intMul (n : ℕ) : ℤ →ₗ[ℤ] ℤ := (n : ℤ) • LinearMap.id

def reduction (n : ℕ) : ℤ →ₗ[ℤ] ZMod n :=
  (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap

def modMul (m n : ℕ) : ZMod n →ₗ[ℤ] ZMod n :=
  (m : ℤ) • LinearMap.id

def reduce62 : ZMod 6 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap

def reduce42 : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

theorem integerExact {n : ℕ} (hn : n ≠ 0) : Function.Exact (intMul n) (reduction n) := by
  have h := (cyclicIntegerSequence_shortExact hn).exact
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
  exact h

theorem intMul6_injective : Function.Injective (intMul 6) := by
  intro x y h
  change 6 * x = 6 * y at h
  omega

theorem reduction6_surjective : Function.Surjective (reduction 6) :=
  ZMod.intCast_surjective

theorem reduction4_surjective : Function.Surjective (reduction 4) :=
  ZMod.intCast_surjective

/-- The two actual squares of the multiplication-four map between the two multiplication-six rows. -/
theorem leftSquare : (intMul 6).comp (intMul 4) = (intMul 4).comp (intMul 6) := by
  apply LinearMap.ext
  intro x
  change 6 * (4 * x) = 4 * (6 * x)
  ring

theorem rightSquare :
    (reduction 6).comp (intMul 4) = (modMul 4 6).comp (reduction 6) := by
  apply LinearMap.ext
  intro x
  change ((4 * x : ℤ) : ZMod 6) = (4 : ℤ) • (x : ZMod 6)
  rw [Int.cast_mul, zsmul_eq_mul]

/-- The right kernel is the literal linear kernel, not an artificial two-element space. -/
abbrev Kw := LinearMap.ker (modMul 4 6)

theorem kernelClasses (x : ZMod 6) : x ∈ Kw ↔ x = 0 ∨ x = 3 := by
  change (4 : ℤ) • x = 0 ↔ x = 0 ∨ x = 3
  decide +revert

noncomputable def KwIso : Kw ≃ₗ[ℤ] ZMod 2 :=
  (zmod_multiplication_kernel_gcd 4 6 (by decide)).symm.toIntLinearEquiv

def three : Kw := ⟨3, (kernelClasses 3).2 (Or.inr rfl)⟩

theorem kernel_cases (x : Kw) : x = 0 ∨ x = three := by
  rcases (kernelClasses x.val).1 x.property with h | h
  · left
    exact Subtype.ext h
  · right
    exact Subtype.ext h

theorem actualKernel :
    Function.Exact Kw.subtype (modMul 4 6) := by
  intro y
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩, fun ⟨z,h⟩ => h ▸ z.property⟩

theorem rangeEvenClass (x : ZMod 6) :
    x ∈ LinearMap.range (modMul 4 6) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  change (∃ y : ZMod 6, (4 : ℤ) • y = x) ↔ x = 0 ∨ x = 2 ∨ x = 4
  decide +revert

/-- The right vertical cokernel is reduction to Z/2. -/
theorem rightCokernelExact : Function.Exact (modMul 4 6) reduce62 := by
  intro x
  change (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) x = 0 ↔
    ∃ y : ZMod 6, (4 : ℤ) • y = x
  decide +revert

theorem reduce62_surjective : Function.Surjective reduce62 :=
  ZMod.castHom_surjective (by decide : 2 ∣ 6)

def rightColumn : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (modMul 4 6)) (ModuleCat.ofHom reduce62)
    (by ext x; exact (rightCokernelExact _).2 ⟨x,rfl⟩)

theorem rightColumn_exact : rightColumn.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact rightCokernelExact

/-- The connecting map is Mathlib's actual module snake map for the verified diagram. -/
noncomputable def delta : Kw →ₗ[ℤ] ZMod 4 :=
  SnakeLemma.δ' (intMul 4) (intMul 4) (modMul 4 6)
    (intMul 6) (reduction 6) (integerExact (by decide))
    (intMul 6) (reduction 6) (integerExact (by decide))
    leftSquare rightSquare Kw.subtype actualKernel (reduction 4)
    (integerExact (by decide)) reduction6_surjective intMul6_injective

/-- Every lift computes the actual connecting morphism. This is the snake representative formula. -/
theorem delta_of_lift (x : Kw) (y z : ℤ) (hy : reduction 6 y = x.val)
    (hz : intMul 6 z = intMul 4 y) : delta x = reduction 4 z :=
  SnakeLemma.δ'_eq (intMul 4) (intMul 4) (modMul 4 6)
    (intMul 6) (reduction 6) (integerExact (by decide))
    (intMul 6) (reduction 6) (integerExact (by decide)) leftSquare rightSquare
    Kw.subtype actualKernel (reduction 4) (integerExact (by decide))
    reduction6_surjective intMul6_injective x y hy z hz

/-- Lifting the residue 3 to 3, its image 12 is six times 2, so the connecting value is 2 mod 4. -/
theorem delta_three : delta three = 2 := by
  exact delta_of_lift three 3 2 (by decide) (by decide)

theorem delta_zero : delta 0 = 0 := delta.map_zero

theorem delta_injective : Function.Injective delta := by
  intro x y h
  rcases kernel_cases x with rfl | rfl <;> rcases kernel_cases y with rfl | rfl
  · rfl
  · rw [delta_zero,delta_three] at h
    exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) h)
  · rw [delta_zero,delta_three] at h
    exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) h)
  · rfl

/-- The two maps on the cokernels are the induced multiplication by six and reduction. -/
def iQ : ZMod 4 →ₗ[ℤ] ZMod 4 := modMul 6 4
def pQ : ZMod 4 →ₗ[ℤ] ZMod 2 := reduce42

theorem iQ_on_representatives : iQ.comp (reduction 4) =
    (reduction 4).comp (intMul 6) := by
  apply LinearMap.ext
  intro x
  change (6 : ℤ) • (x : ZMod 4) = ((6 * x : ℤ) : ZMod 4)
  rw [Int.cast_mul, zsmul_eq_mul]

theorem pQ_on_representatives : pQ.comp (reduction 4) = reduce62.comp (reduction 6) := by
  apply LinearMap.ext
  intro x
  change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x : ZMod 4) =
    (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) (x : ZMod 6)
  simp

theorem iQ_unique (f : ZMod 4 →ₗ[ℤ] ZMod 4)
    (h : f.comp (reduction 4) = (reduction 4).comp (intMul 6)) : f = iQ := by
  ext x
  obtain ⟨y,rfl⟩ := reduction4_surjective x
  exact DFunLike.congr_fun (h.trans iQ_on_representatives.symm) y

theorem pQ_unique (f : ZMod 4 →ₗ[ℤ] ZMod 2)
    (h : f.comp (reduction 4) = reduce62.comp (reduction 6)) : f = pQ := by
  ext x
  obtain ⟨y,rfl⟩ := reduction4_surjective x
  exact DFunLike.congr_fun (h.trans pQ_on_representatives.symm) y

theorem iQ_twice (x : ZMod 4) : iQ x = (2 : ZMod 4) * x := by
  change (6 : ℤ) • x = (2 : ZMod 4) * x
  decide +revert

theorem delta_range (x : ZMod 4) : x ∈ LinearMap.range delta ↔ x = 0 ∨ x = 2 := by
  constructor
  · rintro ⟨y,rfl⟩
    rcases kernel_cases y with rfl | rfl
    · exact Or.inl delta_zero
    · exact Or.inr delta_three
  · rintro (rfl | rfl)
    · exact ⟨0,delta_zero⟩
    · exact ⟨three,delta_three⟩

theorem iQ_ker (x : ZMod 4) : iQ x = 0 ↔ x = 0 ∨ x = 2 := by
  rw [iQ_twice]
  decide +revert

theorem exact_delta_iQ : Function.Exact delta iQ := by
  intro x
  exact (iQ_ker x).trans (delta_range x).symm

theorem exact_iQ_pQ : Function.Exact iQ pQ := by
  intro x
  change reduce42 x = 0 ↔ ∃ y : ZMod 4, (6 : ℤ) • y = x
  decide +revert

theorem pQ_surjective : Function.Surjective pQ :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

section Categorical

abbrev row := cyclicIntegerSequence 6

/-- The categorical morphism of the exact rows, with the actual prescribed vertical maps. -/
def vertical : row ⟶ row where
  τ₁ := ModuleCat.ofHom (intMul 4)
  τ₂ := ModuleCat.ofHom (intMul 4)
  τ₃ := ModuleCat.ofHom (modMul 4 6)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact leftSquare
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact rightSquare

/-- The canonical categorical snake diagram, with genuine kernel and cokernel short complexes. -/
noncomputable def catSnake : ShortComplex.SnakeInput (ModuleCat ℤ) where
  L₀ := kernel vertical
  L₁ := row
  L₂ := row
  L₃ := cokernel vertical
  v₀₁ := kernel.ι vertical
  v₁₂ := vertical
  v₂₃ := cokernel.π vertical
  w₀₂ := kernel.condition vertical
  w₁₃ := cokernel.condition vertical
  h₀ := kernelIsKernel vertical
  h₃ := cokernelIsCokernel vertical
  L₁_exact := (cyclicIntegerSequence_shortExact (m := 6) (by decide)).exact
  L₂_exact := (cyclicIntegerSequence_shortExact (m := 6) (by decide)).exact
  epi_L₁_g := (cyclicIntegerSequence_shortExact (m := 6) (by decide)).epi_g
  mono_L₂_f := (cyclicIntegerSequence_shortExact (m := 6) (by decide)).mono_f

theorem intMul4_injective : Function.Injective (intMul 4) := by
  intro x y h
  change 4 * x = 4 * y at h
  omega

theorem catKuZero : IsZero catSnake.L₀.X₁ := by
  letI : Mono catSnake.v₁₂.τ₁ := by
    rw [ModuleCat.mono_iff_injective]
    exact intMul4_injective
  let e : catSnake.L₀.X₁ ≅ kernel catSnake.v₁₂.τ₁ :=
    catSnake.h₀τ₁.conePointUniqueUpToIso (limit.isLimit _)
  exact (isZero_kernel_of_mono catSnake.v₁₂.τ₁).of_iso e

theorem catKvZero : IsZero catSnake.L₀.X₂ := by
  letI : Mono catSnake.v₁₂.τ₂ := by
    rw [ModuleCat.mono_iff_injective]
    exact intMul4_injective
  let e : catSnake.L₀.X₂ ≅ kernel catSnake.v₁₂.τ₂ :=
    catSnake.h₀τ₂.conePointUniqueUpToIso (limit.isLimit _)
  exact (isZero_kernel_of_mono catSnake.v₁₂.τ₂).of_iso e

/-- Coordinate equivalences from the actual categorical kernel and cokernels. -/
noncomputable def catKw : catSnake.L₀.X₃ ≅ ModuleCat.of ℤ Kw :=
  catSnake.h₀τ₃.conePointUniqueUpToIso (kernelIsKernel _) ≪≫ ModuleCat.kernelIsoKer _

theorem catKw_fac : catKw.hom ≫ ModuleCat.ofHom Kw.subtype = catSnake.v₀₁.τ₃ := by
  have h : (ModuleCat.kernelIsoKer catSnake.v₁₂.τ₃).hom ≫ ModuleCat.ofHom Kw.subtype =
      kernel.ι catSnake.v₁₂.τ₃ :=
    ModuleCat.kernelIsoKer_hom_ker_subtype catSnake.v₁₂.τ₃
  unfold catKw
  rw [Iso.trans_hom, assoc]
  let e := catSnake.h₀τ₃.conePointUniqueUpToIso (kernelIsKernel catSnake.v₁₂.τ₃)
  calc
    _ = e.hom ≫ kernel.ι catSnake.v₁₂.τ₃ :=
      congrArg (fun f : kernel catSnake.v₁₂.τ₃ ⟶ ModuleCat.of ℤ (ZMod 6) => e.hom ≫ f) h
    _ = _ := IsLimit.conePointUniqueUpToIso_hom_comp catSnake.h₀τ₃ (kernelIsKernel _)
      WalkingParallelPair.zero

noncomputable def catQu : catSnake.L₃.X₁ ≅ ModuleCat.of ℤ (ZMod 4) := by
  let S := cyclicIntegerSequence 4
  let hS := cyclicIntegerSequence_shortExact (m := 4) (by decide)
  letI : Epi S.g := hS.epi_g
  exact catSnake.h₃τ₁.coconePointUniqueUpToIso hS.exact.gIsCokernel

noncomputable def catQv : catSnake.L₃.X₂ ≅ ModuleCat.of ℤ (ZMod 4) := by
  let S := cyclicIntegerSequence 4
  let hS := cyclicIntegerSequence_shortExact (m := 4) (by decide)
  letI : Epi S.g := hS.epi_g
  exact catSnake.h₃τ₂.coconePointUniqueUpToIso hS.exact.gIsCokernel

noncomputable def catQw : catSnake.L₃.X₃ ≅ ModuleCat.of ℤ (ZMod 2) := by
  letI : Epi rightColumn.g := by
    rw [ModuleCat.epi_iff_surjective]
    exact reduce62_surjective
  exact catSnake.h₃τ₃.coconePointUniqueUpToIso rightColumn_exact.gIsCokernel

theorem catQu_fac :
    catSnake.v₂₃.τ₁ ≫ catQu.hom = ModuleCat.ofHom (reduction 4) := by
  let S := cyclicIntegerSequence 4
  let hS := cyclicIntegerSequence_shortExact (m := 4) (by decide)
  letI : Epi S.g := hS.epi_g
  exact IsColimit.comp_coconePointUniqueUpToIso_hom catSnake.h₃τ₁ hS.exact.gIsCokernel
    WalkingParallelPair.one

theorem catQv_fac :
    catSnake.v₂₃.τ₂ ≫ catQv.hom = ModuleCat.ofHom (reduction 4) := by
  let S := cyclicIntegerSequence 4
  let hS := cyclicIntegerSequence_shortExact (m := 4) (by decide)
  letI : Epi S.g := hS.epi_g
  exact IsColimit.comp_coconePointUniqueUpToIso_hom catSnake.h₃τ₂ hS.exact.gIsCokernel
    WalkingParallelPair.one

theorem catQw_fac :
    catSnake.v₂₃.τ₃ ≫ catQw.hom = ModuleCat.ofHom reduce62 := by
  letI : Epi rightColumn.g := by
    rw [ModuleCat.epi_iff_surjective]
    exact reduce62_surjective
  exact IsColimit.comp_coconePointUniqueUpToIso_hom catSnake.h₃τ₃ rightColumn_exact.gIsCokernel
    WalkingParallelPair.one

/-- The actual categorical connecting morphism agrees with the module snake map under the
explicit coordinates, not just after observing its dimension. -/
theorem catDelta_agrees : catSnake.δ ≫ catQu.hom = catKw.hom ≫ ModuleCat.ofHom delta := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let t : Kw := catKw.hom x
  obtain ⟨y,hy⟩ := reduction6_surjective t.val
  have hwy : reduction 6 (intMul 4 y) = 0 := by
    rw [show reduction 6 (intMul 4 y) = modMul 4 6 (reduction 6 y) from
      DFunLike.congr_fun rightSquare y, hy]
    exact t.property
  obtain ⟨z,hz⟩ := (integerExact (n := 6) (by decide) _).mp hwy
  have hκ : catSnake.v₀₁.τ₃ x = t.val := by
    exact (congrArg (fun f : catSnake.L₀.X₃ ⟶ ModuleCat.of ℤ (ZMod 6) => f x)
      catKw_fac).symm
  have hc : catSnake.δ x = catSnake.v₂₃.τ₁ z :=
    ShortComplex.SnakeInput.δ_apply catSnake x y z (hy.trans hκ.symm) hz
  change catQu.hom (catSnake.δ x) = delta t
  rw [hc, delta_of_lift t y z hy hz]
  exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 4) => f z) catQu_fac

/-- The actual lower-row arrows of the categorical snake agree with the computed quotient maps. -/
theorem catIQ_agrees : catSnake.L₃.f ≫ catQv.hom = catQu.hom ≫ ModuleCat.ofHom iQ := by
  apply (cancel_epi catSnake.v₂₃.τ₁).mp
  rw [← assoc, catSnake.v₂₃.comm₁₂, assoc, catQv_fac, ← assoc, catQu_fac]
  apply ModuleCat.hom_ext
  exact iQ_on_representatives.symm

theorem catPQ_agrees : catSnake.L₃.g ≫ catQw.hom = catQv.hom ≫ ModuleCat.ofHom pQ := by
  apply (cancel_epi catSnake.v₂₃.τ₂).mp
  rw [← assoc, catSnake.v₂₃.comm₂₃, assoc, catQw_fac, ← assoc, catQv_fac]
  apply ModuleCat.hom_ext
  exact pQ_on_representatives.symm

theorem categorical_snake_exact : catSnake.composableArrows.Exact := catSnake.snake_lemma

end Categorical

end MathLibrary.HomologicalAlgebra.IntegerFourSixSnake
