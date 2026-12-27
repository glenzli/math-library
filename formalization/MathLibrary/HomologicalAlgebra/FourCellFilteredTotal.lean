import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
# The four-cell integral double complex (Exercise 30.4)
The two actual total-degree modules are the copies of ℤ² with bases (a,c)
and (b,z). Column filtration and the staircase differential are computed
on their genuine submodules and quotients. We independently construct the
total cochain complex and compute its actual Mathlib cohomology.
-/

namespace MathLibrary.HomologicalAlgebra.FourCellFilteredTotal

open CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev Pair := ℤ × ℤ
abbrev P := ModuleCat.of ℤ Pair
abbrev ZeroObj := ModuleCat.of ℤ PUnit

/-- In ordered bases (a,c) and (b,z), D(a)=-b and D(c)=b+mz. -/
def differential (m : ℕ) : Pair →ₗ[ℤ] Pair :=
  (-LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod
    ((m : ℤ) • LinearMap.snd ℤ ℤ ℤ)

theorem differential_apply (m : ℕ) (x : Pair) :
    differential m x = (-x.1 + x.2, (m : ℤ) * x.2) := rfl

theorem differential_a (m : ℕ) : differential m (1,0) = (-1,0) := by
  simp [differential_apply]

theorem differential_c (m : ℕ) : differential m (0,1) = (1,(m : ℤ)) := by
  simp [differential_apply]

/-- Tail is F¹ in total degree one and F² in total degree two. -/
def Tail : Submodule ℤ Pair := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)

theorem mem_tail (x : Pair) : x ∈ Tail ↔ x.1 = 0 := Iff.rfl

/-- Descending filtration by the first double degree. -/
def filtration (n p : ℕ) : Submodule ℤ Pair :=
  if n = 1 then
    if p = 0 then ⊤ else if p = 1 then Tail else ⊥
  else if n = 2 then
    if p ≤ 1 then ⊤ else if p = 2 then Tail else ⊥
  else ⊥

theorem filtration_decreasing (n p : ℕ) : filtration n (p+1) ≤ filtration n p := by
  by_cases h₁ : n = 1
  · subst n
    rcases p with _ | _ | p <;> simp [filtration]
  by_cases h₂ : n = 2
  · subst n
    rcases p with _ | _ | _ | p <;> simp [filtration]
  simp [filtration,h₁,h₂]

theorem differential_filtered (m p : ℕ) :
    Submodule.map (differential m) (filtration 1 p) ≤ filtration 2 p := by
  rcases p with _ | _ | p <;> simp [filtration]

def tailEquiv : Tail ≃ₗ[ℤ] ℤ where
  toFun x := x.val.2
  invFun x := ⟨(0,x), (mem_tail _).mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext ((mem_tail _).mp x.property).symm rfl
  right_inv _ := rfl

def headQuotientEquiv : (Pair ⧸ Tail) ≃ₗ[ℤ] ℤ :=
  LinearMap.quotKerEquivOfSurjective (LinearMap.fst ℤ ℤ ℤ) (fun a => ⟨(a,0), rfl⟩)

theorem headQuotientEquiv_mk (x : Pair) :
    headQuotientEquiv (Submodule.Quotient.mk x : Pair ⧸ Tail) = x.1 := by
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

/-- The degree-preserving (p=1) differential on the two associated graded
terms: F¹ Tot¹ / F² Tot¹ and F¹ Tot² / F² Tot². -/
def horizontalP1 (m : ℕ) : Tail →ₗ[ℤ] (Pair ⧸ Tail) :=
  Tail.mkQ.comp ((differential m).comp Tail.subtype)

theorem horizontalP1_coordinate (m : ℕ) (x : Tail) :
    headQuotientEquiv (horizontalP1 m x) = tailEquiv x := by
  change headQuotientEquiv (Submodule.Quotient.mk (differential m x.val)) = x.val.2
  rw [headQuotientEquiv_mk, differential_apply, (mem_tail _).mp x.property]
  simp

theorem horizontalP1_bijective (m : ℕ) : Function.Bijective (horizontalP1 m) := by
  have h : horizontalP1 m = (headQuotientEquiv.symm.toLinearMap).comp tailEquiv.toLinearMap := by
    ext x
    apply headQuotientEquiv.injective
    simpa using horizontalP1_coordinate m x
  rw [h]
  exact headQuotientEquiv.symm.bijective.comp tailEquiv.bijective

/-- Actual second-page numerator at p=0,total degree one: the staircase
lifts for which the differential has no component in column one. -/
def Z2 (m : ℕ) : Submodule ℤ Pair := Tail.comap (differential m)

theorem mem_Z2 (m : ℕ) (x : Pair) : x ∈ Z2 m ↔ x.2 = x.1 := by
  change differential m x ∈ Tail ↔ _
  rw [mem_tail, differential_apply]
  omega

/-- The p=1 possible lift ambiguity in degree one is zero. This also
annihilates the incoming ambiguity in the second-page target. -/
theorem second_page_ambiguity_zero (m : ℕ) : Tail ⊓ Z2 m = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, mem_tail, mem_Z2]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Prod.ext h₁ (h₂.trans h₁)
  · rintro rfl
    exact ⟨rfl,rfl⟩

/-- The actual numerator is exactly the graph a=c; after the proved vanishing
of the boundary/ambiguity submodule this identifies the E₂ source with ℤ. -/
def sourceEquiv (m : ℕ) : Z2 m ≃ₗ[ℤ] ℤ where
  toFun x := x.val.1
  invFun a := ⟨(a,a), (mem_Z2 _ _).mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_Z2 _ _).mp x.property).symm
  right_inv _ := rfl

theorem sourceEquiv_symm_apply (m : ℕ) (a : ℤ) :
    ((sourceEquiv m).symm a).val = (a,a) := rfl

/-- The actual ∂₂ is the restriction of D to the staircase lifts,
landing in column two. The second-page target has no ambiguity by
`second_page_ambiguity_zero` and the absence of degree zero/column three. -/
def secondDifferential (m : ℕ) : Z2 m →ₗ[ℤ] Tail :=
  ((differential m).comp (Z2 m).subtype).codRestrict Tail fun x => x.property

theorem secondDifferential_coordinate (m : ℕ) (a : ℤ) :
    tailEquiv (secondDifferential m ((sourceEquiv m).symm a)) = (m : ℤ) * a := rfl

/-- The lift computes the same class on the first associated-graded term,
and any lift with that leading class gives the same second differential. -/
theorem source_lift_preserves_head (m : ℕ) (a : ℤ) :
    headQuotientEquiv (Submodule.Quotient.mk ((sourceEquiv m).symm a).val) = a := by
  rw [headQuotientEquiv_mk, sourceEquiv_symm_apply]

theorem secondDifferential_any_lift (m : ℕ) (a : ℤ) (x : Pair)
    (hx : x ∈ Z2 m) (ha : headQuotientEquiv (Submodule.Quotient.mk x) = a) :
    differential m x = (0, (m : ℤ)*a) := by
  rw [headQuotientEquiv_mk] at ha
  have h := (mem_Z2 _ _).mp hx
  rw [differential_apply,h,ha]
  simp

theorem secondDifferential_staircase (m : ℕ) (a : ℤ) :
    differential m (a,a) = (0, (m : ℤ) * a) := by
  simp [differential_apply]

theorem secondDifferential_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (secondDifferential m) := by
  intro x y h
  apply (sourceEquiv m).injective
  have h' := congrArg tailEquiv h
  change (m : ℤ) * x.val.2 = (m : ℤ) * y.val.2 at h'
  have hne : (m : ℤ) ≠ 0 := by omega
  have h'' := mul_left_cancel₀ hne h'
  exact ((mem_Z2 _ _).mp x.property).symm.trans
    (h''.trans ((mem_Z2 _ _).mp y.property))

/-- Real cokernel of the staircase differential: reduce the column-two
coordinate modulo m. Since degree gaps permit no further nonzero
differential, this is also the surviving stable-page group. -/
def secondResidual (m : ℕ) : Tail →ₗ[ℤ] ZMod m :=
  ((Int.castAddHom (ZMod m)).toIntLinearMap).comp tailEquiv.toLinearMap

theorem secondResidual_apply (m : ℕ) (x : Tail) :
    secondResidual m x = (tailEquiv x : ZMod m) := rfl

theorem secondResidual_surjective (m : ℕ) : Function.Surjective (secondResidual m) := by
  intro x
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x
  refine ⟨tailEquiv.symm z, ?_⟩
  rw [secondResidual_apply, tailEquiv.apply_symm_apply, hz]

theorem secondRange_eq_ker (m : ℕ) :
    LinearMap.range (secondDifferential m) = LinearMap.ker (secondResidual m) := by
  ext x
  change (∃ y, secondDifferential m y = x) ↔ secondResidual m x = 0
  rw [secondResidual_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨sourceEquiv m y, ?_⟩
    simpa using secondDifferential_coordinate m (sourceEquiv m y)
  · rintro ⟨a,ha⟩
    refine ⟨(sourceEquiv m).symm a, ?_⟩
    apply tailEquiv.injective
    rw [secondDifferential_coordinate, ha]

def stablePageEquiv (m : ℕ) : (Tail ⧸ LinearMap.range (secondDifferential m)) ≃ₗ[ℤ] ZMod m :=
  (Submodule.quotEquivOfEq _ _ (secondRange_eq_ker m)).trans
    ((secondResidual m).quotKerEquivOfSurjective (secondResidual_surjective m))

theorem stablePageEquiv_mk (m : ℕ) (x : Tail) :
    stablePageEquiv m (Submodule.Quotient.mk x) = (tailEquiv x : ZMod m) := by
  change (secondResidual m).quotKerEquivOfSurjective (secondResidual_surjective m)
    ((Submodule.quotEquivOfEq _ _ (secondRange_eq_ker m)) (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, secondResidual_apply]

/-- Total cochain objects: only total degrees one and two are nonzero. -/
def totalObjects : ℕ → ModuleCat ℤ
  | 1 | 2 => P
  | _ => ZeroObj

def totalMaps (m : ℕ) : ∀ n, totalObjects n ⟶ totalObjects (n+1)
  | 1 => ModuleCat.ofHom (differential m)
  | _ => 0

theorem total_d_squared (m n : ℕ) : totalMaps m n ≫ totalMaps m (n+1) = 0 := by
  rcases n with _ | _ | _ | n <;> simp [totalMaps]

def totalComplex (m : ℕ) : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of totalObjects (totalMaps m) (total_d_squared m)

theorem totalComplex_d1 (m : ℕ) :
    (totalComplex m).d 1 2 = ModuleCat.ofHom (differential m) :=
  CochainComplex.of_d _ _ _ 1

/-- The total matrix has trivial kernel. -/
theorem differential_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (differential m) := by
  intro x y h
  simp only [differential_apply, Prod.mk.injEq] at h
  have hm' : (m : ℤ) ≠ 0 := by omega
  have h₂ := mul_left_cancel₀ hm' h.2
  exact Prod.ext (by omega) h₂

/-- Row elimination of the first row shows that the total cokernel is read
by reducing the z coordinate modulo m. -/
def residual (m : ℕ) : Pair →ₗ[ℤ] ZMod m :=
  ((Int.castAddHom (ZMod m)).toIntLinearMap).comp (LinearMap.snd ℤ ℤ ℤ)

theorem residual_apply (m : ℕ) (x : Pair) : residual m x = (x.2 : ZMod m) := rfl

theorem residual_surjective (m : ℕ) : Function.Surjective (residual m) := by
  intro x
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x
  exact ⟨(0,z),hz⟩

theorem range_differential_eq_ker_residual (m : ℕ) :
    LinearMap.range (differential m) = LinearMap.ker (residual m) := by
  ext x
  change (∃ y, differential m y = x) ↔ residual m x = 0
  rw [residual_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.2,rfl⟩
  · rintro ⟨c,hc⟩
    refine ⟨(c-x.1,c), ?_⟩
    rw [differential_apply]
    apply Prod.ext
    · simp
    · exact hc.symm

def totalCokernelEquiv (m : ℕ) : (Pair ⧸ LinearMap.range (differential m)) ≃ₗ[ℤ] ZMod m :=
  (Submodule.quotEquivOfEq _ _ (range_differential_eq_ker_residual m)).trans
    ((residual m).quotKerEquivOfSurjective (residual_surjective m))

theorem totalCokernelEquiv_mk (m : ℕ) (x : Pair) :
    totalCokernelEquiv m (Submodule.Quotient.mk x) = (x.2 : ZMod m) := by
  change (residual m).quotKerEquivOfSurjective (residual_surjective m)
    ((Submodule.quotEquivOfEq _ _ (range_differential_eq_ker_residual m)) (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, residual_apply]

/-- The actual surviving column-two classes embed into the total
cohomology quotient by the inclusion of the tail. -/
def stableToTotal (m : ℕ) :
    (Tail ⧸ LinearMap.range (secondDifferential m)) →ₗ[ℤ] (Pair ⧸ LinearMap.range (differential m)) :=
  (LinearMap.range (secondDifferential m)).liftQ
    ((LinearMap.range (differential m)).mkQ.comp Tail.subtype) (by
      rintro x ⟨y,rfl⟩
      change (Submodule.Quotient.mk (differential m y.val) : Pair ⧸ LinearMap.range (differential m)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y.val,rfl⟩)

theorem stableToTotal_mk (m : ℕ) (x : Tail) :
    stableToTotal m (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.val := rfl

theorem stableToTotal_coordinate (m : ℕ) (x : Tail ⧸ LinearMap.range (secondDifferential m)) :
    totalCokernelEquiv m (stableToTotal m x) = stablePageEquiv m x := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [stableToTotal_mk, totalCokernelEquiv_mk, stablePageEquiv_mk]
  rfl

theorem stableToTotal_bijective (m : ℕ) : Function.Bijective (stableToTotal m) := by
  have h : stableToTotal m = (totalCokernelEquiv m).symm.toLinearMap.comp
      (stablePageEquiv m).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (totalCokernelEquiv m).injective
    simpa using stableToTotal_coordinate m x
  rw [h]
  exact (totalCokernelEquiv m).symm.bijective.comp (stablePageEquiv m).bijective

def shortOne (m : ℕ) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (0 : ZeroObj ⟶ P) (ModuleCat.ofHom (differential m)) (by simp)

def shortTwo (m : ℕ) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (differential m)) (0 : P ⟶ ZeroObj) (by simp)

def shortOneIso (m : ℕ) : (totalComplex m).sc' 0 1 2 ≅ shortOne m := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ 0 = (totalComplex m).d 0 1 ≫ 𝟙 _
    rw [show (totalComplex m).d 0 1 = totalMaps m 0 from CochainComplex.of_d _ _ _ 0]
    simp [totalMaps]; rfl
  · change 𝟙 _ ≫ ModuleCat.ofHom (differential m) = (totalComplex m).d 1 2 ≫ 𝟙 _
    rw [totalComplex_d1]
    simp

def shortTwoIso (m : ℕ) : (totalComplex m).sc' 1 2 3 ≅ shortTwo m := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ ModuleCat.ofHom (differential m) = (totalComplex m).d 1 2 ≫ 𝟙 _
    rw [totalComplex_d1]
    simp
  · change 𝟙 _ ≫ 0 = (totalComplex m).d 2 3 ≫ 𝟙 _
    rw [show (totalComplex m).d 2 3 = totalMaps m 2 from CochainComplex.of_d _ _ _ 2]
    simp [totalMaps]; rfl

theorem totalH1_zero (m : ℕ) (hm : 2 ≤ m) : IsZero ((totalComplex m).homology 1) := by
  have he : (shortOne m).Exact := by
    apply ShortComplex.Exact.moduleCat_of_range_eq_ker
    change LinearMap.range (0 : PUnit →ₗ[ℤ] Pair) = LinearMap.ker (differential m)
    rw [LinearMap.ker_eq_bot.mpr (differential_injective m hm), LinearMap.range_zero]
  exact ((shortOne m).exact_iff_isZero_homology.mp he).of_iso
    ((totalComplex m).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso (shortOneIso m))

theorem total_other_cohomology_zero (m n : ℕ) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    IsZero ((totalComplex m).homology n) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  have h : totalObjects n = ZeroObj := by
    rcases n with _ | _ | _ | n <;> simp_all [totalObjects]
  change IsZero (totalObjects n)
  rw [h]
  exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

/-- Since p ranges only from 0 to 2, no differential of order r≥3
can connect two nonzero column-filtration degrees. -/
theorem no_later_differential (p r : ℕ) (hr : 3 ≤ r) :
    ¬ (p ≤ 2 ∧ p+r ≤ 2) := by omega

def shortTwoCokernelIso (m : ℕ) : (shortTwo m).homology ≅ cokernel (ModuleCat.ofHom (differential m)) := by
  let S := shortTwo m
  let d := cokernel.desc S.f S.g S.zero
  have hd : d = 0 := by
    apply (cancel_epi (cokernel.π S.f)).mp
    rw [show cokernel.π S.f ≫ d = S.g from cokernel.π_desc S.f S.g S.zero, comp_zero]
    rfl
  exact S.homologyIsoKernelDesc ≪≫
    (kernel.congr _ _ hd) ≪≫ kernelZeroIsoSource

/-- The genuine total cohomology, not just a kernel/cokernel dimension. -/
def totalH2Equiv (m : ℕ) : ((totalComplex m).homology 2) ≃ₗ[ℤ] ZMod m :=
  (((totalComplex m).homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso (shortTwoIso m) ≪≫ shortTwoCokernelIso m ≪≫
      ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (differential m))).toLinearEquiv).trans
    (totalCokernelEquiv m)

end

end MathLibrary.HomologicalAlgebra.FourCellFilteredTotal
