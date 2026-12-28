import MathLibrary.HomologicalAlgebra.DualNumberYoneda
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.MonoidalCategory CategoryTheory.Limits
open HomologicalComplex TensorProduct
open scoped DualNumber

namespace MathLibrary.HomologicalAlgebra.DualNumberInfiniteFlat

universe u
variable (k : Type u) [Field k]

local notation "R" => DualNumber k
local notation "C" => ModuleCat R
local notation "I" => ModuleCat.of R R
local notation "B" => dualNumberResidueModule k

/-- The augmentation ring map has precisely the principal epsilon ideal for its kernel. -/
theorem residue_ker : RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom =
    Ideal.span ({(ε : R)} : Set R) := by
  ext x
  change x.fst = 0 ↔ x ∈ Ideal.span ({(ε : R)} : Set R)
  rw [Ideal.mem_span_singleton]
  exact DualNumber.fst_eq_zero_iff_eps_dvd

theorem augmentation_surjective :
    Function.Surjective (TrivSqZeroExt.fstHom k k k).toRingHom :=
  fun a => ⟨TrivSqZeroExt.inl a,rfl⟩

/-- The literal quotient by epsilon is the coefficient field, not an unrelated module. -/
noncomputable def residueQuotient :
    (R ⧸ Ideal.span ({(ε : R)} : Set R)) ≃+* k :=
  (Ideal.quotientEquivAlgOfEq k (residue_ker k).symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective (augmentation_surjective k))

theorem residueQuotient_mk (x : R) :
    residueQuotient k (Ideal.Quotient.mk (Ideal.span ({(ε : R)} : Set R)) x) = x.fst := by
  unfold residueQuotient
  rw [RingEquiv.trans_apply]
  change (RingHom.quotientKerEquivOfSurjective (augmentation_surjective k))
    (Ideal.quotientEquivAlgOfEq k (residue_ker k).symm
      (Ideal.Quotient.mk (Ideal.span ({(ε : R)} : Set R)) x)) = x.fst
  rw [Ideal.quotientEquivAlgOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- The quotient identification respects the actual dual-number module action. -/
noncomputable def residueModuleLinearEquiv :
    (R ⧸ Ideal.span ({(ε : R)} : Set R)) ≃ₗ[R] B where
  toFun := residueQuotient k
  invFun := (residueQuotient k).symm
  left_inv := (residueQuotient k).left_inv
  right_inv := (residueQuotient k).right_inv
  map_add' := (residueQuotient k).map_add
  map_smul' := by
    intro r x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    let a : k := residueQuotient k (Ideal.Quotient.mk (Ideal.span ({(ε : R)} : Set R)) y)
    change residueQuotient k (Ideal.Quotient.mk (Ideal.span ({(ε : R)} : Set R)) (r*y)) =
      r.fst * a
    rw [residueQuotient_mk]
    unfold a
    rw [residueQuotient_mk]
    rfl

/-- In the actual residue module the square-zero generator acts as zero. -/
theorem epsilon_acts_zero (x : B) : (ε : R) • x = 0 := by
  let a : k := x
  change (ε : R).fst * a = 0
  simp

/-- Tensoring each true periodic differential on the regular module with the residue
kills it, by the actual tensor balance relation. -/
theorem right_epsilon_zero :
    (tensorRight B).map (dualNumberEpsilonMul k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let F := ((tensorRight B).map (dualNumberEpsilonMul k)).hom
  change F z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact F.map_zero
  | tmul r x =>
      change ((ε : R) * r) ⊗ₜ[R] x = 0
      rw [show (ε : R) * r = (ε : R) • r by rfl, TensorProduct.smul_tmul,
        epsilon_acts_zero k, tmul_zero]
  | add x y hx hy => exact (F.map_add x y).trans (by rw [hx, hy, add_zero])

theorem left_epsilon_zero :
    (tensorLeft B).map (dualNumberEpsilonMul k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let F := ((tensorLeft B).map (dualNumberEpsilonMul k)).hom
  change F z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact F.map_zero
  | tmul x r =>
      change x ⊗ₜ[R] ((ε : R) * r) = 0
      rw [show (ε : R) * r = (ε : R) • r by rfl, TensorProduct.tmul_smul]
      have hx : (ε : R) • x = 0 := epsilon_acts_zero k x
      calc
        _ = (0 : B) ⊗ₜ[R] r := congrArg (fun a : B => a ⊗ₜ[R] r) hx
        _ = 0 := zero_tmul _ _
  | add x y hx hy => exact (F.map_add x y).trans (by rw [hx, hy, add_zero])

/-- Reuse the already verified actual free periodic projective resolution. -/
noncomputable abbrev P := dualNumberPeriodicResolution k

noncomputable def firstModel : ChainComplex C ℕ :=
  ((tensorRight B).mapHomologicalComplex _).obj (P k).complex

noncomputable def secondModel : ChainComplex C ℕ :=
  ((tensorLeft B).mapHomologicalComplex _).obj (P k).complex

noncomputable def firstTerm (n : ℕ) : (firstModel k).X n ≅ B := λ_ B
noncomputable def secondTerm (n : ℕ) : (secondModel k).X n ≅ B := ρ_ B

theorem firstDifferential (i j : ℕ) : (firstModel k).d i j = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · have hij : i = j+1 := by
      change j + 1 = i at h
      exact h.symm
    subst i
    change (tensorRight B).map ((P k).complex.d (j+1) j) = 0
    rw [dualNumber_periodic_d]
    exact right_epsilon_zero k
  · exact (firstModel k).shape _ _ h

theorem secondDifferential (i j : ℕ) : (secondModel k).d i j = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · have hij : i = j+1 := by
      change j + 1 = i at h
      exact h.symm
    subst i
    change (tensorLeft B).map ((P k).complex.d (j+1) j) = 0
    rw [dualNumber_periodic_d]
    exact left_epsilon_zero k
  · exact (secondModel k).shape _ _ h

/-- Every degree of the actual first-variable tensor model has homology B. -/
noncomputable def firstHomology (n : ℕ) : (firstModel k).homology n ≅ B := by
  let K := firstModel k
  let i := (ComplexShape.down ℕ).prev n
  let j := (ComplexShape.down ℕ).next n
  exact (K.isoHomologyπ i n rfl (firstDifferential k i n)).symm ≪≫
    K.iCyclesIso n j rfl (firstDifferential k n j) ≪≫ firstTerm k n

/-- Every degree of the actual second-variable tensor model has homology B. -/
noncomputable def secondHomology (n : ℕ) : (secondModel k).homology n ≅ B := by
  let K := secondModel k
  let i := (ComplexShape.down ℕ).prev n
  let j := (ComplexShape.down ℕ).next n
  exact (K.isoHomologyπ i n rfl (secondDifferential k i n)).symm ≪≫
    K.iCyclesIso n j rfl (secondDifferential k n j) ≪≫ secondTerm k n

/-- The standard derived functors themselves, in both conventions and every degree,
are isomorphic to the actual residue module. -/
noncomputable def residueTorFirst (n : ℕ) : (((Tor' C n).obj B).obj B) ≅ B :=
  (P k).isoLeftDerivedObj (tensorRight B) n ≪≫ firstHomology k n

noncomputable def residueTorSecond (n : ℕ) : (((Tor C n).obj B).obj B) ≅ B :=
  (P k).isoLeftDerivedObj (tensorLeft B) n ≪≫ secondHomology k n

theorem residue_nonzero : ¬ IsZero B := by
  intro hz
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  let a : B := (1 : k)
  let b : B := (0 : k)
  exact (one_ne_zero : (1 : k) ≠ 0) (hs.elim a b)

theorem residueTorFirst_nonzero (n : ℕ) : ¬ IsZero (((Tor' C n).obj B).obj B) :=
  fun h => residue_nonzero k (h.of_iso (residueTorFirst k n).symm)

theorem residueTorSecond_nonzero (n : ℕ) : ¬ IsZero (((Tor C n).obj B).obj B) :=
  fun h => residue_nonzero k (h.of_iso (residueTorSecond k n).symm)

/-- A finite flat resolution of length at most d, expressed recursively by the
actual short exact syzygy sequences. The length-zero case is a flat module. -/
def FlatResolutionLE : ℕ → C → Prop
  | 0, N => Module.Flat R N
  | d+1, N => ∃ S : ShortComplex C, S.X₃ = N ∧ S.ShortExact ∧
      Module.Flat R S.X₂ ∧ FlatResolutionLE d S.X₁

/-- Use the same actual free resolution of B and vary the coefficient argument. -/
noncomputable def tensorChains : C ⥤ ChainComplex C ℕ where
  obj M := ((tensorRight M).mapHomologicalComplex _).obj (P k).complex
  map f := ((NatTrans.mapHomologicalComplex ((tensoringRight C).map f) _).app (P k).complex)
  map_id M := by ext i; simp
  map_comp f g := by ext i; simp

instance tensorChains_additive : (tensorChains k).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.Hom.ext
    funext i
    change (tensorLeft ((P k).complex.X i)).map (f + g) = _
    exact (tensorLeft ((P k).complex.X i)).map_add

/-- Projectivity of all resolution terms guarantees the actual tensor short exact sequence
for every short exact coefficient row. -/
theorem tensorChains_shortExact (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map (tensorChains k)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  let M := (P k).complex.X i
  letI : Projective M := (P k).projective i
  letI : Module.Flat R M := inferInstance
  change (S.map (tensorLeft M)).ShortExact
  exact hS.map_of_exact (tensorLeft M)

/-- Comparison of the actual projective-resolved cohomology model with the actual
first-variable derived tensor, in all degrees and arbitrary coefficient module. -/
noncomputable def torComparison (M : C) (i : ℕ) :
    (((Tor' C i).obj B).obj M) ≅ ((tensorChains k).obj M).homology i :=
  (P k).isoLeftDerivedObj (tensorRight M) i

theorem flatCoefficientHigher (M : C) [Module.Flat R M] (i : ℕ) :
    IsZero (((tensorChains k).obj M).homology (i+1)) :=
  (isZero_tor'_succ_of_flat_right B M i).of_iso (torComparison k M (i+1)).symm

/-- Genuine dimension shifting: any finite flat resolution forces the actual higher
first-variable Tor to vanish in every index exceeding its length. -/
theorem flatResolution_vanishing (d : ℕ) (M : C) (h : FlatResolutionLE k d M)
    (i : ℕ) (hi : d < i) : IsZero (((Tor' C i).obj B).obj M) := by
  induction d generalizing M i with
  | zero =>
      letI : Module.Flat R M := h
      cases i with
      | zero => omega
      | succ j => exact isZero_tor'_succ_of_flat_right B M j
  | succ d ih =>
      obtain ⟨S,rfl,hS,hflat,hker⟩ := h
      let T := S.map (tensorChains k)
      let hT := tensorChains_shortExact k S hS
      letI : Module.Flat R S.X₂ := hflat
      cases i with
      | zero => omega
      | succ j =>
          have hj : d < j := by omega
          have hj0 : 0 < j := by omega
          have hz₁ : IsZero (T.X₂.homology (j+1)) :=
            flatCoefficientHigher k S.X₂ j
          have hz₀ : IsZero (T.X₂.homology j) := by
            cases j with
            | zero => omega
            | succ a => exact flatCoefficientHigher k S.X₂ a
          let e := hT.δIso (j+1) j (by simp) hz₁ hz₀
          have hK : IsZero (T.X₁.homology j) :=
            (ih S.X₁ hker j hj).of_iso (torComparison k S.X₁ j).symm
          exact (hK.of_iso e).of_iso (torComparison k S.X₃ (j+1))

/-- There is no finite flat resolution of the residue module, since the genuine
Tor in the first index beyond any proposed length is nonzero. -/
theorem residue_flat_dimension_infinite : ∀ d : ℕ, ¬ FlatResolutionLE k d B := by
  intro d h
  exact residueTorFirst_nonzero k (d+1)
    (flatResolution_vanishing k d B h (d+1) (by omega))

end MathLibrary.HomologicalAlgebra.DualNumberInfiniteFlat
