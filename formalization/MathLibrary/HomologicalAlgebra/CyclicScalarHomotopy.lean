import MathLibrary.HomologicalAlgebra.CyclicSixNineLifts
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Data.ZMod.QuotientRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.CyclicScalarHomotopy
open CyclicSixNineLifts

variable (m : ℕ) (hm : m ≠ 0)

noncomputable abbrev K := (P m hm).complex

/-- On the actual cyclic resolution, scalar multiplication is a true chain
map, and its two nonzero terms are multiplication by the same integer. -/
noncomputable def scalar (a : ℤ) : K m hm ⟶ K m hm := a • 𝟙 (K m hm)

theorem scalar_f0 (a : ℤ) : (scalar m hm a).f 0 = mul a := rfl
theorem scalar_f1 (a : ℤ) : (scalar m hm a).f 1 = mul a := rfl

/-- An actual homotopy of the source's shape: only degree 0→1 is nonzero. -/
noncomputable def homotopyComponent (k : ℤ) : ∀ i j : ℕ, (K m hm).X i ⟶ (K m hm).X j
  | 0,1 => mul k
  | _,_ => 0

theorem homotopyShape (k : ℤ) (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 1) :
    homotopyComponent m hm k i j = 0 := by
  obtain (_ | i) := i <;> obtain (_ | _ | j) := j
  all_goals first | rfl | simp at h

/-- The full true homotopy with h₀=×k for a-b=m k. -/
noncomputable def scalarHomotopy (a b k : ℤ) (h : a - b = (m:ℤ)*k) :
    Homotopy (scalar m hm a) (scalar m hm b) where
  hom := homotopyComponent m hm k
  zero i j hh := by
    obtain (_ | i) := i <;> obtain (_ | _ | j) := j
    all_goals first | rfl | exact (hh (by decide)).elim
  comm i := by
    obtain (_ | _ | i) := i
    · rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,zero_add]
      change mul a = mul k ≫ mul m + mul b
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ℤ at x
      change a*x = (m:ℤ)*(k*x)+b*x
      have ha : a = b+(m:ℤ)*k := by omega
      rw [ha]
      ring
    · rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex]
      change mul a = mul m ≫ mul k + (0 : Z ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ Z) + mul b
      rw [zero_comp,add_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ℤ at x
      change a*x = k*((m:ℤ)*x)+b*x
      have ha : a = b+(m:ℤ)*k := by omega
      rw [ha]
      ring
    · exact (P_outside m hm i).eq_of_src _ _

theorem scalarHomotopyAtZero (a b k : ℤ) (h : a-b=(m:ℤ)*k) :
    (scalarHomotopy m hm a b k h).hom 0 1 = mul k := rfl

/-- Necessity is obtained from the actual degree-zero homotopy equation
by evaluating at 1, not from a numerical surrogate. -/
theorem homotopyCoefficient (a b : ℤ) (H : Homotopy (scalar m hm a) (scalar m hm b)) :
    a-b = (m:ℤ) * ((show Z ⟶ Z from H.hom 0 1).hom (1:ℤ) : ℤ) := by
  have h := H.comm 0
  rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,zero_add] at h
  let u : Z ⟶ Z := H.hom 0 1
  change mul a = u ≫ mul m + mul b at h
  have h' := congrArg (fun f : Z ⟶ Z => f.hom 1) h
  change a*1 = (m:ℤ)*(u.hom (1:ℤ) : ℤ)+b*1 at h'
  change a-b = (m:ℤ)*(u.hom (1:ℤ) : ℤ)
  omega

theorem homotopyUniqueComponent (a b : ℤ) (H : Homotopy (scalar m hm a) (scalar m hm b))
    (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 1) : H.hom i j = 0 := by
  obtain (_ | _ | i) := i
  · obtain (_ | _ | j) := j
    · exact H.zero 0 0 (by decide)
    · simp at h
    · exact (P_outside m hm j).eq_of_tgt _ _
  · obtain (_ | _ | j) := j
    · exact H.zero 1 0 (by decide)
    · exact H.zero 1 1 (by decide)
    · exact (P_outside m hm j).eq_of_tgt _ _
  · exact (P_outside m hm i).eq_of_src _ _

/-- The exact equivalence asserted by the textbook. -/
theorem scalar_homotopic_iff (a b : ℤ) :
    Nonempty (Homotopy (scalar m hm a) (scalar m hm b)) ↔ (m:ℤ) ∣ a-b := by
  constructor
  · rintro ⟨H⟩
    exact ⟨_,homotopyCoefficient m hm a b H⟩
  · rintro ⟨k,h⟩
    exact ⟨scalarHomotopy m hm a b k h⟩

/-- In fact every real chain endomorphism of this resolution is scalar.
Monicity of multiplication by m is what forces the two coefficients equal. -/
theorem all_endomorphisms (f : K m hm ⟶ K m hm) : ∃ a : ℤ, f = scalar m hm a := by
  let u : Z ⟶ Z := f.f 0
  let v : Z ⟶ Z := f.f 1
  let a : ℤ := u.hom (1:ℤ)
  let b : ℤ := v.hom (1:ℤ)
  have ha : f.f 0 = mul a := int_map_mul u
  have hb : f.f 1 = mul b := int_map_mul v
  have hc := f.comm 1 0
  change f.f 1 ≫ (K m hm).d 1 0 = (K m hm).d 1 0 ≫ f.f 0 at hc
  rw [ha,hb,P_d,mul_comp,mul_comp] at hc
  have h := congrArg (fun f : Z ⟶ Z => f.hom 1) hc
  change ((m:ℤ)*b)*1 = (a*(m:ℤ))*1 at h
  have h' : (m:ℤ)*b = (m:ℤ)*a := by simpa [mul_comm] using h
  have hba : b=a := mul_left_cancel₀ (by exact_mod_cast hm) h'
  refine ⟨a,?_⟩
  ext i : 1
  obtain (_ | _ | i) := i
  · exact ha
  · exact hb.trans (congrArg mul hba)
  · exact (P_outside m hm i).eq_of_src _ _

abbrev Q := HomotopyCategory.quotient C (ComplexShape.down ℕ)
noncomputable abbrev HH := Q.obj (K m hm) ⟶ Q.obj (K m hm)

/-- The actual additive scalar map into the genuine homotopy quotient. -/
noncomputable def scalarLinear : ℤ →ₗ[ℤ] (K m hm ⟶ K m hm) where
  toFun := scalar m hm
  map_add' _ _ := by simp [scalar,add_smul]
  map_smul' _ _ := by simp [scalar,mul_smul]

noncomputable def classMap : ℤ →ₗ[ℤ] HH m hm := (Q.mapLinearMap ℤ).comp (scalarLinear m hm)

theorem classMap_apply (a : ℤ) : classMap m hm a = Q.map (scalar m hm a) := rfl

theorem scalar_zero : scalar m hm 0 = 0 := zero_smul ℤ _

theorem classMap_kernel : LinearMap.ker (classMap m hm) = (Ideal.span {(m:ℤ)} : Submodule ℤ ℤ) := by
  ext a
  change Q.map (scalar m hm a) = 0 ↔ a ∈ Ideal.span {(m:ℤ)}
  rw [HomotopyCategory.quotient_map_eq_zero_iff,← scalar_zero m hm,
    scalar_homotopic_iff,sub_zero,Ideal.mem_span_singleton]

theorem classMap_surjective : Function.Surjective (classMap m hm) := by
  intro v
  obtain ⟨f,rfl⟩ := Q.map_surjective v
  obtain ⟨a,rfl⟩ := all_endomorphisms m hm f
  exact ⟨a,rfl⟩

/-- Genuine homotopy endomorphism classes, not just integer coefficients,
are the cyclic residue module. -/
noncomputable def residueIso : ZMod m ≃ₗ[ℤ] HH m hm :=
  ((Int.quotientSpanNatEquivZMod m).symm.toAddEquiv.toIntLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (classMap_kernel m hm).symm)).trans
    ((classMap m hm).quotKerEquivOfSurjective (classMap_surjective m hm))

theorem residueIso_cast (r : ℤ) :
    residueIso m hm (r : ZMod m) = Q.map (scalar m hm r) := by
  have h : (Int.quotientSpanNatEquivZMod m).symm (r : ZMod m) =
      Ideal.Quotient.mk (Ideal.span {(m:ℤ)}) r :=
    congrArg (fun f : ℤ →+* (ℤ ⧸ Ideal.span {(m:ℤ)}) => f r)
      (Int.quotientSpanNatEquivZMod_comp_castRingHom m)
  unfold residueIso
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  change ((classMap m hm).quotKerEquivOfSurjective (classMap_surjective m hm))
    ((Submodule.quotEquivOfEq _ _ (classMap_kernel m hm).symm)
      ((Int.quotientSpanNatEquivZMod m).symm (r : ZMod m))) = _
  rw [h]
  change ((classMap m hm).quotKerEquivOfSurjective (classMap_surjective m hm))
    ((Submodule.quotEquivOfEq _ _ (classMap_kernel m hm).symm) (Submodule.Quotient.mk r)) = _
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem scalar_comp (a b : ℤ) : scalar m hm a ≫ scalar m hm b = scalar m hm (a*b) := by
  simp [scalar, smul_smul, mul_comm]

/-- The actual quotient classification also preserves multiplication,
i.e. composition of real homotopy endomorphisms. -/
noncomputable def endRingIso : ZMod m ≃+* CategoryTheory.End (Q.obj (K m hm)) where
  toEquiv := (residueIso m hm).toEquiv
  map_add' := (residueIso m hm).map_add
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    change residueIso m hm ((a:ZMod m)*(b:ZMod m)) =
      (residueIso m hm (b:ZMod m)) ≫ (residueIso m hm (a:ZMod m))
    rw [← Int.cast_mul,residueIso_cast,residueIso_cast,residueIso_cast,← Q.map_comp,
      scalar_comp,mul_comm]

end MathLibrary.HomologicalAlgebra.CyclicScalarHomotopy
