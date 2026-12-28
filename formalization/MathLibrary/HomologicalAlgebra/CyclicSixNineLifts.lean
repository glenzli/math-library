import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.Homotopy

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.CyclicSixNineLifts

abbrev C := ModuleCat ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev B6 := ModuleCat.of ℤ (ZMod 6)
abbrev B9 := ModuleCat.of ℤ (ZMod 9)

def mul (a : ℤ) : Z ⟶ Z := ModuleCat.ofHom (a • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

theorem mul_apply (a x : ℤ) : mul a x = a*x := rfl

theorem mul_comp (a b : ℤ) : mul a ≫ mul b = mul (b*a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b * (a*x) = (b*a)*x
  ring

theorem int_map_mul (u : Z ⟶ Z) : u = mul (u 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change u.hom x = u.hom 1 * x
  calc
    u.hom x = u.hom (x • (1 : ℤ)) := by simp
    _ = x • u.hom 1 := map_smul u.hom x 1
    _ = _ := by simp [mul_comm]

theorem augMap_zero : (cyclicIntegerSequence 6).f ≫
    (mul 3 ≫ (cyclicIntegerSequence 9).g) = 0 := by
  change (mul 6 : Z ⟶ Z) ≫ (mul 3 ≫ (cyclicIntegerSequence 9).g) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ℤ at x
  change (((3*(6*x) : ℤ)) : ZMod 9) = 0
  push_cast
  calc
    _ = (18 : ZMod 9) * (x : ZMod 9) := by ring
    _ = 0 := by rw [show (18 : ZMod 9) = 0 by decide,zero_mul]

/-- Cokernel descent of multiplication by three gives the literal mod-six to mod-nine map. -/
noncomputable def augMap : B6 ⟶ B9 := by
  let h := cyclicIntegerSequence_shortExact (m := 6) (by decide)
  letI : Epi (cyclicIntegerSequence 6).g := h.epi_g
  exact h.exact.desc (mul 3 ≫ (cyclicIntegerSequence 9).g) augMap_zero

theorem augMap_comp : (cyclicIntegerSequence 6).g ≫ augMap =
    mul 3 ≫ (cyclicIntegerSequence 9).g := by
  let h := cyclicIntegerSequence_shortExact (m := 6) (by decide)
  letI : Epi (cyclicIntegerSequence 6).g := h.epi_g
  exact h.exact.g_desc _ augMap_zero

theorem augMap_apply (x : ℤ) : augMap (x : ZMod 6) = (3*x : ℤ) := by
  exact congrArg (fun v : Z ⟶ B9 => v x) augMap_comp

noncomputable def P (m : ℕ) (hm : m ≠ 0) : ProjectiveResolution (ModuleCat.of ℤ (ZMod m)) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective Z; infer_instance
  letI : Projective S.X₂ := by change Projective Z; infer_instance
  exact twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hm)

noncomputable abbrev P6 := P 6 (by decide)
noncomputable abbrev P9 := P 9 (by decide)

theorem P_outside (m : ℕ) (hm : m ≠ 0) (i : ℕ) : IsZero ((P m hm).complex.X (i+2)) :=
  isZero_zero C

theorem P_d (m : ℕ) (hm : m ≠ 0) : (P m hm).complex.d 1 0 = mul m := rfl

/-- The concrete family of all potential lifts: degree 0 = 3+9k, degree 1 = 2+6k. -/
noncomputable def liftFamily (k : ℤ) : P6.complex ⟶ P9.complex where
  f i := match i with
    | 0 => mul (3+9*k)
    | 1 => mul (2+6*k)
    | _ + 2 => 0
  comm' n m := by
    rintro (rfl : m+1 = n)
    cases m with
    | zero =>
      change mul (2+6*k) ≫ mul 9 = mul 6 ≫ mul (3+9*k)
      rw [mul_comp,mul_comp]
      congr 1
      ring
    | succ m => exact (P_outside 6 (by decide) m).eq_of_src _ _

theorem family_f0 (k : ℤ) : (liftFamily k).f 0 = mul (3+9*k) := rfl
theorem family_f1 (k : ℤ) : (liftFamily k).f 1 = mul (2+6*k) := rfl

theorem baseLift_f0 : (liftFamily 0).f 0 = mul 3 := rfl
theorem baseLift_f1 : (liftFamily 0).f 1 = mul 2 := rfl

/-- Augmentation at degree zero is the reduction map of the actual resolution. -/
theorem augmentation_zero (m : ℕ) (hm : m ≠ 0) :
    (P m hm).π.f 0 = (cyclicIntegerSequence m).g := by
  simp [P,twoTermProjectiveResolution]

theorem liftFamily_commutes (k : ℤ) :
    liftFamily k ≫ P9.π = P6.π ≫ (ChainComplex.single₀ C).map augMap := by
  ext : 1
  change (liftFamily k).f 0 ≫ P9.π.f 0 = P6.π.f 0 ≫ ((ChainComplex.single₀ C).map augMap).f 0
  rw [family_f0,augmentation_zero,augmentation_zero,ChainComplex.single₀_map_f_zero]
  have h : (mul (3+9*k) : Z ⟶ Z) ≫ (cyclicIntegerSequence 9).g = mul 3 ≫ (cyclicIntegerSequence 9).g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℤ at x
    change (((3+9*k)*x : ℤ) : ZMod 9) = ((3*x : ℤ) : ZMod 9)
    push_cast
    rw [show (9 : ZMod 9) = 0 by decide]
    ring
  exact h.trans augMap_comp.symm

/-- For every actual chain lift, its two integer coefficients have the given form. -/
theorem lift_coefficients (v : P6.complex ⟶ P9.complex)
    (hv : v ≫ P9.π = P6.π ≫ (ChainComplex.single₀ C).map augMap) :
    ∃ k : ℤ, v.f 0 = mul (3+9*k) ∧ v.f 1 = mul (2+6*k) := by
  let a : ℤ := (v.f 0 : Z ⟶ Z) (1:ℤ)
  let b : ℤ := (v.f 1 : Z ⟶ Z) (1:ℤ)
  have ha : v.f 0 = mul a := int_map_mul (v.f 0)
  have hb : v.f 1 = mul b := int_map_mul (v.f 1)
  have h0 := congrArg (fun u : P6.complex ⟶ (ChainComplex.single₀ C).obj B9 => (u.f 0 : Z ⟶ B9) (1:ℤ)) hv
  change P9.π.f 0 ((v.f 0 : Z ⟶ Z) (1:ℤ)) = ((ChainComplex.single₀ C).map augMap).f 0 ((P6.π.f 0 : Z ⟶ B6) (1:ℤ)) at h0
  rw [augmentation_zero,augmentation_zero,ChainComplex.single₀_map_f_zero] at h0
  have hcast : (a : ZMod 9) = (3 : ZMod 9) := by
    change (a : ZMod 9) = augMap (1 : ZMod 6) at h0
    rw [show (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) by simp, augMap_apply] at h0
    simpa using h0
  have hdiv : (9 : ℤ) ∣ a - 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [hcast]; ring)
  obtain ⟨k,hk⟩ := hdiv
  have ha' : a = 3+9*k := by omega
  have hc := v.comm 1 0
  change v.f 1 ≫ P9.complex.d 1 0 = P6.complex.d 1 0 ≫ v.f 0 at hc
  rw [ha,hb,P_d,P_d] at hc
  have hc' : mul b ≫ mul 9 = mul 6 ≫ mul a := hc
  rw [mul_comp,mul_comp] at hc'
  have hb' : 9*b = a*6 := by
    have h := congrArg (fun u : Z ⟶ Z => u 1) hc'
    change (9*b)*1 = (a*6)*1 at h
    simpa using h
  have hbk : b = 2+6*k := by omega
  exact ⟨k,ha.trans (congrArg mul ha'),hb.trans (congrArg mul hbk)⟩

/-- Every actual lift is exactly one member of the explicit family. -/
theorem lift_classification (v : P6.complex ⟶ P9.complex)
    (hv : v ≫ P9.π = P6.π ≫ (ChainComplex.single₀ C).map augMap) :
    ∃! k : ℤ, v = liftFamily k := by
  obtain ⟨k,h0,h1⟩ := lift_coefficients v hv
  have h : v = liftFamily k := by
    ext i : 1
    obtain (_ | _ | i) := i
    · exact h0
    · exact h1
    · exact (P_outside 6 (by decide) i).eq_of_src _ _
  refine ⟨k,h,?_⟩
  intro l hl
  have hh := congrArg (fun v : P6.complex ⟶ P9.complex => (v.f 0 : Z ⟶ Z) (1:ℤ)) (h.symm.trans hl)
  change (3+9*k)*1 = (3+9*l)*1 at hh
  omega

/-- The textbook explicit homotopy: only h_0 is nonzero, multiplication by k-l. -/
noncomputable def homotopyComponent (k l : ℤ) (i j : ℕ) :
    P6.complex.X i ⟶ P9.complex.X j :=
  match i,j with
  | 0,1 => mul (k-l)
  | _,_ => 0

noncomputable def liftsHomotopy (k l : ℤ) : Homotopy (liftFamily k) (liftFamily l) where
  hom := homotopyComponent k l
  zero i j w := by
    obtain (_ | i) := i <;> obtain (_ | _ | j) := j
    all_goals first | rfl | exact (w (by decide)).elim
  comm i := by
    obtain (_ | _ | i) := i
    · rw [dNext_nat, prevD_eq _ (w := show (ComplexShape.down ℕ).Rel 1 0 from by decide)]
      have hd : P6.complex.d 0 0 ≫ homotopyComponent k l 0 0 = 0 := by
        change (P6.complex.d 0 0 : Z ⟶ Z) ≫ (0 : Z ⟶ Z) = 0
        exact comp_zero
      simp only [hd]
      change mul (3+9*k) = (0 : Z ⟶ Z) + mul (k-l) ≫ mul 9 + mul (3+9*l)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ℤ at x
      change (3+9*k)*x = 0 + 9*((k-l)*x) + (3+9*l)*x
      ring
    · rw [dNext_nat, prevD_eq _ (w := show (ComplexShape.down ℕ).Rel 2 1 from by decide)]
      have hd : homotopyComponent k l 1 2 ≫ P9.complex.d 2 1 = 0 := by
        change (0 : Z ⟶ (0 : C)) ≫ (P9.complex.d 2 1 : (0 : C) ⟶ Z) = 0
        exact zero_comp
      simp only [Nat.reduceAdd, Nat.reduceSub, hd]
      change mul (2+6*k) = mul 6 ≫ mul (k-l) + (0 : Z ⟶ Z) + mul (2+6*l)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ℤ at x
      change (2+6*k)*x = (k-l)*(6*x) + 0 + (2+6*l)*x
      ring
    · exact (P_outside 6 (by decide) i).eq_of_src _ _

theorem homotopy_at_zero (k l : ℤ) : (liftsHomotopy k l).hom 0 1 = mul (k-l) := rfl

theorem homotopy_elsewhere (k l : ℤ) (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 1) :
    (liftsHomotopy k l).hom i j = 0 := by
  obtain (_ | i) := i <;> obtain (_ | _ | j) := j
  all_goals first | rfl | simp at h

noncomputable def allLiftsHomotopy (v w : P6.complex ⟶ P9.complex)
    (hv : v ≫ P9.π = P6.π ≫ (ChainComplex.single₀ C).map augMap)
    (hw : w ≫ P9.π = P6.π ≫ (ChainComplex.single₀ C).map augMap) :
    Homotopy v w := by
  let k := Classical.choose (lift_classification v hv).exists
  let l := Classical.choose (lift_classification w hw).exists
  have hk : v = liftFamily k := Classical.choose_spec (lift_classification v hv).exists
  have hl : w = liftFamily l := Classical.choose_spec (lift_classification w hw).exists
  exact hk.symm ▸ hl.symm ▸ liftsHomotopy k l

end MathLibrary.HomologicalAlgebra.CyclicSixNineLifts
