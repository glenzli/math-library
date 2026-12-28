import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace MathLibrary.HomologicalAlgebra.CyclicProductSplitting

abbrev C := ModuleCat ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev T (n : ℕ) := ModuleCat.of ℤ (ZMod n)

def intMul (k : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (k • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- A multiplication formula on residue representatives descends from
the actual cyclic integer cokernel precisely when the source relation
is killed. -/
theorem scaledZero (a b : ℕ) (k : ℤ) (h : (b:ℤ) ∣ k*(a:ℤ)) :
    (cyclicIntegerSequence a).f ≫ (intMul k ≫ (cyclicIntegerSequence b).g) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ℤ at x
  change ((k*((a:ℤ)*x) : ℤ) : ZMod b) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← mul_assoc]
  exact dvd_mul_of_dvd_left h x

noncomputable def scaled (a b : ℕ) (k : ℤ) (ha : a ≠ 0) (h : (b:ℤ) ∣ k*(a:ℤ)) :
    T a ⟶ T b := by
  let S := cyclicIntegerSequence a
  let hS := cyclicIntegerSequence_shortExact ha
  letI : Epi S.g := hS.epi_g
  exact hS.exact.desc (intMul k ≫ (cyclicIntegerSequence b).g) (scaledZero a b k h)

theorem scaled_representative (a b : ℕ) (k : ℤ) (ha : a ≠ 0)
    (h : (b:ℤ) ∣ k*(a:ℤ)) (x : ℤ) :
    scaled a b k ha h (x : ZMod a) = ((k*x:ℤ) : ZMod b) := by
  let S := cyclicIntegerSequence a
  let hS := cyclicIntegerSequence_shortExact ha
  letI : Epi S.g := hS.epi_g
  have hh := hS.exact.g_desc (intMul k ≫ (cyclicIntegerSequence b).g) (scaledZero a b k h)
  exact congrArg (fun f : Z ⟶ T b => f.hom x) hh

variable (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)

/-- [x]_m↦[n x]_{mn}; the modulus relation is explicitly killed. -/
noncomputable def incl : T m ⟶ T (m*n) :=
  scaled m (m*n) n hm ⟨1,by push_cast; ring⟩

theorem incl_apply (x : ℤ) : incl m n hm (x : ZMod m) = (((n:ℤ)*x:ℤ) : ZMod (m*n)) :=
  scaled_representative _ _ _ _ _ x

/-- The actual reduction [y]_{mn}↦[y]_n. -/
def reduction : T (m*n) ⟶ T n :=
  ModuleCat.ofHom (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toAddMonoidHom.toIntLinearMap

theorem reduction_apply (x : ℤ) :
    reduction m n (x : ZMod (m*n)) = (x : ZMod n) :=
  map_intCast (ZMod.castHom (dvd_mul_left n m) (ZMod n)) x

theorem reduction_surj : Function.Surjective (reduction m n) :=
  ZMod.castHom_surjective (dvd_mul_left n m)

include hn in
theorem incl_zero_iff (x : ZMod m) :
    incl m n hm x = 0 ↔ x = 0 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [incl_apply,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by exact_mod_cast hn)
    calc
      (n:ℤ)*z = ((m:ℤ)*n)*k := hk
      _ = (n:ℤ)*((m:ℤ)*k) := by ring
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [hk]
    ring

include hn in
theorem incl_injective : Function.Injective (incl m n hm) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (incl_zero_iff m n hm hn _).mp
  change (incl m n hm).hom (x-y) = 0
  rw [map_sub,show (incl m n hm).hom x = (incl m n hm).hom y from h,sub_self]

/-- Actual image equals actual kernel on the middle cyclic module. -/
theorem rowExact : Function.Exact (incl m n hm).hom (reduction m n).hom := by
  intro y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
  change reduction m n (z : ZMod (m*n)) = 0 ↔
    ∃ x : ZMod m, incl m n hm x = (z : ZMod (m*n))
  rw [reduction_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(k : ZMod m), (incl_apply m n hm k).trans
      (congrArg (fun z : ℤ => (z : ZMod (m*n))) hk.symm)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    rw [incl_apply] at hx
    have hy := congrArg (reduction m n) hx
    rw [reduction_apply,reduction_apply] at hy
    have hz : (z:ZMod n) = 0 := by
      rw [← hy,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz

/-- The actual categorical short exact sequence, including its endpoints. -/
noncomputable def row : ShortComplex C :=
  ShortComplex.mk (incl m n hm) (reduction m n) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (rowExact m n hm _).2 ⟨x,rfl⟩)

include hn in
theorem shortExact : (row m n hm).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (rowExact m n hm)
  mono_f := (ModuleCat.mono_iff_injective _).2 (incl_injective m n hm hn)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (reduction_surj m n)

/-- A candidate section [y]_n↦[m a y]_{mn} is an actual homomorphism
for any integer a, not just when it splits. -/
noncomputable def sectionCandidate (a : ℤ) : T n ⟶ T (m*n) :=
  scaled n (m*n) ((m:ℤ)*a) hn ⟨a,by push_cast; ring⟩

theorem sectionCandidate_apply (a x : ℤ) :
    sectionCandidate m n hn a (x : ZMod n) =
      ((((m:ℤ)*a)*x:ℤ) : ZMod (m*n)) :=
  scaled_representative _ _ _ _ _ x

theorem section_from_bezout (a b : ℤ) (h : (m:ℤ)*a + (n:ℤ)*b = 1) :
    sectionCandidate m n hn a ≫ reduction m n = 𝟙 (T n) := by
  have h1 : (((m:ℤ)*a:ℤ) : ZMod n) = 1 := by
    have hh := congrArg (fun x : ℤ => (x : ZMod n)) h
    push_cast at hh
    simpa using hh
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ZMod n at x
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  change reduction m n (sectionCandidate m n hn a (k : ZMod n)) = (k : ZMod n)
  rw [sectionCandidate_apply,reduction_apply,Int.cast_mul,h1,one_mul]

include hn in
/-- Conversely any genuine section is a Bézout witness: its value at
1 has representative z=m a due to the n-torsion, while z≡1 mod n. -/
theorem coprime_of_section (s : T n ⟶ T (m*n)) (hs : s ≫ reduction m n = 𝟙 (T n)) :
    Nat.Coprime m n := by
  let y : ZMod (m*n) := s.hom (1 : ZMod n)
  obtain ⟨z,hz'⟩ := ZMod.intCast_surjective y
  have hz : (z : ZMod (m*n)) = s.hom (1 : ZMod n) := hz'
  have hkill : (n:ℤ) • (1 : ZMod n) = 0 := by
    rw [zsmul_eq_mul,mul_one,Int.cast_natCast,ZMod.natCast_self]
  have h := congrArg s.hom hkill
  rw [map_smul,map_zero,← hz,zsmul_eq_mul,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  obtain ⟨a,ha⟩ := h
  have ha' : z=(m:ℤ)*a := by
    apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by exact_mod_cast hn)
    calc
      (n:ℤ)*z = ((m:ℤ)*n)*a := ha
      _ = (n:ℤ)*((m:ℤ)*a) := by ring
  have hr := congrArg (fun f : T n ⟶ T n => f.hom (1 : ZMod n)) hs
  change reduction m n (s.hom (1 : ZMod n)) = (1 : ZMod n) at hr
  rw [← hz,reduction_apply] at hr
  have hz1 : (n:ℤ) ∣ z-1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [hr,sub_self])
  obtain ⟨b,hb⟩ := hz1
  apply Nat.isCoprime_iff_coprime.mp
  exact ⟨a,-b,by rw [mul_comm a, mul_comm (-b)]; rw [mul_neg,← ha']; omega⟩

include hn in
/-- The exact general splitting criterion for these real cyclic rows. -/
theorem section_iff_coprime :
    (∃ s : T n ⟶ T (m*n), s ≫ reduction m n = 𝟙 (T n)) ↔ Nat.Coprime m n := by
  constructor
  · rintro ⟨s,hs⟩
    exact coprime_of_section m n hn s hs
  · intro h
    obtain ⟨a,b,hab⟩ := h.isCoprime
    exact ⟨sectionCandidate m n hn a,section_from_bezout m n hn a b (by simpa [mul_comm] using hab)⟩

/-- Literal exercise: the concrete row and the concrete right inverse. -/
noncomputable abbrev concreteRow := row 3 2 (by decide)
noncomputable abbrev concreteSection := sectionCandidate 3 2 (by decide) 1

theorem concreteShortExact : concreteRow.ShortExact := shortExact 3 2 (by decide) (by decide)

theorem concrete_inclusion (x : ℤ) : concreteRow.f (x : ZMod 3) = ((2*x : ℤ) : ZMod 6) :=
  incl_apply 3 2 (by decide) x

theorem concrete_reduction (x : ℤ) : concreteRow.g (x : ZMod 6) = (x : ZMod 2) :=
  reduction_apply 3 2 x

theorem concrete_section (x : ℤ) : concreteSection (x : ZMod 2) = ((3*x : ℤ) : ZMod 6) :=
  sectionCandidate_apply 3 2 (by decide) 1 x

theorem concrete_right_inverse : concreteSection ≫ concreteRow.g = 𝟙 (T 2) :=
  section_from_bezout 3 2 (by decide) 1 (-1) (by decide)

theorem concrete_kernel_classes (y : ZMod 6) :
    concreteRow.g y = 0 ↔ y = 0 ∨ y = 2 ∨ y = 4 := by
  change (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) y = 0 ↔ _
  decide +revert

theorem concrete_image_classes (y : ZMod 6) :
    (∃ x : ZMod 3, concreteRow.f x = y) ↔ y = 0 ∨ y = 2 ∨ y = 4 :=
  ((rowExact 3 2 (by decide)) y).symm.trans (concrete_kernel_classes y)

/-- The section is actually a splitting of the true short exact sequence. -/
noncomputable def concreteSplitting : concreteRow.Splitting :=
  ShortComplex.Splitting.ofExactOfSection concreteRow concreteShortExact.exact
    concreteSection concrete_right_inverse concreteShortExact.mono_f

end MathLibrary.HomologicalAlgebra.CyclicProductSplitting
