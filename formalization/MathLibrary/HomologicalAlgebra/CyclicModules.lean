import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject

namespace MathLibrary.HomologicalAlgebra

/-- Evaluating at the residue of 1 identifies integral linear maps out of a
cyclic module with the elements of the target annihilated by the modulus. -/
noncomputable def zmod_hom_torsion (B : ModuleCat ℤ) (m : ℕ) :
    (ModuleCat.of ℤ (ZMod m) ⟶ B) ≃+ ((m : ℤ) • AddMonoidHom.id B).ker := by
  have hkill : (m : ℤ) • (1 : ZMod m) = 0 := by
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
  let ev : (ModuleCat.of ℤ (ZMod m) ⟶ B) →+ ((m : ℤ) • AddMonoidHom.id B).ker :=
    { toFun := fun f => ⟨f.hom 1, by
        change (m : ℤ) • f.hom 1 = 0
        calc
          (m : ℤ) • f.hom 1 = f.hom ((m : ℤ) • (1 : ZMod m)) :=
            (map_zsmul f.hom.toAddMonoidHom (m : ℤ) 1).symm
          _ = 0 := by rw [hkill, map_zero]⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hcast (f : ModuleCat.of ℤ (ZMod m) ⟶ B) (a : ℤ) :
      f.hom (a : ZMod m) = a • f.hom 1 := by
    calc
      f.hom (a : ZMod m) = f.hom (a • (1 : ZMod m)) := by rw [zsmul_eq_mul, mul_one]
      _ = a • f.hom 1 := map_zsmul f.hom.toAddMonoidHom _ _
  refine AddEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f g h
    have hfg : f.hom 1 = g.hom 1 := congrArg Subtype.val h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [hcast f, hcast g, hfg]
  · intro b
    let f := ZMod.lift m ⟨zmultiplesHom B b.val, b.property⟩
    let l : ZMod m →ₗ[ℤ] B :=
      { f with
        map_smul' := fun a x =>
          (map_zsmul f a x).trans (int_smul_eq_zsmul B.isModule a (f x)).symm }
    refine ⟨ModuleCat.ofHom l, ?_⟩
    apply Subtype.ext
    change f 1 = b.val
    rw [show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp]
    change ZMod.lift m ⟨zmultiplesHom B b.val, b.property⟩ ((1 : ℤ) : ZMod m) = b.val
    rw [ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

set_option maxHeartbeats 800000 in
/-- For arbitrary integral coefficients `B`, first Ext out of the cyclic module
is the additive cokernel of multiplication by the modulus on `B`. The chosen
coordinate is the value on `1` in the degree-one term of the explicit resolution. -/
noncomputable def zmod_ext_one_cokernel (B : ModuleCat ℤ) {m : ℕ} (hm : m ≠ 0) :
    Abelian.Ext (ModuleCat.of ℤ (ZMod m)) B 1 ≃+
      (B ⧸ ((m : ℤ) • AddMonoidHom.id B).range) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  let P := twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hm)
  have hd21 : P.complex.d 2 1 = 0 := rfl
  have hd10 : P.complex.d 1 0 = S.f := rfl
  let ev : (ModuleCat.of ℤ ℤ ⟶ B) ≃+ B :=
    ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ B).toAddEquiv
  have ann (f : P.complex.X 1 ⟶ B) : P.complex.d 2 1 ≫ f = 0 := by
    rw [hd21, zero_comp]
  let δ : B →+ Abelian.Ext S.X₃ B 1 :=
    { toFun := fun b => P.extMk (n := 1) (ev.symm b) 2 rfl (ann _)
      map_zero' := by
        change P.extMk (n := 1) (ev.symm 0) 2 rfl (ann _) = 0
        simp only [map_zero]
        exact P.extMk_zero (Y := B) (n := 1) 2 rfl
      map_add' := by
        intro x y
        change P.extMk (n := 1) (ev.symm (x + y)) 2 rfl (ann _) = _
        simp only [map_add]
        exact (P.add_extMk (n := 1) (ev.symm x) (ev.symm y) 2 rfl (ann _) (ann _)).symm }
  have hδ : Function.Surjective δ := by
    intro e
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e 2 rfl
    refine ⟨ev f, ?_⟩
    change P.extMk (n := 1) (ev.symm (ev f)) 2 rfl (ann _) = P.extMk f 2 rfl hf
    simp
  have hcomp (f : P.complex.X 0 ⟶ B) :
      ev (P.complex.d 1 0 ≫ f) = (m : ℤ) • ev f := by
    rw [hd10]
    let f₀ : ModuleCat.of ℤ ℤ ⟶ B := f
    change f₀.hom ((m : ℤ) • (1 : ℤ)) = (m : ℤ) • f₀.hom 1
    exact map_zsmul f₀.hom.toAddMonoidHom (m : ℤ) (1 : ℤ)
  have hker : (((m : ℤ) • AddMonoidHom.id B).range) = δ.ker := by
    ext b
    change (∃ a : B, (m : ℤ) • a = b) ↔ δ b = 0
    have hz : δ b = 0 ↔
        ∃ f : P.complex.X 0 ⟶ B, P.complex.d 1 0 ≫ f = ev.symm b :=
      P.extMk_eq_zero_iff (n := 1) (ev.symm b) 2 rfl (ann _) 0 rfl
    rw [hz]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨ev.symm a, ev.injective ?_⟩
      calc
        ev (P.complex.d 1 0 ≫ ev.symm a) = (m : ℤ) • ev (ev.symm a) := hcomp (ev.symm a)
        _ = ev (ev.symm b) := by rw [ev.apply_symm_apply, ev.apply_symm_apply, ha]
    · rintro ⟨f, hf⟩
      refine ⟨ev f, ?_⟩
      calc
        (m : ℤ) • ev f = ev (P.complex.d 1 0 ≫ f) := (hcomp f).symm
        _ = ev (ev.symm b) := congrArg (fun g : P.complex.X 1 ⟶ B => ev g) hf
        _ = b := ev.apply_symm_apply b
  exact ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ)).symm

/-- The explicit cyclic sequence bounds the projective dimension by one, so
all Ext groups in degree at least two vanish for any integral coefficients. -/
theorem zmod_higher_ext_subsingleton (B : ModuleCat ℤ) {m i : ℕ}
    (hm : m ≠ 0) (hi : 2 ≤ i) : Subsingleton (Abelian.Ext (ModuleCat.of ℤ (ZMod m)) B i) := by
  let hS := cyclicIntegerSequence_shortExact hm
  letI : HasProjectiveDimensionLT (ModuleCat.of ℤ (ZMod m)) 2 :=
    (hS.hasProjectiveDimensionLT_X₃_iff 0
      (by change Projective (ModuleCat.of ℤ ℤ); infer_instance)).mpr
        (by change HasProjectiveDimensionLT (ModuleCat.of ℤ ℤ) 1; infer_instance)
  exact HasProjectiveDimensionLT.subsingleton _ 2 i hi B

private theorem modulus_dvd_mul_iff_div_gcd_dvd (m n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    (n : ℤ) ∣ (m : ℤ) * a ↔ ((n / m.gcd n : ℕ) : ℤ) ∣ a := by
  let g := m.gcd n
  let d := n / g
  have hg : (g : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hn)).ne'
  have hnd : (g : ℤ) * (d : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have h₁ : (n : ℤ) ∣ (m : ℤ) * a ↔ (n : ℤ) ∣ (g : ℤ) * a := by
    constructor
    · intro h
      change (n : ℤ) ∣ (m.gcd n : ℤ) * a
      rw [Nat.gcd_eq_gcd_ab m n]
      convert dvd_add (dvd_mul_of_dvd_left h (m.gcdA n))
        (show (n : ℤ) ∣ (n : ℤ) * (m.gcdB n * a) from dvd_mul_right _ _) using 1
      ring
    · intro h
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_left m n
      have hq' : (m : ℤ) = (g : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [hq']
      convert dvd_mul_of_dvd_left h (q : ℤ) using 1
      ring
  change (n : ℤ) ∣ (m : ℤ) * a ↔ (d : ℤ) ∣ a
  rw [h₁, ← hnd]
  exact mul_dvd_mul_iff_left hg

/-- The multiplication kernel on an integral cyclic module has its specified
cyclic coordinate. The map from `ZMod (gcd m n)` is induced by multiplying
integer representatives by `n / gcd m n`. -/
noncomputable def zmod_multiplication_kernel_gcd (m n : ℕ) (hn : n ≠ 0) :
    ZMod (m.gcd n) ≃+ LinearMap.ker ((m : ℤ) • (LinearMap.id : ZMod n →ₗ[ℤ] ZMod n)) := by
  let g := m.gcd n
  let d := n / g
  let L : ZMod n →ₗ[ℤ] ZMod n := (m : ℤ) • LinearMap.id
  have hnd : (g : ℤ) * (d : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hd : (d : ℤ) ≠ 0 := by
    intro hz
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    apply hn'
    rw [← hnd, hz, mul_zero]
  let f : ℤ →+ LinearMap.ker L :=
    { toFun := fun a => ⟨(((d : ℤ) * a : ℤ) : ZMod n), by
        change (m : ℤ) • (((d : ℤ) * a : ℤ) : ZMod n) = 0
        rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact (modulus_dvd_mul_iff_div_gcd_dvd m n hn _).2 (dvd_mul_right _ _)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro a b; apply Subtype.ext; simp [mul_add, Int.cast_add] }
  have hf : f (g : ℤ) = 0 := by
    apply Subtype.ext
    change (((d : ℤ) * (g : ℤ) : ℤ) : ZMod n) = 0
    rw [mul_comm, hnd, Int.cast_natCast, ZMod.natCast_self]
  let G := ZMod.lift g ⟨f, hf⟩
  have hsurj : Function.Surjective G := by
    intro x
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.val
    have hx := x.property
    change (m : ℤ) • x.val = 0 at hx
    rw [← ha, zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨b, hb⟩ := (modulus_dvd_mul_iff_div_gcd_dvd m n hn a).1 hx
    refine ⟨(b : ZMod g), ?_⟩
    change ZMod.lift g ⟨f, hf⟩ (b : ZMod g) = x
    rw [ZMod.lift_coe]
    apply Subtype.ext
    change (((d : ℤ) * b : ℤ) : ZMod n) = x.val
    rwa [hb] at ha
  have hzero (x : ZMod g) (hx : G x = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    change ZMod.lift g ⟨f, hf⟩ (a : ZMod g) = 0 at hx
    rw [ZMod.lift_coe] at hx
    have hdvd : (n : ℤ) ∣ (d : ℤ) * a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Subtype.val hx)
    rw [← hnd, mul_comm (g : ℤ) (d : ℤ)] at hdvd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((mul_dvd_mul_iff_left hd).1 hdvd)
  exact AddEquiv.ofBijective G ⟨fun x y hxy => sub_eq_zero.mp
    (hzero (x - y) (by rw [map_sub, hxy, sub_self])), hsurj⟩

/-- In the gcd coordinate, the residue of an integer a gives the class of
(n / gcd m n) times a inside the multiplication kernel. -/
theorem zmod_multiplication_kernel_gcd_intCast (m n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    (zmod_multiplication_kernel_gcd m n hn (a : ZMod (m.gcd n))).val =
      ((((n / m.gcd n : ℕ) : ℤ) * a : ℤ) : ZMod n) := by
  unfold zmod_multiplication_kernel_gcd
  simp only [AddEquiv.ofBijective_apply, ZMod.lift_coe]
  rfl

/-- Both the Hom group and the modular multiplication kernel use the value
on 1 as their cyclic coordinate. -/
noncomputable def zmod_hom_gcd (m n : ℕ) (hn : n ≠ 0) :
    (ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ (ZMod n)) ≃+ ZMod (m.gcd n) :=
  (zmod_hom_torsion (ModuleCat.of ℤ (ZMod n)) m).trans
    (zmod_multiplication_kernel_gcd m n hn).symm

/-- Modulo the image of multiplication by `m` in `ZMod n`, reduction to the
gcd modulus gives the quotient group's cyclic coordinate. -/
noncomputable def zmod_multiplication_cokernel_gcd (m n : ℕ) :
    (ZMod n ⧸ ((m : ℤ) • AddMonoidHom.id (ZMod n)).range) ≃+ ZMod (m.gcd n) := by
  let r := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n))
  have hr : Function.Surjective r.toAddMonoidHom := ZMod.ringHom_surjective r
  have hk : ((m : ℤ) • AddMonoidHom.id (ZMod n)).range = r.toAddMonoidHom.ker := by
    ext x
    change (∃ a : ZMod n, (m : ℤ) • a = x) ↔ r x = 0
    constructor
    · rintro ⟨a, rfl⟩
      rw [zsmul_eq_mul, map_mul, map_intCast]
      have hm : ((m : ℤ) : ZMod (m.gcd n)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast Nat.gcd_dvd_left m n)
      rw [hm, zero_mul]
    · intro hx
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      obtain ⟨b, hb⟩ := hx
      refine ⟨((m.gcdA n * b : ℤ) : ZMod n), ?_⟩
      have hrewrite : a = (m : ℤ) * (m.gcdA n * b) + (n : ℤ) * (m.gcdB n * b) := by
        rw [hb, Nat.gcd_eq_gcd_ab]
        ring
      have hz : ((n : ℤ) : ZMod n) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
      simp only [zsmul_eq_mul, hrewrite, Int.cast_add, Int.cast_mul, hz, zero_mul, add_zero]
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective r.toAddMonoidHom hr)

/-- Specializing the first Ext quotient to a cyclic coefficient module makes
the common gcd modulus explicit. -/
noncomputable def zmod_ext_one_gcd (m n : ℕ) (hm : m ≠ 0) :
    Abelian.Ext (ModuleCat.of ℤ (ZMod m)) (ModuleCat.of ℤ (ZMod n)) 1 ≃+ ZMod (m.gcd n) :=
  (zmod_ext_one_cokernel (ModuleCat.of ℤ (ZMod n)) hm).trans
    (zmod_multiplication_cokernel_gcd m n)

/-- In the second-variable derived tensor, the first Tor of any two
nonzero-modulus integral cyclic modules is the gcd cyclic group. -/
noncomputable def tor_one_zmod_gcd (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((Tor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ (ZMod m))
      ≃+ ZMod (m.gcd n) :=
  (tor_one_zmod_iso_kernel (ModuleCat.of ℤ (ZMod n)) hm).toLinearEquiv.toAddEquiv.trans
    ((ModuleCat.kernelIsoKer _).toLinearEquiv.toAddEquiv.trans
      (zmod_multiplication_kernel_gcd m n hn).symm)

/-- Deriving tensor in the first variable gives the same gcd group for two
cyclic integral modules, by its own cyclic resolution. -/
noncomputable def tor'_one_zmod_gcd (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ (ZMod m))
      ≃+ ZMod (m.gcd n) :=
  (tor'_one_zmod_iso_kernel (ModuleCat.of ℤ (ZMod m)) hn).toLinearEquiv.toAddEquiv.trans
    ((ModuleCat.kernelIsoKer _).toLinearEquiv.toAddEquiv.trans
      ((zmod_multiplication_kernel_gcd n m hm).symm.trans
        ((Nat.gcd_comm n m) ▸ AddEquiv.refl (ZMod (m.gcd n)))))

private theorem isZero_leftDerived_zmod_succ_succ (F : ModuleCat ℤ ⥤ ModuleCat ℤ) [F.Additive]
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsZero ((F.leftDerived (k + 2)).obj (ModuleCat.of ℤ (ZMod m))) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  let P := twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hm)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (k + 2))
  change IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology (k + 2))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero (F.obj (0 : ModuleCat ℤ))
  exact F.map_isZero (isZero_zero (ModuleCat ℤ))

/-- The second cyclic argument has a two-term projective resolution, so there
is no homology in degree at least two, with arbitrary first coefficient. -/
theorem isZero_tor_higher_zmod (B : ModuleCat ℤ) {m i : ℕ} (hm : m ≠ 0) (hi : 2 ≤ i) :
    IsZero (((Tor (ModuleCat ℤ) i).obj B).obj (ModuleCat.of ℤ (ZMod m))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  exact isZero_leftDerived_zmod_succ_succ (tensorLeft B) hm k

/-- The first cyclic argument also gives positive-degree vanishing above one
when it is the one resolved. -/
theorem isZero_tor'_higher_zmod (B : ModuleCat ℤ) {m i : ℕ} (hm : m ≠ 0) (hi : 2 ≤ i) :
    IsZero (((Tor' (ModuleCat ℤ) i).obj (ModuleCat.of ℤ (ZMod m))).obj B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  exact isZero_leftDerived_zmod_succ_succ (tensorRight B) hm k


/-- Computing the zeroth derived tensor on the cyclic free resolution gives
the cokernel of multiplication by the modulus. -/
private noncomputable def tor_zero_zmod_cokernel (B : ModuleCat ℤ) {m : ℕ} (hm : m ≠ 0) :
    (((Tor (ModuleCat ℤ) 0).obj B).obj (ModuleCat.of ℤ (ZMod m))) ≅
      cokernel ((m : ℤ) • 𝟙 B) := by
  let F := tensorLeft B
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  let P := twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hm)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let Q := K.sc' 1 0 0
  let e : K.sc 0 ≅ Q := K.isoSc' 1 0 0 (by simp [ComplexShape.prev]) (by simp)
  have hd : Q.f = F.map S.f := rfl
  have hg : Q.g = 0 := K.shape _ _ (by simp)
  have hunit : F.map S.f ≫ (ρ_ B).hom = (ρ_ B).hom ≫ ((m : ℤ) • 𝟙 B) := by
    change F.map ((m : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ (ρ_ B).hom = _
    rw [F.map_zsmul, F.map_id, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]
    rfl
  exact P.isoLeftDerivedObj F 0 ≪≫ (ShortComplex.homologyFunctor _).mapIso e ≪≫
    Q.asIsoHomologyι hg ≪≫ Q.opcyclesIsoCokernel ≪≫ cokernelIsoOfEq hd ≪≫
    cokernel.mapIso _ _ (ρ_ B) (ρ_ B) hunit

/-- The zeroth derived tensor of two integral cyclic modules is the quotient
by the image of multiplication, hence is the gcd cyclic group. -/
noncomputable def tor_zero_zmod_gcd (m n : ℕ) (hm : m ≠ 0) :
    (((Tor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ (ZMod m)))
      ≃+ ZMod (m.gcd n) :=
  ((tor_zero_zmod_cokernel (ModuleCat.of ℤ (ZMod n)) hm) ≪≫
    ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.toAddEquiv.trans
      (zmod_multiplication_cokernel_gcd m n)

end MathLibrary.HomologicalAlgebra
