import MathLibrary.HomologicalAlgebra.CyclicInjectiveResolution
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic

/-!
# The injective horseshoe of the nonsplit cyclic extension (Exercise 30.1)
The explicit middle resolution has two terms (ℚ/ℤ)² and differential
(x,y) ↦ (2x-y,2y). Its end terms are the genuine two-term rational
injective resolutions of ℤ/2. The short exact sequence splits in each
degree but no compatible chain-level projection can have a section.
-/

namespace MathLibrary.HomologicalAlgebra.CyclicHorseshoeNonSplit

open CategoryTheory CategoryTheory.Limits ZeroObject

noncomputable section

local notation "RatModInt" => AddCircle (1 : ℚ)
local instance : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩

abbrev A := ModuleCat.of ℤ (ZMod 2)
abbrev B := ModuleCat.of ℤ (ZMod 4)
abbrev I := ModuleCat.of ℤ RatModInt
abbrev P := ModuleCat.of ℤ (RatModInt × RatModInt)

local instance : Injective I := ratModInt_injective

/-- Reduction modulo two. -/
def reduction : B ⟶ A :=
  ModuleCat.ofHom ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap)

theorem reduction_intCast (a : ℤ) : reduction.hom (a : ZMod 4) = (a : ZMod 2) := by
  exact map_intCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) a

/-- The injection Z/2→Z/4 sends 1 to 2. -/
def inclusion : A ⟶ B :=
  ModuleCat.ofHom (ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩).toIntLinearMap

theorem inclusion_intCast (a : ℤ) : inclusion.hom (a : ZMod 2) = (a : ZMod 4) * 2 := by
  change ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩ ((a : ℤ) : ZMod 2) = _
  rw [ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul]

theorem inclusion_two_zero : inclusion ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ZMod 2 at x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  change reduction.hom (inclusion.hom (a : ZMod 2)) = 0
  rw [inclusion_intCast]
  rw [← Int.cast_ofNat (R := ZMod 4) (n := 2), ← Int.cast_mul, reduction_intCast]
  rw [Int.cast_mul]
  have h : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h,mul_zero]

def coefficientSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk inclusion reduction inclusion_two_zero

theorem coefficientSequence_shortExact : coefficientSequence.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change ZMod 4 at x
    change reduction.hom x = 0 ↔ ∃ y : ZMod 2, inclusion.hom y = x
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
      rw [reduction_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      obtain ⟨b,hb⟩ := hx
      refine ⟨(b : ZMod 2), ?_⟩
      rw [inclusion_intCast, hb, Int.cast_mul]
      ring
    · rintro ⟨y,rfl⟩
      exact congrArg (fun φ : A ⟶ A => φ.hom y) inclusion_two_zero
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective inclusion.hom
    intro x y h
    change ZMod 2 at x y
    have h0 : inclusion.hom (0 : ZMod 2) = 0 := map_zero _
    have h1 : inclusion.hom (1 : ZMod 2) = 2 := by
      simpa using inclusion_intCast 1
    fin_cases x <;> fin_cases y
    · rfl
    · change inclusion.hom (0 : ZMod 2) = inclusion.hom (1 : ZMod 2) at h
      rw [h0,h1] at h
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) h)
    · change inclusion.hom (1 : ZMod 2) = inclusion.hom (0 : ZMod 2) at h
      rw [h1,h0] at h
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) h)
    · rfl
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective reduction.hom
    intro x
    change ZMod 2 at x
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(a : ZMod 4),reduction_intCast _⟩

/-- No genuine additive section exists. A lift of 1 modulo two has odd
representative modulo four, hence is not killed by multiplication by two. -/
theorem no_coefficient_section (s : A ⟶ B) (h : s ≫ reduction = 𝟙 A) : False := by
  have h1 : reduction.hom (s.hom 1) = 1 :=
    congrArg (fun f : A ⟶ A => f.hom 1) h
  have h2 : (2 : ℤ) • (s.hom 1) = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (show ZMod 4 from s.hom (1 : ZMod 2))
  have ha' : (a : ZMod 4) = s.hom (1 : ZMod 2) := ha
  have h1' : reduction.hom (a : ZMod 4) = (1 : ZMod 2) :=
    (congrArg (fun x : ZMod 4 => reduction.hom x) ha').trans h1
  rw [reduction_intCast] at h1'
  have h2' : (2 : ℤ) • (a : ZMod 4) = 0 :=
    (congrArg (fun x : ZMod 4 => (2 : ℤ) • x) ha').trans h2
  rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2'
  have hd : (2 : ℤ) ∣ a := by omega
  have h0 : (a : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  exact one_ne_zero (h1'.symm.trans h0)

/-- ℚ/ℤ×ℚ/ℤ is genuinely injective: extend the two coordinate maps. -/
theorem pair_injective : Injective P := by
  constructor
  intro X Y g f hf
  let fst : P ⟶ I := ModuleCat.ofHom (LinearMap.fst ℤ RatModInt RatModInt)
  let snd : P ⟶ I := ModuleCat.ofHom (LinearMap.snd ℤ RatModInt RatModInt)
  let L := Injective.factorThru (g ≫ fst) f
  let R := Injective.factorThru (g ≫ snd) f
  refine ⟨ModuleCat.ofHom (L.hom.prod R.hom), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact congrArg (fun φ : X ⟶ I => φ.hom x) (Injective.comp_factorThru (g ≫ fst) f)
  · exact congrArg (fun φ : X ⟶ I => φ.hom x) (Injective.comp_factorThru (g ≫ snd) f)

def two : I ⟶ I := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

def pairD : P ⟶ P :=
  ModuleCat.ofHom (((2 : ℤ) • LinearMap.fst ℤ RatModInt RatModInt -
    LinearMap.snd ℤ RatModInt RatModInt).prod
      ((2 : ℤ) • LinearMap.snd ℤ RatModInt RatModInt))

theorem pairD_apply (x y : RatModInt) :
    pairD.hom (x,y) = ((2 : ℤ) • x-y, (2 : ℤ) • y) := by
  rfl

def pairIn : I ⟶ P :=
  ModuleCat.ofHom ((LinearMap.id : RatModInt →ₗ[ℤ] RatModInt).prod 0)

def pairOut : P ⟶ I :=
  ModuleCat.ofHom (LinearMap.snd ℤ RatModInt RatModInt)

def pairRetract : P ⟶ I :=
  ModuleCat.ofHom (LinearMap.fst ℤ RatModInt RatModInt)

def pairSection : I ⟶ P :=
  ModuleCat.ofHom ((0 : RatModInt →ₗ[ℤ] RatModInt).prod LinearMap.id)

theorem pairIn_retract : pairIn ≫ pairRetract = 𝟙 I := by ext; rfl
theorem pairSection_out : pairSection ≫ pairOut = 𝟙 I := by ext; rfl

theorem pairIn_comm : pairIn ≫ pairD = two ≫ pairIn := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((2 : ℤ) • x - 0, (2 : ℤ) • (0 : RatModInt)) = ((2 : ℤ) • x, 0)
  simp

theorem pairOut_comm : pairD ≫ pairOut = pairOut ≫ two := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def midInc : B ⟶ P :=
  ModuleCat.ofHom ((rationalCyclicInclusion 4 (by decide)).hom.prod
    ((reduction ≫ rationalCyclicInclusion 2 (by decide)).hom))

theorem midInc_intCast (a : ℤ) :
    midInc.hom (a : ZMod 4) =
      ((((a : ℚ)/4 : ℚ) : RatModInt), (((a : ℚ)/2 : ℚ) : RatModInt)) := by
  change ((rationalCyclicInclusion 4 (by decide)).hom (a : ZMod 4),
    (rationalCyclicInclusion 2 (by decide)).hom (reduction.hom (a : ZMod 4))) = _
  rw [reduction_intCast, rationalCyclicInclusion_intCast, rationalCyclicInclusion_intCast]
  norm_num

theorem midInc_snd (b : ZMod 4) : (midInc.hom b).2 = (2 : ℤ) • (midInc.hom b).1 := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective b
  rw [midInc_intCast]
  change (((a : ℚ)/2 : ℚ) : RatModInt) = (2 : ℤ) • (((a : ℚ)/4 : ℚ) : RatModInt)
  rw [← AddCircle.coe_zsmul]
  congr 1
  ring

theorem midInc_killed (b : ZMod 4) : pairD.hom (midInc.hom b) = 0 := by
  rcases h : midInc.hom b with ⟨x,y⟩
  have hy := midInc_snd b
  rw [h] at hy
  change y = (2 : ℤ) • x at hy
  have hz : (4 : ℤ) • x = 0 := by
    have hx : x = (rationalCyclicInclusion 4 (by decide)).hom b := congrArg Prod.fst h.symm
    rw [hx]
    exact congrArg (fun f => f.hom b) (rationalCyclicInjectiveSequence 4 (by decide)).zero
  rw [pairD_apply]
  change ((2 : ℤ) • x-y, (2 : ℤ) • y) = (0,0)
  rw [hy, sub_self, smul_smul]
  exact Prod.ext rfl hz

def middleSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk midInc pairD (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact midInc_killed)

theorem middleSequence_shortExact : middleSequence.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro z
    change pairD.hom z = 0 ↔ ∃ b : ZMod 4, midInc.hom b = z
    constructor
    · intro hz
      rw [show z = (z.1,z.2) from Prod.eta z, pairD_apply] at hz
      have hx : z.2 = (2 : ℤ) • z.1 := by
        have h := congrArg Prod.fst hz
        change (2 : ℤ) • z.1-z.2=0 at h
        exact (sub_eq_zero.mp h).symm
      have hy : (4 : ℤ) • z.1 = 0 := by
        have h := congrArg Prod.snd hz
        change (2 : ℤ) • z.2=0 at h
        rwa [hx,smul_smul] at h
      have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        (rationalCyclicInjectiveSequence 4 (by decide))).mp
          (rationalCyclicInjectiveSequence_shortExact 4 (by decide)).exact
      obtain ⟨b,hb⟩ := (he z.1).mp hy
      have hb' : (midInc.hom b).1 = z.1 := hb
      refine ⟨b, Prod.ext hb' ?_⟩
      rw [midInc_snd, hb',hx]
    · rintro ⟨b,rfl⟩
      exact midInc_killed b
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    have hinj := (rationalCyclicInjectiveSequence_shortExact 4 (by decide)).moduleCat_injective_f
    exact hinj (congrArg Prod.fst h)
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    let y : RatModInt := DivisibleBy.div z.2 (2 : ℤ)
    let x : RatModInt := DivisibleBy.div (z.1+y) (2 : ℤ)
    have hy : (2 : ℤ) • y = z.2 := DivisibleBy.div_cancel _ (by decide)
    have hx : (2 : ℤ) • x = z.1+y := DivisibleBy.div_cancel _ (by decide)
    refine ⟨(x,y), ?_⟩
    change pairD.hom (x,y) = z
    rw [pairD_apply]
    exact Prod.ext (by change (2 : ℤ) • x-y=z.1; rw [hx]; abel) hy

/-- The middle two-term complex in the horseshoe. -/
def midObjects : ℕ → ModuleCat.{0} ℤ
  | 0 | 1 => P
  | _ + 2 => 0

def midDifferential : ∀ i, midObjects i ⟶ midObjects (i+1)
  | 0 => pairD
  | _ + 1 => 0

def midComplex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of midObjects midDifferential (by
    intro i
    cases i <;> simp [midDifferential])

/-- A genuine injective resolution of the middle coefficient object. -/
def midResolution : InjectiveResolution B := by
  let S := middleSequence
  let hS := middleSequence_shortExact
  let K := midComplex
  have hd : K.d 0 1 = S.g := rfl
  have hinc : S.f ≫ K.d 0 1 = 0 := by
    rw [hd]
    exact S.zero
  let i := (CochainComplex.fromSingle₀Equiv K S.X₁).symm ⟨S.f,hinc⟩
  have hi : i.f 0 = S.f := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  refine { cocomplex := K, injective := ?_, ι := i, quasiIso := ⟨?_⟩ }
  · intro k
    obtain (_ | _ | k) := k
    · exact pair_injective
    · exact pair_injective
    · change Injective (0 : ModuleCat.{0} ℤ)
      infer_instance
  · intro k
    cases k with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · dsimp
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hS.exact,hS.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 S.X₁) ≫ S.f = i.f 0 ≫ (𝟙 S.X₂)
            rw [hi, Category.id_comp]
            exact (Category.comp_id S.f).symm)
          (by
            change (𝟙 S.X₂) ≫ S.g = K.d 0 1 ≫ (𝟙 S.X₃)
            rw [hd, Category.id_comp]
            exact (Category.comp_id S.g).symm)
      all_goals rfl
    | succ k =>
      refine (quasiIsoAt_iff_exactAt i (k+1) (CochainComplex.exactAt_succ_single_obj S.X₁ k)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K k (k+1) (k+2) (by simp) (by simp)]
      cases k with
      | zero =>
        have hzero : K.d 1 2 = 0 := rfl
        refine (ShortComplex.exact_iff_epi (S := K.sc' 0 1 2) hzero).2 ?_
        change Epi (K.d 0 1)
        rw [hd]
        exact hS.epi_g
      | succ k =>
        apply ShortComplex.exact_of_isZero_X₂
        change IsZero (0 : ModuleCat.{0} ℤ)
        exact isZero_zero _

theorem midResolution_aug : midResolution.ι.f 0 = midInc :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

abbrev endResolution := rationalCyclicInjectiveResolution 2 (by decide)

theorem end_aug : endResolution.ι.f 0 = rationalCyclicInclusion 2 (by decide) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem leftAugComm :
    inclusion ≫ midInc = rationalCyclicInclusion 2 (by decide) ≫ pairIn := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (show ZMod 2 from x)
  have ha' : (a : ZMod 2) = x := ha
  rw [← ha']
  change midInc.hom (inclusion.hom (a : ZMod 2)) = ((rationalCyclicInclusion 2 (by decide)).hom (a : ZMod 2),0)
  rw [inclusion_intCast, ← Int.cast_ofNat (R := ZMod 4) (n := 2), ← Int.cast_mul,
    midInc_intCast, rationalCyclicInclusion_intCast]
  apply Prod.ext
  · change ((((a*2 : ℤ) : ℚ)/4 : ℚ) : RatModInt) = (((a : ℚ)/2 : ℚ) : RatModInt)
    congr 1
    push_cast
    ring
  · change ((((a*2 : ℤ) : ℚ)/2 : ℚ) : RatModInt) = 0
    have h : (((a*2 : ℤ) : ℚ)/2 : ℚ) = a := by push_cast; ring
    rw [h]
    rw [show (a : ℚ) = a • (1 : ℚ) by simp [zsmul_eq_mul],
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

theorem rightAugComm :
    midInc ≫ pairOut = reduction ≫ rationalCyclicInclusion 2 (by decide) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The actual chain inclusion between the end and middle resolutions. -/
def complexIn : endResolution.cocomplex ⟶ midResolution.cocomplex where
  f
    | 0 | 1 => pairIn
    | _ + 2 => 0
  comm' i j hij := by
    change i+1=j at hij
    subst j
    obtain (_ | _ | i) := i
    · exact pairIn_comm
    · change pairIn ≫ (0 : P ⟶ 0) = (0 : I ⟶ 0) ≫ 0
      simp
    · exact (isZero_zero (ModuleCat.{0} ℤ)).eq_of_tgt _ _

/-- The actual chain projection between middle and end resolutions. -/
def complexOut : midResolution.cocomplex ⟶ endResolution.cocomplex where
  f
    | 0 | 1 => pairOut
    | _ + 2 => 0
  comm' i j hij := by
    change i+1=j at hij
    subst j
    obtain (_ | _ | i) := i
    · exact pairOut_comm
    · change pairOut ≫ (0 : I ⟶ 0) = (0 : P ⟶ 0) ≫ 0
      simp
    · exact (isZero_zero (ModuleCat.{0} ℤ)).eq_of_tgt _ _

/-- The two chain maps really lift the given coefficient arrows. -/
theorem complexIn_aug :
    endResolution.ι ≫ complexIn =
      (CochainComplex.single₀ (ModuleCat.{0} ℤ)).map inclusion ≫ midResolution.ι := by
  apply (CochainComplex.fromSingle₀Equiv midResolution.cocomplex A).injective
  apply Subtype.ext
  change endResolution.ι.f 0 ≫ pairIn = inclusion ≫ midResolution.ι.f 0
  rw [end_aug, midResolution_aug]
  exact leftAugComm.symm

theorem complexOut_aug :
    midResolution.ι ≫ complexOut =
      (CochainComplex.single₀ (ModuleCat.{0} ℤ)).map reduction ≫ endResolution.ι := by
  apply (CochainComplex.fromSingle₀Equiv endResolution.cocomplex B).injective
  apply Subtype.ext
  change midResolution.ι.f 0 ≫ pairOut = reduction ≫ endResolution.ι.f 0
  rw [midResolution_aug, end_aug]
  exact rightAugComm

def horseshoeSequence : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk complexIn complexOut (by
    ext i : 1
    obtain (_ | _ | i) := i <;> rfl)

/-- Actual degreewise splitting; the left and right end terms are injective. -/
def degreeSplitting (i : ℕ) :
    (horseshoeSequence.map (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) i)).Splitting := by
  obtain (_ | _ | i) := i
  · refine {
      r := pairRetract
      s := pairSection
      f_r := pairIn_retract
      s_g := pairSection_out
      id := ?_ }
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((x.1,0) + (0,x.2) : RatModInt×RatModInt) = x
    simp
  · refine {
      r := pairRetract
      s := pairSection
      f_r := pairIn_retract
      s_g := pairSection_out
      id := ?_ }
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((x.1,0) + (0,x.2) : RatModInt×RatModInt) = x
    simp
  · refine { r := 0, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    all_goals
      exact (isZero_zero (ModuleCat.{0} ℤ)).eq_of_tgt _ _

theorem horseshoe_shortExact : horseshoeSequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact (degreeSplitting i).shortExact

/-- The canonical H⁰ comparison for any injective resolution. -/
def augmentationH0 {X : ModuleCat.{0} ℤ} (J : InjectiveResolution X) :
    X ≅ J.cocomplex.homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso _ _ X).symm ≪≫
    isoOfQuasiIsoAt J.ι 0

theorem augmentationH0_natural {X Y : ModuleCat.{0} ℤ}
    (J : InjectiveResolution X) (K : InjectiveResolution Y) (f : X ⟶ Y)
    (g : J.cocomplex ⟶ K.cocomplex)
    (hg : J.ι ≫ g = (CochainComplex.single₀ (ModuleCat.{0} ℤ)).map f ≫ K.ι) :
    (augmentationH0 J).hom ≫ HomologicalComplex.homologyMap g 0 =
      f ≫ (augmentationH0 K).hom := by
  change ((HomologicalComplex.singleObjHomologySelfIso _ _ X).inv ≫
      HomologicalComplex.homologyMap J.ι 0) ≫ HomologicalComplex.homologyMap g 0 =
    f ≫ ((HomologicalComplex.singleObjHomologySelfIso _ _ Y).inv ≫
      HomologicalComplex.homologyMap K.ι 0)
  rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, hg,
    HomologicalComplex.homologyMap_comp, ← Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_inv_naturality, Category.assoc]

/-- The no-chain-splitting assertion is independent of the chosen injective
resolutions: ANY compatible chain-level section would give a section of the
original (nonsplit) coefficient reduction via true H⁰. -/
theorem no_chain_section_any_resolutions
    (JB : InjectiveResolution B) (JA : InjectiveResolution A)
    (g : JB.cocomplex ⟶ JA.cocomplex)
    (hg : JB.ι ≫ g = (CochainComplex.single₀ (ModuleCat.{0} ℤ)).map reduction ≫ JA.ι)
    (s : JA.cocomplex ⟶ JB.cocomplex) (hs : s ≫ g = 𝟙 _) : False := by
  let eB := augmentationH0 JB
  let eA := augmentationH0 JA
  let t := eA.hom ≫ HomologicalComplex.homologyMap s 0 ≫ eB.inv
  have hNat : eB.hom ≫ HomologicalComplex.homologyMap g 0 = reduction ≫ eA.hom :=
    augmentationH0_natural JB JA reduction g hg
  apply no_coefficient_section t
  apply (cancel_mono eA.hom).mp
  simp only [t, Category.assoc, ← hNat, Iso.inv_hom_id_assoc,
    ← HomologicalComplex.homologyMap_comp, hs, HomologicalComplex.homologyMap_id,
    Category.comp_id, Category.id_comp]

/-- In particular the actual constructed horseshoe is short exact and
splits degreewise, but no splitting of the short complex of resolutions exists. -/
theorem horseshoe_not_split : ¬ Nonempty horseshoeSequence.Splitting := by
  rintro ⟨s⟩
  exact no_chain_section_any_resolutions midResolution endResolution complexOut
    complexOut_aug s.s s.s_g

end

end MathLibrary.HomologicalAlgebra.CyclicHorseshoeNonSplit
