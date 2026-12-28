import MathLibrary.HomologicalAlgebra.FieldCyclicCompletion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.TwoCellCyclicMixed

open CategoryTheory Limits
open MathLibrary.HomologicalAlgebra.FieldCyclicCompletion
noncomputable section
variable (k : Type*) [Field k]

/-- Actual mixed module with the e component in degree 0 and f in degree 1. -/
abbrev M (n : ℤ) := ↥(CZ k n) × ↥(CZ k (n-1))

def b0 (n : ℤ) : M k n →ₗ[k] M k (n-1) := 0
def B0 (n : ℤ) : M k n →ₗ[k] M k (n+1) where
  toFun x := (0,degreeCast k n ((n+1)-1) (by omega) x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem B0_apply (n : ℤ) (x : M k n) :
    B0 k n x = (0,degreeCast k n ((n+1)-1) (by omega) x.1) := rfl

theorem B_square (n : ℤ) : (B0 k (n+1)).comp (B0 k n) = 0 := by
  ext x <;> simp [B0_apply]

/-- The actual completed product of the actual mixed module. -/
abbrev FullNeg (n : ℤ) := ∀ j : ℕ, M k (n+2*(j:ℤ))
abbrev FullPer (n : ℤ) := ∀ j : ℤ, M k (n+2*j)
abbrev MN (n : ℤ) := NegChain k n × NegChain k (n-1)
abbrev MP (n : ℤ) := PerChain k n × PerChain k (n-1)

def splitNeg (n : ℤ) : FullNeg k n ≃ₗ[k] MN k n where
  toFun x := (fun j => (x j).1,
    fun j => degreeCast k _ _ (by ring : (n+2*(j:ℤ))-1 = n-1+2*(j:ℤ)) (x j).2)
  invFun y := fun j => (y.1 j,
    (degreeCast k _ _ (by ring : (n+2*(j:ℤ))-1 = n-1+2*(j:ℤ))).symm (y.2 j))
  left_inv x := by funext j; apply Prod.ext <;> simp
  right_inv y := by apply Prod.ext <;> funext j <;> simp
  map_add' x y := by apply Prod.ext <;> funext j <;> simp
  map_smul' r x := by apply Prod.ext <;> funext j <;> simp

def splitPer (n : ℤ) : FullPer k n ≃ₗ[k] MP k n where
  toFun x := (fun j => (x j).1,
    fun j => degreeCast k _ _ (by ring : (n+2*j)-1 = n-1+2*j) (x j).2)
  invFun y := fun j => (y.1 j,
    (degreeCast k _ _ (by ring : (n+2*j)-1 = n-1+2*j)).symm (y.2 j))
  left_inv x := by funext j; apply Prod.ext <;> simp
  right_inv y := by apply Prod.ext <;> funext j <;> simp
  map_add' x y := by apply Prod.ext <;> funext j <;> simp
  map_smul' r x := by apply Prod.ext <;> funext j <;> simp

theorem FullPer_lower_bound (n : ℤ) (x : FullPer k n) :
    ∃ l : ℤ, ∀ j : ℤ, j < l → x j = 0 := by
  refine ⟨min (-n) 0,?_⟩
  intro j hj
  have hj₁ := lt_of_lt_of_le hj (min_le_left _ _)
  have hj₂ := lt_of_lt_of_le hj (min_le_right _ _)
  have h1 : n+2*j ≠ 0 := by omega
  have h2 : n+2*j-1 ≠ 0 := by omega
  haveI := CZ_nonzero_degree k _ h1
  haveI := CZ_nonzero_degree k _ h2
  exact Subsingleton.elim _ _

def negCast (a b : ℤ) (h : a = b) : NegChain k a ≃ₗ[k] NegChain k b := by
  subst b
  exact LinearEquiv.refl k _

def perCast (a b : ℤ) (h : a = b) : PerChain k a ≃ₗ[k] PerChain k b := by
  subst b
  exact LinearEquiv.refl k _

theorem degreeCast_trans (a b c : ℤ) (hab : a=b) (hbc : b=c)
    (x : CZ k a) :
    degreeCast k b c hbc (degreeCast k a b hab x) = degreeCast k a c (hab.trans hbc) x := by
  subst b; subst c; rfl

theorem degreeCast_symm (a b : ℤ) (h : a=b) (x : CZ k b) :
    (degreeCast k a b h).symm x = degreeCast k b a h.symm x := by
  subst b; rfl

theorem negCast_apply (a b : ℤ) (h : a=b) (x : NegChain k a) (j : ℕ) :
    negCast k a b h x j = degreeCast k _ _ (by rw [h]) (x j) := by
  subst b; rfl

theorem perCast_apply (a b : ℤ) (h : a=b) (x : PerChain k a) (j : ℤ) :
    perCast k a b h x j = degreeCast k _ _ (by rw [h]) (x j) := by
  subst b; rfl

theorem degreeCast_reindex (n a b d : ℤ) (hab : a=b)
    (ha : n+2*a=d) (hb : n+2*b=d) (x : PerChain k n) :
    degreeCast k _ _ ha (x a) = degreeCast k _ _ hb (x b) := by
  subst b
  rfl

theorem negShift_one_first (n : ℤ) (x : NegChain k n) :
    negShift k n 1 x 0 = 0 := by
  have h := congrFun (negShift_compatible k n 1 x) (0:ℤ)
  change negShift k n 1 x 0 = perShift k n (1:ℤ) (negEmbed k n x) 0 at h
  rw [h,perShift_coeff,negEmbed_negative k n x _ (by omega),map_zero]

theorem negShift_one_next (n : ℤ) (x : NegChain k n) (j : ℕ) :
    negShift k n 1 x (j+1) =
      degreeCast k _ _ (by omega : n+2*(j:ℤ) = n-2+2*((j+1:ℕ):ℤ)) (x j) := by
  have h := congrFun (negShift_compatible k n 1 x) ((j+1:ℕ):ℤ)
  change negShift k n 1 x (j+1) =
    perShift k n (1:ℤ) (negEmbed k n x) ((j+1:ℕ):ℤ) at h
  rw [h,perShift_coeff]
  have hj : ((j+1:ℕ):ℤ)-1 = (j:ℤ) := by omega
  exact degreeCast_reindex k n (((j+1:ℕ):ℤ)-1) (j:ℤ) (n-2+2*((j+1:ℕ):ℤ)) hj
    (by omega) (by omega) (negEmbed k n x)

/-- Multiplication by u is the actual exponent shift from the preceding
completed product computation. -/
def negUB (i j : ℤ) (h : i-1=j) : NegChain k i →ₗ[k] NegChain k (j-1) :=
  (negCast k (i-2) (j-1) (by omega)).toLinearMap.comp (negShift k i 1)

def perUB (i j : ℤ) (h : i-1=j) : PerChain k i ≃ₗ[k] PerChain k (j-1) :=
  (perShift k i 1).trans (perCast k (i-2) (j-1) (by omega))

/-- Actual D=b+uB in the split coordinates: e goes to u f, f to zero. -/
def dNeg (i j : ℤ) (h : i-1=j) : MN k i →ₗ[k] MN k j where
  toFun x := (0,negUB k i j h x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def dPer (i j : ℤ) (h : i-1=j) : MP k i →ₗ[k] MP k j where
  toFun x := (0,perUB k i j h x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem dNeg_apply (i j : ℤ) (h : i-1=j) (x : MN k i) :
    dNeg k i j h x = (0,negUB k i j h x.1) := rfl

theorem dPer_apply (i j : ℤ) (h : i-1=j) (x : MP k i) :
    dPer k i j h x = (0,perUB k i j h x.1) := rfl

theorem squareNeg (i j l : ℤ) (h : i-1=j) (h' : j-1=l) :
    (dNeg k j l h').comp (dNeg k i j h) = 0 := by
  ext x <;> simp [dNeg_apply]

theorem squarePer (i j l : ℤ) (h : i-1=j) (h' : j-1=l) :
    (dPer k j l h').comp (dPer k i j h) = 0 := by
  ext x <;> simp [dPer_apply]

def fullDNeg (i j : ℤ) (h : i-1=j) : FullNeg k i →ₗ[k] FullNeg k j :=
  (splitNeg k j).symm.toLinearMap.comp ((dNeg k i j h).comp (splitNeg k i).toLinearMap)

def fullDPer (i j : ℤ) (h : i-1=j) : FullPer k i →ₗ[k] FullPer k j :=
  (splitPer k j).symm.toLinearMap.comp ((dPer k i j h).comp (splitPer k i).toLinearMap)

/-- Coordinatewise formula of the actual completed differential. -/
theorem fullDNeg_apply (i j : ℤ) (h : i-1=j) (x : FullNeg k i) (r : ℕ) :
    fullDNeg k i j h x r =
      (0,(degreeCast k _ _ (by ring : (j+2*(r:ℤ))-1 = j-1+2*(r:ℤ))).symm
        (negUB k i j h (fun t => (x t).1) r)) := rfl

theorem fullDPer_apply (i j : ℤ) (h : i-1=j) (x : FullPer k i) (r : ℤ) :
    fullDPer k i j h x r =
      (0,(degreeCast k _ _ (by ring : (j+2*r)-1 = j-1+2*r)).symm
        (perUB k i j h (fun t => (x t).1) r)) := rfl

def mixedCast (a b : ℤ) (h : a=b) : M k a ≃ₗ[k] M k b := by
  subst b; exact LinearEquiv.refl k _

theorem mixedCast_apply (a b : ℤ) (h : a=b) (x : M k a) :
    mixedCast k a b h x =
      (degreeCast k a b h x.1,degreeCast k (a-1) (b-1) (by rw [h]) x.2) := by
  subst b; rfl

theorem fullDNeg_first (i j : ℤ) (h : i-1=j) (x : FullNeg k i) :
    fullDNeg k i j h x 0 = 0 := by
  rw [fullDNeg_apply,negUB,LinearMap.comp_apply,LinearEquiv.coe_coe,negCast_apply]
  apply Prod.ext
  · rfl
  · have hh := negShift_one_first k i (fun t : ℕ => (x t).1)
    have hh' := congrArg (fun z : CZ k (i-2+2*((0:ℕ):ℤ)) =>
      (degreeCast k _ _ (by ring : (j+2*((0:ℕ):ℤ))-1 = j-1+2*((0:ℕ):ℤ))).symm
        (degreeCast k _ _ (by omega : i-2+2*((0:ℕ):ℤ) = j-1+2*((0:ℕ):ℤ)) z)) hh
    dsimp only at hh'
    change _ = 0
    refine hh'.trans ?_
    have hzero := (degreeCast k (i-2+2*((0:ℕ):ℤ)) (j-1+2*((0:ℕ):ℤ)) (by omega)).map_zero
    exact (congrArg ((degreeCast k ((j+2*((0:ℕ):ℤ))-1) (j-1+2*((0:ℕ):ℤ)) (by ring)).symm) hzero).trans
      ((degreeCast k ((j+2*((0:ℕ):ℤ))-1) (j-1+2*((0:ℕ):ℤ)) (by ring)).symm.map_zero)

theorem fullDNeg_next (i j : ℤ) (h : i-1=j) (x : FullNeg k i) (r : ℕ) :
    fullDNeg k i j h x (r+1) =
      mixedCast k _ _ (by omega : (i+2*(r:ℤ))+1 = j+2*((r+1:ℕ):ℤ))
        (B0 k (i+2*(r:ℤ)) (x r)) := by
  rw [fullDNeg_apply,negUB,LinearMap.comp_apply,LinearEquiv.coe_coe,negCast_apply,
    mixedCast_apply,B0_apply,map_zero,degreeCast_symm]
  apply Prod.ext
  · rfl
  · have hh := negShift_one_next k i (fun t : ℕ => (x t).1) r
    have hh' := congrArg (fun z : CZ k (i-2+2*((r+1:ℕ):ℤ)) =>
      degreeCast k _ _ (by ring : j-1+2*((r+1:ℕ):ℤ) = (j+2*((r+1:ℕ):ℤ))-1)
        (degreeCast k _ _ (by omega : i-2+2*((r+1:ℕ):ℤ) = j-1+2*((r+1:ℕ):ℤ)) z)) hh
    dsimp only at hh'
    simp only [degreeCast_trans] at hh' ⊢
    exact hh'

theorem fullDPer_layer (i j : ℤ) (h : i-1=j) (x : FullPer k i) (r : ℤ) :
    fullDPer k i j h x r =
      mixedCast k _ _ (by omega : i+2*(r-1)+1 = j+2*r)
        (B0 k (i+2*(r-1)) (x (r-1))) := by
  rw [fullDPer_apply,perUB,LinearEquiv.trans_apply,mixedCast_apply,B0_apply,map_zero,degreeCast_symm]
  apply Prod.ext
  · rfl
  · have hh := perCast_apply k (i-2) (j-1) (by omega) (perShift k i 1 (fun t : ℤ => (x t).1)) r
    have hh' := congrArg (fun z : CZ k (j-1+2*r) =>
      degreeCast k _ _ (by ring : j-1+2*r = j+2*r-1) z) hh
    have hp := perShift_coeff k i 1 r (fun t : ℤ => (x t).1)
    have hp' := congrArg (fun z : CZ k (i-2+2*r) =>
      degreeCast k _ _ (by ring : j-1+2*r = j+2*r-1)
        (degreeCast k _ _ (by omega : i-2+2*r = j-1+2*r) z)) hp
    dsimp only at hh' hp'
    simp only [degreeCast_trans] at hh' hp' ⊢
    refine hh'.trans (hp'.trans ?_)
    exact degreeCast_trans k _ _ _ _ _ _

theorem negShift_injective (n : ℤ) : Function.Injective (negShift k n 1) := by
  intro x y h
  apply negEmbed_injective k n
  apply (perShift k n 1).injective
  exact (negShift_compatible k n 1 x).symm.trans
    ((congrArg (negEmbed k _) h).trans (negShift_compatible k n 1 y))

theorem negUB_injective (i j : ℤ) (h : i-1=j) : Function.Injective (negUB k i j h) :=
  (negCast k (i-2) (j-1) (by omega)).injective.comp (negShift_injective k i)

theorem negUB_surj_except (n : ℤ) (hn : n ≠ 1) :
    Function.Surjective (negUB k (n+1) n (by omega)) := by
  by_cases h : ∃ j : ℕ, n-1 = -2*(j:ℤ)
  · obtain ⟨j,hj⟩ := h
    have hjpos : 0 < j := by omega
    have hs : n+1 = -2*((j-1:ℕ):ℤ) := by omega
    let e₁ := (negCast k (n+1) _ hs).trans (negIso k (j-1))
    let e₂ := (negCast k (n-1) _ hj).trans (negIso k j)
    letI := e₁.symm.finiteDimensional
    letI := e₂.symm.finiteDimensional
    have hd : Module.finrank k (NegChain k (n+1)) = Module.finrank k (NegChain k (n-1)) :=
      e₁.finrank_eq.trans e₂.finrank_eq.symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (negUB_injective k (n+1) n (by omega))
  · haveI := negZero k (n-1) h
    intro y
    exact ⟨0,Subsingleton.elim _ _⟩

def negObj (n : ℤ) : ModuleCat k := ModuleCat.of k (MN k n)
def perObj (n : ℤ) : ModuleCat k := ModuleCat.of k (MP k n)

def NegMixed : ChainComplex (ModuleCat k) ℤ where
  X := negObj k
  d i j := if h : i-1=j then ModuleCat.ofHom (dNeg k i j h) else 0
  shape i j h := dif_neg (by intro h'; apply h; change j+1=i; omega)
  d_comp_d' i j l hij hjl := by
    change j+1=i at hij
    change l+1=j at hjl
    rw [dif_pos (by omega : i-1=j),dif_pos (by omega : j-1=l)]
    change ModuleCat.ofHom ((dNeg k j l (by omega)).comp (dNeg k i j (by omega))) = 0
    rw [squareNeg]
    rfl

def PerMixed : ChainComplex (ModuleCat k) ℤ where
  X := perObj k
  d i j := if h : i-1=j then ModuleCat.ofHom (dPer k i j h) else 0
  shape i j h := dif_neg (by intro h'; apply h; change j+1=i; omega)
  d_comp_d' i j l hij hjl := by
    change j+1=i at hij
    change l+1=j at hjl
    rw [dif_pos (by omega : i-1=j),dif_pos (by omega : j-1=l)]
    change ModuleCat.ofHom ((dPer k j l (by omega)).comp (dPer k i j (by omega))) = 0
    rw [squarePer]
    rfl

theorem negMixed_d (i j : ℤ) (h : i-1=j) :
    (NegMixed k).d i j = ModuleCat.ofHom (dNeg k i j h) := dif_pos h

theorem perMixed_d (i j : ℤ) (h : i-1=j) :
    (PerMixed k).d i j = ModuleCat.ofHom (dPer k i j h) := dif_pos h

theorem negExact (n : ℤ) (hn : n ≠ 1) :
    LinearMap.range (dNeg k (n+1) n (by omega)) =
      LinearMap.ker (dNeg k n (n-1) rfl) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    simp [LinearMap.mem_ker,dNeg_apply]
  · intro hx
    have he : x.1 = 0 := by
      apply negUB_injective k n (n-1) rfl
      simpa [LinearMap.mem_ker,dNeg_apply] using hx
    obtain ⟨a,ha⟩ := negUB_surj_except k n hn x.2
    refine ⟨(a,0),?_⟩
    rw [dNeg_apply,ha]
    exact Prod.ext he.symm rfl

theorem perExact (n : ℤ) :
    LinearMap.range (dPer k (n+1) n (by omega)) =
      LinearMap.ker (dPer k n (n-1) rfl) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    simp [LinearMap.mem_ker,dPer_apply]
  · intro hx
    have he : x.1 = 0 := by
      apply (perUB k n (n-1) rfl).injective
      simpa [LinearMap.mem_ker,dPer_apply] using hx
    obtain ⟨a,ha⟩ := (perUB k (n+1) n (by omega)).surjective x.2
    refine ⟨(a,0),?_⟩
    rw [dPer_apply,ha]
    exact Prod.ext he.symm rfl

theorem negativeHomology_zero (n : ℤ) (hn : n ≠ 1) :
    IsZero ((NegMixed k).homology n) := by
  have hz : IsZero (((NegMixed k).sc' (n+1) n (n-1)).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range ((NegMixed k).d (n+1) n).hom =
      LinearMap.ker ((NegMixed k).d n (n-1)).hom
    rw [negMixed_d k (n+1) n (by omega),negMixed_d k n (n-1) rfl]
    exact negExact k n hn
  exact hz.of_iso ((NegMixed k).homologyIsoSc' (n+1) n (n-1) (by simp) (by simp))

theorem periodicHomology_zero (n : ℤ) :
    IsZero ((PerMixed k).homology n) := by
  have hz : IsZero (((PerMixed k).sc' (n+1) n (n-1)).homology) := by
    apply (ShortComplex.exact_iff_isZero_homology _).mp
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range ((PerMixed k).d (n+1) n).hom =
      LinearMap.ker ((PerMixed k).d n (n-1)).hom
    rw [perMixed_d k (n+1) n (by omega),perMixed_d k n (n-1) rfl]
    exact perExact k n
  exact hz.of_iso ((PerMixed k).homologyIsoSc' (n+1) n (n-1) (by simp) (by simp))

theorem negD_1_zero : dNeg k 1 0 (by decide) = 0 := by
  haveI := negZero k 1 (by rintro ⟨j,h⟩; omega)
  apply LinearMap.ext
  intro x
  have h : x.1 = 0 := Subsingleton.elim _ _
  rw [dNeg_apply,h,map_zero]
  rfl

theorem negD_2_zero : dNeg k 2 1 (by decide) = 0 := by
  haveI := negZero k 2 (by rintro ⟨j,h⟩; omega)
  apply LinearMap.ext
  intro x
  have h : x.1 = 0 := Subsingleton.elim _ _
  rw [dNeg_apply,h,map_zero]
  rfl

/-- The actual surviving degree-one chain coefficient is f u^0. -/
def survivingChainIso : MN k 1 ≃ₗ[k] k where
  toFun x := negIso k 0 x.2
  invFun r := (0,(negIso k 0).symm r)
  left_inv x := by
    haveI := negZero k 1 (by rintro ⟨j,h⟩; omega)
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact LinearEquiv.symm_apply_apply _ _
  right_inv r := LinearEquiv.apply_symm_apply _ r
  map_add' x y := by exact map_add _ _ _
  map_smul' r x := by exact map_smul _ _ _

def degreeOneHomologyIso : (NegMixed k).homology 1 ≅ (NegMixed k).X 1 :=
  (NegMixed k).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    homology_zero_diffs k _ (by
      change (NegMixed k).d 2 1 = 0
      rw [negMixed_d k 2 1 (by decide),negD_2_zero]
      rfl) (by
      change (NegMixed k).d 1 0 = 0
      rw [negMixed_d k 1 0 (by decide),negD_1_zero]
      rfl)

def negativeHomology_one : (NegMixed k).homology 1 ≅ ModuleCat.of k k :=
  degreeOneHomologyIso k ≪≫ (survivingChainIso k).toModuleIso

def survivingF : MN k 1 := (0,negU k 0)

def survivingF_class : (NegMixed k).homology 1 :=
  (degreeOneHomologyIso k).inv (survivingF k)

theorem survivingF_coord : (negativeHomology_one k).hom (survivingF_class k) = 1 := by
  change (survivingChainIso k) ((degreeOneHomologyIso k).hom
    ((degreeOneHomologyIso k).inv (survivingF k))) = 1
  have h : (degreeOneHomologyIso k).hom
      ((degreeOneHomologyIso k).inv (survivingF k)) = survivingF k :=
    ConcreteCategory.congr_hom (degreeOneHomologyIso k).inv_hom_id (survivingF k)
  rw [h]
  exact negU_coordinates k 0

theorem eLayer_not_closed (j : ℕ) :
    dNeg k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j,0) ≠ 0 := by
  intro h
  have h' : negUB k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j) = 0 :=
    congrArg Prod.snd h
  rw [← map_zero (negUB k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl)] at h'
  have hz := negUB_injective k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl h'
  have hc := negU_coordinates k j
  rw [hz,map_zero] at hc
  exact zero_ne_one hc

theorem fLayer_closed (j : ℕ) :
    dNeg k (1-2*(j:ℤ)) (-2*(j:ℤ)) (by omega) (0,negCast k _ _ (by omega) (negU k j)) = 0 := by
  rw [dNeg_apply,map_zero]
  rfl

theorem CzeroIso_cast (a b : ℤ) (hab : a=b) (ha : a=0) (hb : b=0) (x : CZ k a) :
    CzeroIso k b hb (degreeCast k a b hab x) = CzeroIso k a ha x := by
  subst b
  rfl

def negTargetFIso (j : ℕ) : NegChain k ((-2*(j:ℤ)-1)-1) ≃ₗ[k] k :=
  uniqueProductIso k (fun r : ℕ => ((-2*(j:ℤ)-1)-1)+2*(r:ℤ)) (j+1)
    (by dsimp only; omega) (by intro r hr; dsimp only; omega)

def fNext (j : ℕ) : MN k (-2*(j:ℤ)-1) :=
  (0,negCast k (-2*((j+1:ℕ):ℤ)) ((-2*(j:ℤ)-1)-1) (by omega) (negU k (j+1)))

theorem e_to_fNext (j : ℕ) :
    dNeg k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j,0) = fNext k j := by
  apply Prod.ext
  · rfl
  · apply (negTargetFIso k j).injective
    change CzeroIso k (((-2*(j:ℤ)-1)-1)+2*((j+1:ℕ):ℤ)) (by omega)
      (negUB k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j) (j+1)) =
      CzeroIso k (((-2*(j:ℤ)-1)-1)+2*((j+1:ℕ):ℤ)) (by omega)
        (negCast k (-2*((j+1:ℕ):ℤ)) ((-2*(j:ℤ)-1)-1) (by omega) (negU k (j+1)) (j+1))
    have hc := negCast_apply k (-2*(j:ℤ)-2) ((-2*(j:ℤ)-1)-1)
      (by omega) (negShift k (-2*(j:ℤ)) 1 (negU k j)) (j+1)
    have hs := negShift_one_next k (-2*(j:ℤ)) (negU k j) j
    have he := negCast_apply k (-2*((j+1:ℕ):ℤ)) ((-2*(j:ℤ)-1)-1)
      (by omega) (negU k (j+1)) (j+1)
    have hleft :
        (negTargetFIso k j) (negUB k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j)) = 1 := by
      change CzeroIso k (((-2*(j:ℤ)-1)-1)+2*((j+1:ℕ):ℤ)) (by omega)
        (negUB k (-2*(j:ℤ)) (-2*(j:ℤ)-1) rfl (negU k j) (j+1)) = 1
      calc
        _ = CzeroIso k ((-2*(j:ℤ)-2)+2*((j+1:ℕ):ℤ)) (by omega)
          (negShift k (-2*(j:ℤ)) 1 (negU k j) (j+1)) :=
            (congrArg (CzeroIso k _ (by omega)) hc).trans
              (CzeroIso_cast k _ _ _ _ _ _)
        _ = CzeroIso k (-2*(j:ℤ)+2*(j:ℤ)) (by omega) (negU k j j) :=
            (congrArg (CzeroIso k _ (by omega)) hs).trans
              (CzeroIso_cast k _ _ _ _ _ _)
        _ = 1 := negU_own k j
    have hright :
        (negTargetFIso k j) (negCast k (-2*((j+1:ℕ):ℤ)) ((-2*(j:ℤ)-1)-1)
          (by omega) (negU k (j+1))) = 1 := by
      change CzeroIso k (((-2*(j:ℤ)-1)-1)+2*((j+1:ℕ):ℤ)) (by omega)
        (negCast k (-2*((j+1:ℕ):ℤ)) ((-2*(j:ℤ)-1)-1) (by omega) (negU k (j+1)) (j+1)) = 1
      calc
        _ = CzeroIso k (-2*((j+1:ℕ):ℤ)+2*((j+1:ℕ):ℤ)) (by omega) (negU k (j+1) (j+1)) :=
            (congrArg (CzeroIso k _ (by omega)) he).trans
              (CzeroIso_cast k _ _ _ _ _ _)
        _ = 1 := negU_own k (j+1)
    exact hleft.trans hright.symm

def periodicEminus : PerChain k 2 := perCast k (-2*(-1)) 2 (by norm_num) (perU k (-1))

theorem period_f_boundary :
    dPer k 2 1 (by decide) (periodicEminus k,0) = (0,perU k 0) := by
  apply Prod.ext
  · rfl
  · change perUB k 2 1 (by decide) (periodicEminus k) = perU k 0
    apply (perIso k 0).injective
    rw [perU_coordinates]
    change CzeroIso k (1-1+2*0) (by norm_num) (perUB k 2 1 (by decide) (periodicEminus k) 0) = 1
    have hc := perCast_apply k (2-2) (1-1) (by norm_num)
      (perShift k 2 1 (periodicEminus k)) 0
    have hs := perShift_coeff k 2 1 0 (periodicEminus k)
    have he := perCast_apply k (-2*(-1)) 2 (by norm_num) (perU k (-1)) (-1)
    calc
      _ = CzeroIso k (2-2+2*0) (by norm_num) (perShift k 2 1 (periodicEminus k) 0) :=
        (congrArg (CzeroIso k (1-1+2*0) (by norm_num)) hc).trans
          (CzeroIso_cast k _ _ _ _ _ _)
      _ = CzeroIso k (2+2*(0-1)) (by norm_num) (periodicEminus k (0-1)) :=
        (congrArg (CzeroIso k (2-2+2*0) (by norm_num)) hs).trans
          (CzeroIso_cast k _ _ _ _ _ _)
      _ = CzeroIso k (-2*(-1)+2*(-1)) (by norm_num) (perU k (-1) (-1)) :=
        (congrArg (CzeroIso k (2+2*(-1)) (by norm_num)) he).trans
          (CzeroIso_cast k _ _ _ _ _ _)
      _ = 1 := perU_own k (-1)

theorem survivingF_nonzero : survivingF_class k ≠ 0 := by
  intro h
  have hh := survivingF_coord k
  rw [h] at hh
  change (negativeHomology_one k).hom.hom 0 = 1 at hh
  rw [map_zero] at hh
  exact zero_ne_one hh

end
end MathLibrary.HomologicalAlgebra.TwoCellCyclicMixed
