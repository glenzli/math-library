import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.FieldCyclicCompletion

open CategoryTheory Limits
open scoped TensorProduct
noncomputable section

variable (k : Type*) [Field k]

/-- The actual quotient A/k·1 for the algebra A=k. -/
def scalarSub : Submodule k k := Submodule.span k ({1} : Set k)
abbrev Bar := k ⧸ scalarSub k

theorem scalarSub_top : scalarSub k = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  have hone : (1:k) ∈ scalarSub k := Submodule.subset_span (by simp)
  simpa only [smul_eq_mul,mul_one] using (scalarSub k).smul_mem a hone

theorem bar_subsingleton : Subsingleton (Bar k) :=
  Submodule.Quotient.subsingleton_iff.mpr (scalarSub_top k)

/-- Actual normalized Hochschild chain groups k⊗(A/k·1)^⊗n. -/
def C : ℕ → ModuleCat k
  | 0 => ModuleCat.of k k
  | n+1 => ModuleCat.of k ((C n : Type _) ⊗[k] Bar k)

theorem C_succ_subsingleton (n : ℕ) : Subsingleton (C k (n+1)) := by
  change Subsingleton ((C k n : Type _) ⊗[k] Bar k)
  haveI := bar_subsingleton k
  have h (t : (C k n : Type _) ⊗[k] Bar k) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim b 0,TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha,hb,add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Extend the normalized Hochschild chain groups by zero in negative degrees. -/
def CZ : ℤ → ModuleCat k
  | .ofNat n => C k n
  | .negSucc _ => ModuleCat.of k (Bar k)

theorem CZ_nonzero_degree (n : ℤ) (hn : n ≠ 0) : Subsingleton (CZ k n) := by
  cases n with
  | negSucc n => exact bar_subsingleton k
  | ofNat n =>
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact C_succ_subsingleton k n

def CzeroIso (n : ℤ) (h : n = 0) : (CZ k n : Type _) ≃ₗ[k] k := by
  subst n
  exact LinearEquiv.refl k k

/-- Every linear map of adjacent normalized degrees is zero, in particular b and B. -/
theorem adjacent_map_zero (i j : ℤ) (h : i ≠ j) (f : CZ k i ⟶ CZ k j) : f = 0 := by
  by_cases hi : i = 0
  · haveI := CZ_nonzero_degree k j (by intro hj; exact h (hi.trans hj.symm))
    ext x
    exact Subsingleton.elim _ _
  · haveI := CZ_nonzero_degree k i hi
    ext x
    rw [Subsingleton.elim x 0]
    simp

def b (n : ℤ) : CZ k n ⟶ CZ k (n-1) := 0
def B (n : ℤ) : CZ k n ⟶ CZ k (n+1) := 0

theorem b_forced_zero (n : ℤ) (f : CZ k n ⟶ CZ k (n-1)) : f = b k n :=
  adjacent_map_zero k n (n-1) (by omega) f

theorem B_forced_zero (n : ℤ) (f : CZ k n ⟶ CZ k (n+1)) : f = B k n :=
  adjacent_map_zero k n (n+1) (by omega) f

/-- The actual completed products in each total degree, with the source convention |u|=-2. -/
abbrev NegChain (n : ℤ) := ∀ j : ℕ, CZ k (n + 2*(j:ℤ))
abbrev PerChain (n : ℤ) := ∀ j : ℤ, CZ k (n + 2*j)

/-- For A=k, every full product in integer exponent indices satisfies the
Laurent lower-support bound, so this is exactly the permitted Laurent chain. -/
theorem perChain_lower_bound (n : ℤ) (x : PerChain k n) :
    ∃ l : ℤ, ∀ j : ℤ, j < l → x j = 0 := by
  refine ⟨min (-n) 0,?_⟩
  intro j hj
  have h : n+2*j ≠ 0 := by omega
  haveI := CZ_nonzero_degree k _ h
  exact Subsingleton.elim _ _

/-- If exactly one exponent is allowed to be nonzero, the actual product
is linearly isomorphic to the coefficient field, not merely dimension one. -/
def uniqueProductIso {I : Type*} [DecidableEq I] (q : I → ℤ) (i : I)
    (hi : q i = 0) (hrest : ∀ j, j ≠ i → q j ≠ 0) : (∀ j, CZ k (q j)) ≃ₗ[k] k where
  toFun x := CzeroIso k (q i) hi (x i)
  invFun a := Pi.single i ((CzeroIso k (q i) hi).symm a)
  left_inv x := by
    funext j
    by_cases hj : j=i
    · subst j
      dsimp only
      rw [Pi.single_eq_same,LinearEquiv.symm_apply_apply]
    · haveI := CZ_nonzero_degree k (q j) (hrest j hj)
      exact Subsingleton.elim _ _
  right_inv a := by
    dsimp only
    rw [Pi.single_eq_same,LinearEquiv.apply_symm_apply]
  map_add' x y := by exact map_add _ _ _
  map_smul' r x := by exact map_smul _ _ _

theorem product_zero_if_absent {I : Type*} (q : I → ℤ) (h : ∀ i, q i ≠ 0) :
    Subsingleton (∀ i, CZ k (q i)) := by
  constructor
  intro x y
  funext i
  haveI := CZ_nonzero_degree k (q i) (h i)
  exact Subsingleton.elim _ _

def negIso (j : ℕ) : NegChain k (-2*(j:ℤ)) ≃ₗ[k] k :=
  uniqueProductIso k (fun i : ℕ => -2*(j:ℤ)+2*(i:ℤ)) j
    (by ring) (by intro i hi; dsimp only; omega)

def perIso (j : ℤ) : PerChain k (-2*j) ≃ₗ[k] k :=
  uniqueProductIso k (fun i : ℤ => -2*j+2*i) j
    (by ring) (by intro i hi; dsimp only; omega)

theorem negZero (n : ℤ) (h : ¬ ∃ j : ℕ, n = -2*(j:ℤ)) :
    Subsingleton (NegChain k n) :=
  product_zero_if_absent k _ (by intro i hi; exact h ⟨i,by omega⟩)

theorem perZero (n : ℤ) (h : ¬ ∃ j : ℤ, n = -2*j) :
    Subsingleton (PerChain k n) :=
  product_zero_if_absent k _ (by intro i hi; exact h ⟨i,by omega⟩)

theorem negDegrees (n : ℤ) :
    (∃ j : ℕ, n = -2*(j:ℤ)) ↔ n ≤ 0 ∧ Even n := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨by omega,⟨-(j:ℤ),by ring⟩⟩
  · rintro ⟨hn,⟨a,ha⟩⟩
    refine ⟨(-a).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega

theorem perDegrees (n : ℤ) :
    (∃ j : ℤ, n = -2*j) ↔ Even n := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by ring⟩
  · rintro ⟨j,hj⟩
    exact ⟨-j,by omega⟩

/-- Both mixed differentials vanish, hence D=b+uB is zero coefficientwise. -/
def negD (n : ℤ) : NegChain k n →ₗ[k] NegChain k (n-1) := 0
def perD (n : ℤ) : PerChain k n →ₗ[k] PerChain k (n-1) := 0

def degreeCast (a b : ℤ) (h : a = b) : (CZ k a : Type _) ≃ₗ[k] CZ k b := by
  subst b
  exact LinearEquiv.refl k _

/-- Actual coefficientwise b+uB formula, with the absent negative layer in CC⁻. -/
theorem negD_first (n : ℤ) (x : NegChain k n) :
    negD k n x 0 = degreeCast k _ _ (by omega) ((b k (n+2*((0:ℕ):ℤ))).hom (x 0)) := by
  simp only [negD,b,LinearMap.zero_apply,Pi.zero_apply,ModuleCat.hom_zero,map_zero]

theorem negD_next (n : ℤ) (x : NegChain k n) (j : ℕ) :
    negD k n x (j+1) =
      degreeCast k _ _ (by omega) ((b k (n+2*((j+1:ℕ):ℤ))).hom (x (j+1))) +
      degreeCast k _ _ (by omega) ((B k (n+2*(j:ℤ))).hom (x j)) := by
  simp only [negD,b,B,LinearMap.zero_apply,Pi.zero_apply,ModuleCat.hom_zero,map_zero,add_zero]

theorem perD_layer (n : ℤ) (x : PerChain k n) (j : ℤ) :
    perD k n x j =
      degreeCast k _ _ (by omega) ((b k (n+2*j)).hom (x j)) +
      degreeCast k _ _ (by omega) ((B k (n+2*(j-1))).hom (x (j-1))) := by
  simp only [perD,b,B,LinearMap.zero_apply,Pi.zero_apply,ModuleCat.hom_zero,map_zero,add_zero]

def shiftIndex (r : ℤ) : ℤ ≃ ℤ where
  toFun j := j+r
  invFun j := j-r
  left_inv j := by dsimp only; omega
  right_inv j := by dsimp only; omega

/-- Multiplying by u^r reindexes the genuine completed periodic product.
It is a linear equivalence for each integer r, including negative r. -/
def perShift (n r : ℤ) : PerChain k n ≃ₗ[k] PerChain k (n-2*r) :=
  (LinearEquiv.piCongrLeft' k (fun j : ℤ => (CZ k (n+2*j) : Type _)) (shiftIndex r)).trans
    (LinearEquiv.piCongrRight (fun j => degreeCast k _ _ (by
      change n + 2*(j-r) = n-2*r+2*j
      ring)))

theorem perShift_coeff (n r j : ℤ) (x : PerChain k n) :
    perShift k n r x j =
      degreeCast k _ _ (by ring : n+2*(j-r) = n-2*r+2*j) (x (j-r)) := rfl

/-- The actual inclusion extends nonnegative powers by zero. -/
def negEmbed (n : ℤ) : NegChain k n →ₗ[k] PerChain k n where
  toFun x j := match j with
    | .ofNat i => x i
    | .negSucc _ => 0
  map_add' x y := by
    funext j
    cases j <;> simp
  map_smul' a x := by
    funext j
    cases j <;> simp

def restrictPer (n : ℤ) : PerChain k n →ₗ[k] NegChain k n where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem negEmbed_injective (n : ℤ) : Function.Injective (negEmbed k n) := by
  intro x y h
  funext i
  exact congrFun h (i:ℤ)

theorem negEmbed_negative (n : ℤ) (x : NegChain k n) (j : ℤ) (h : j < 0) :
    negEmbed k n x j = 0 := by
  cases j with
  | ofNat j =>
    have hz : (0:ℤ) ≤ (j:ℤ) := Int.natCast_nonneg j
    exact (not_lt_of_ge hz h).elim
  | negSucc j => rfl

/-- Nonnegative powers of u on the negative product, compatible with its inclusion. -/
def negShift (n : ℤ) (r : ℕ) :
    NegChain k n →ₗ[k] NegChain k (n-2*(r:ℤ)) :=
  (restrictPer k _).comp ((perShift k n (r:ℤ)).toLinearMap.comp (negEmbed k n))

theorem negShift_compatible (n : ℤ) (r : ℕ) (x : NegChain k n) :
    negEmbed k _ (negShift k n r x) = perShift k n (r:ℤ) (negEmbed k n x) := by
  funext j
  cases j with
  | ofNat i => rfl
  | negSucc i =>
    change 0 = perShift k n (r:ℤ) (negEmbed k n x) (Int.negSucc i)
    rw [perShift_coeff,negEmbed_negative k n x _ (by omega),map_zero]

theorem periodic_from_negative (n : ℤ) (x : PerChain k n) :
    ∃ r : ℕ, ∃ y : NegChain k (n-2*(r:ℤ)),
      perShift k n (r:ℤ) x = negEmbed k _ y := by
  obtain ⟨l,hl⟩ := perChain_lower_bound k n x
  let r := (-l).toNat
  let z := perShift k n (r:ℤ) x
  refine ⟨r,restrictPer k _ z,?_⟩
  funext j
  cases j with
  | ofNat i => rfl
  | negSucc i =>
    change z (Int.negSucc i) = 0
    dsimp only [z]
    rw [perShift_coeff]
    have h : Int.negSucc i - (r:ℤ) < l := by
      dsimp [r]
      by_cases h' : 0 ≤ -l
      · rw [Int.toNat_of_nonneg h']
        omega
      · have hn : (-l).toNat = 0 := Int.toNat_of_nonpos (by omega)
        rw [hn]
        omega
    rw [hl _ h,map_zero]

/-- The genuine ChainComplex objects in integer grading. -/
def Neg : ChainComplex (ModuleCat k) ℤ where
  X n := ModuleCat.of k (NegChain k n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def Per : ChainComplex (ModuleCat k) ℤ where
  X n := ModuleCat.of k (PerChain k n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def homology_zero_diffs (S : ShortComplex (ModuleCat k)) (hf : S.f = 0) (hg : S.g = 0) :
    S.homology ≅ S.X₂ :=
  S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

def negHomologyIso (n : ℤ) : (Neg k).homology n ≅ (Neg k).X n :=
  homology_zero_diffs k _ rfl rfl

def perHomologyIso (n : ℤ) : (Per k).homology n ≅ (Per k).X n :=
  homology_zero_diffs k _ rfl rfl

def negH (j : ℕ) : (Neg k).homology (-2*(j:ℤ)) ≅ ModuleCat.of k k :=
  negHomologyIso k _ ≪≫ (negIso k j).toModuleIso

def perH (j : ℤ) : (Per k).homology (-2*j) ≅ ModuleCat.of k k :=
  perHomologyIso k _ ≪≫ (perIso k j).toModuleIso

theorem negH_zero (n : ℤ) (h : ¬ (n ≤ 0 ∧ Even n)) : IsZero ((Neg k).homology n) := by
  have hz : IsZero ((Neg k).X n) := ModuleCat.isZero_iff_subsingleton.mpr
    (negZero k n (fun hh => h ((negDegrees n).mp hh)))
  exact hz.of_iso (negHomologyIso k n)

theorem perH_zero (n : ℤ) (h : ¬ Even n) : IsZero ((Per k).homology n) := by
  have hz : IsZero ((Per k).X n) := ModuleCat.isZero_iff_subsingleton.mpr
    (perZero k n (fun hh => h ((perDegrees n).mp hh)))
  exact hz.of_iso (perHomologyIso k n)

/-- The actual homogeneous representative 1u^j at its unique exponent. -/
def negU (j : ℕ) : NegChain k (-2*(j:ℤ)) :=
  (negIso k j).symm 1

def perU (j : ℤ) : PerChain k (-2*j) :=
  (perIso k j).symm 1

theorem negU_coordinates (j : ℕ) :
    negIso k j (negU k j) = 1 := LinearEquiv.apply_symm_apply _ _

theorem perU_coordinates (j : ℤ) :
    perIso k j (perU k j) = 1 := LinearEquiv.apply_symm_apply _ _

theorem negU_own (j : ℕ) :
    CzeroIso k (-2*(j:ℤ)+2*(j:ℤ)) (by ring) (negU k j j) = 1 :=
  negU_coordinates k j

theorem perU_own (j : ℤ) :
    CzeroIso k (-2*j+2*j) (by ring) (perU k j j) = 1 :=
  perU_coordinates k j

theorem negU_other (j i : ℕ) (h : i ≠ j) : negU k j i = 0 := by
  haveI := CZ_nonzero_degree k (-2*(j:ℤ)+2*(i:ℤ)) (by omega)
  exact Subsingleton.elim _ _

theorem perU_other (j i : ℤ) (h : i ≠ j) : perU k j i = 0 := by
  haveI := CZ_nonzero_degree k (-2*j+2*i) (by omega)
  exact Subsingleton.elim _ _

def negClass (j : ℕ) : (Neg k).homology (-2*(j:ℤ)) :=
  (negHomologyIso k _).inv (negU k j)

def perClass (j : ℤ) : (Per k).homology (-2*j) :=
  (perHomologyIso k _).inv (perU k j)

theorem negClass_coord (j : ℕ) : (negH k j).hom (negClass k j) = 1 := by
  change (negIso k j) ((negHomologyIso k _).hom
    ((negHomologyIso k _).inv (negU k j))) = 1
  have h : (negHomologyIso k (-2*(j:ℤ))).hom
      ((negHomologyIso k _).inv (negU k j)) = negU k j := by
    exact ConcreteCategory.congr_hom (negHomologyIso k _).inv_hom_id (negU k j)
  rw [h,negU_coordinates]

theorem perClass_coord (j : ℤ) : (perH k j).hom (perClass k j) = 1 := by
  change (perIso k j) ((perHomologyIso k _).hom
    ((perHomologyIso k _).inv (perU k j))) = 1
  have h : (perHomologyIso k (-2*j)).hom
      ((perHomologyIso k _).inv (perU k j)) = perU k j := by
    exact ConcreteCategory.congr_hom (perHomologyIso k _).inv_hom_id (perU k j)
  rw [h,perU_coordinates]

theorem negClass_nonzero (j : ℕ) : negClass k j ≠ 0 := by
  intro h
  have hh := negClass_coord k j
  rw [h] at hh
  change (negH k j).hom.hom 0 = 1 at hh
  rw [map_zero] at hh
  exact zero_ne_one hh

theorem perClass_nonzero (j : ℤ) : perClass k j ≠ 0 := by
  intro h
  have hh := perClass_coord k j
  rw [h] at hh
  change (perH k j).hom.hom 0 = 1 at hh
  rw [map_zero] at hh
  exact zero_ne_one hh

end
end MathLibrary.HomologicalAlgebra.FieldCyclicCompletion
