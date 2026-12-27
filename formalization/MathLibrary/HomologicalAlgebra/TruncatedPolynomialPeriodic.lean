import MathLibrary.HomologicalAlgebra.PolynomialCyclicTor
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Periodic multiplication over the truncated polynomial algebra

The ground algebra is the actual quotient k[X]/(X^m). Its cyclic blocks
are quotients over that algebra, rather than modules merely over k[X].
-/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
namespace MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra

noncomputable section
universe u
variable (k : Type u) [Field k] (m : ℕ)

abbrev Trunc := Polynomial k ⧸ polynomialPowerIdeal k m
local notation "R" => Trunc k m
local notation "X" => (Polynomial.X : Polynomial k)

def red : Polynomial k →+* R := Ideal.Quotient.mk (polynomialPowerIdeal k m)
def x : R := red k m X
def blockIdeal (a : ℕ) : Ideal R := Ideal.span {(x k m)^a}
abbrev Block (a : ℕ) := R ⧸ blockIdeal k m a
def blockRed (a : ℕ) : R →+* Block k m a := Ideal.Quotient.mk (blockIdeal k m a)
def blockProj (a : ℕ) (p : Polynomial k) : Block k m a := blockRed k m a (red k m p)

lemma red_zero (p : Polynomial k) : red k m p = 0 ↔ X^m ∣ p := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem,polynomialPowerIdeal,Ideal.mem_span_singleton]

@[simp] lemma x_pow_m : (x k m)^m = 0 := by
  rw [x,← map_pow,red_zero]

lemma x_pow_red (h : ℕ) (p : Polynomial k) :
    (x k m)^h * red k m p = red k m (X^h * p) := by
  simp [x, map_mul]

/-- Reuse the polynomial-domain cyclic-kernel divisibility computation. -/
lemma pow_mul_dvd_iff (a b : ℕ) (p : Polynomial k) :
    X^b ∣ X^a * p ↔ X^(b-a) ∣ p := by
  have hz := polynomialCyclicMul_kernel_mk k a b p
  rw [polynomialCyclicMul_mk,Ideal.Quotient.eq_zero_iff_mem,
    polynomialPowerIdeal,Ideal.mem_span_singleton] at hz
  exact hz

/-- Membership in the block ideal of the truncated algebra can be
read from a polynomial representative if a ≤ m. -/
lemma red_mem_block_ideal (a : ℕ) (ha : a ≤ m) (p : Polynomial k) :
    red k m p ∈ blockIdeal k m a ↔ X^a ∣ p := by
  rw [blockIdeal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨q,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k m)) r
    have heq : (Ideal.Quotient.mk (polynomialPowerIdeal k m)) p =
        Ideal.Quotient.mk (polynomialPowerIdeal k m) (X^a*q) := by
      change red k m p = red k m (X^a*q)
      rw [← x_pow_red]
      exact hr
    have hm : X^m ∣ p - X^a*q := by
      have h := Ideal.Quotient.eq.mp heq
      rwa [polynomialPowerIdeal,Ideal.mem_span_singleton] at h
    have h := dvd_add ((pow_dvd_pow X ha).trans hm) (dvd_mul_right (X^a) q)
    simpa using h
  · rintro ⟨q,rfl⟩
    exact ⟨red k m q,(x_pow_red k m a q).symm⟩

lemma block_proj_zero (b : ℕ) (hb : b ≤ m) (p : Polynomial k) :
    blockProj k m b p = 0 ↔ X^b ∣ p := by
  rw [blockProj,blockRed,Ideal.Quotient.eq_zero_iff_mem,red_mem_block_ideal k m b hb]

lemma block_proj_surj (b : ℕ) : Function.Surjective (blockProj k m b) := by
  intro y
  obtain ⟨r,rfl⟩ := (Ideal.Quotient.mk_surjective (I := blockIdeal k m b)) y
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k m)) r
  exact ⟨p,rfl⟩

def blockMul (h b : ℕ) : Block k m b →ₗ[R] Block k m b :=
  (x k m)^h • LinearMap.id

@[simp] lemma blockMul_proj (h b : ℕ) (p : Polynomial k) :
    blockMul k m h b (blockProj k m b p) = blockProj k m b (X^h*p) := by
  change (x k m)^h • blockRed k m b (red k m p) = blockRed k m b (red k m (X^h*p))
  rw [← x_pow_red]
  rfl

/-- The actual multiplication kernel on M_b has the expected
annihilator condition on polynomial representatives. -/
theorem blockMul_kernel_proj (h b : ℕ) (hb : b ≤ m) (p : Polynomial k) :
    blockMul k m h b (blockProj k m b p) = 0 ↔ X^(b-h) ∣ p := by
  rw [blockMul_proj, block_proj_zero k m b hb,pow_mul_dvd_iff k]

/-- Image of multiplication by X^h on M_b. -/
theorem blockMul_range_proj (h b : ℕ) (hb : b ≤ m) (p : Polynomial k) :
    blockProj k m b p ∈ LinearMap.range (blockMul k m h b) ↔ X^min b h ∣ p := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨q,rfl⟩ := block_proj_surj k m b y
    have hd : X^b ∣ p-X^h*q := by
      apply (block_proj_zero k m b hb _).mp
      change blockRed k m b (red k m (p-X^h*q)) = 0
      rw [map_sub,map_sub,sub_eq_zero]
      exact (blockMul_proj k m h b q).symm.trans hy |>.symm
    have hh : X^min b h ∣ X^h*q := dvd_mul_of_dvd_left
      (pow_dvd_pow X (min_le_right b h)) _
    have hh' : X^min b h ∣ p-X^h*q := ((pow_dvd_pow X (min_le_left b h)).trans hd)
    simpa using dvd_add hh' hh
  · intro hp
    by_cases hle : h ≤ b
    · rw [Nat.min_eq_right hle] at hp
      obtain ⟨q,rfl⟩ := hp
      exact ⟨blockProj k m b q,blockMul_proj k m h b q⟩
    · rw [Nat.min_eq_left (by omega)] at hp
      exact ⟨0, (map_zero _).trans ((block_proj_zero k m b hb _).mpr hp).symm⟩

def regularMul (h : ℕ) : R →ₗ[R] R :=
  LinearMap.mulLeft R ((x k m)^h)

@[simp] lemma regularMul_red (h : ℕ) (p : Polynomial k) :
    regularMul k m h (red k m p) = red k m (X^h*p) :=
  x_pow_red k m h p

lemma regularMul_kernel_red (h : ℕ) (p : Polynomial k) :
    regularMul k m h (red k m p) = 0 ↔ X^(m-h) ∣ p := by
  rw [regularMul_red,red_zero,pow_mul_dvd_iff k]

/-- On the regular module, the two complementary power maps form an
exact pair, including the endpoint powers 0 and m. -/
theorem regularMul_exact (h : ℕ) (hh : h ≤ m) :
    Function.Exact (regularMul k m (m-h)) (regularMul k m h) := by
  intro r
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k m)) r
  change regularMul k m h (red k m p) = 0 ↔ ∃ y, regularMul k m (m-h) y = red k m p
  constructor
  · intro hz
    rw [regularMul_kernel_red] at hz
    obtain ⟨q,rfl⟩ := hz
    exact ⟨red k m q,regularMul_red k m (m-h) q⟩
  · rintro ⟨y,hy⟩
    rw [← hy]
    change (x k m)^h * ((x k m)^(m-h)*y) = 0
    rw [← mul_assoc,← pow_add,show h+(m-h)=m by omega,x_pow_m,zero_mul]

lemma blockMul_comp_zero (h c b : ℕ) (hc : h+c=m) :
    (blockMul k m h b).comp (blockMul k m c b) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨p,rfl⟩ := block_proj_surj k m b y
  change blockMul k m h b (blockMul k m c b (blockProj k m b p)) = 0
  rw [blockMul_proj,blockMul_proj,← mul_assoc,← pow_add,hc]
  change blockRed k m b (red k m (X^m*p)) = 0
  rw [show red k m (X^m*p) = 0 from (red_zero k m _).mpr (dvd_mul_right _ _),map_zero]

abbrev BlockCycles (h b : ℕ) := ↥(LinearMap.ker (blockMul k m h b))

def blockBoundaries (h c b : ℕ) : Submodule R (BlockCycles k m h b) :=
  (LinearMap.range (blockMul k m c b)).comap (LinearMap.ker (blockMul k m h b)).subtype

abbrev BlockHomology (h c b : ℕ) := (BlockCycles k m h b) ⧸ blockBoundaries k m h c b

/-- The kernel of a power on M_b is generated by X^(b-h). -/
def blockKernelRep (h b : ℕ) (hb : b ≤ m) : R →ₗ[R] BlockCycles k m h b :=
  ((blockMul k m (b-h) b).comp (blockIdeal k m b).mkQ).codRestrict _ (by
    intro r
    obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k m)) r
    change blockMul k m h b (blockMul k m (b-h) b (blockProj k m b p)) = 0
    rw [blockMul_proj,blockMul_kernel_proj k m h b hb]
    exact dvd_mul_right _ _)

@[simp] lemma blockKernelRep_red (h b : ℕ) (hb : b ≤ m) (p : Polynomial k) :
    (blockKernelRep k m h b hb (red k m p)).1 =
      blockProj k m b (X^(b-h)*p) :=
  blockMul_proj k m (b-h) b p

lemma blockKernelRep_surj (h b : ℕ) (hb : b ≤ m) :
    Function.Surjective (blockKernelRep k m h b hb) := by
  intro y
  obtain ⟨p,hp⟩ := block_proj_surj k m b y.1
  have hz : blockMul k m h b (blockProj k m b p) = 0 := hp ▸ y.2
  rw [blockMul_kernel_proj k m h b hb] at hz
  obtain ⟨q,rfl⟩ := hz
  exact ⟨red k m q,Subtype.ext ((blockKernelRep_red k m h b hb q).trans hp)⟩

def blockHomologyRep (h c b : ℕ) (hb : b ≤ m) : R →ₗ[R] BlockHomology k m h c b :=
  (blockBoundaries k m h c b).mkQ.comp (blockKernelRep k m h b hb)

lemma blockHomologyRep_surj (h c b : ℕ) (hb : b ≤ m) :
    Function.Surjective (blockHomologyRep k m h c b hb) :=
  (blockBoundaries k m h c b).mkQ_surjective.comp (blockKernelRep_surj k m h b hb)

lemma blockHomologyRep_kernel (h c b : ℕ) (hb : b ≤ m) :
    LinearMap.ker (blockHomologyRep k m h c b hb) = blockIdeal k m (min b c-(b-h)) := by
  ext r
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k m)) r
  change blockHomologyRep k m h c b hb (red k m p) = 0 ↔
    red k m p ∈ blockIdeal k m (min b c-(b-h))
  change Submodule.Quotient.mk (p := blockBoundaries k m h c b)
    (blockKernelRep k m h b hb (red k m p)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,blockBoundaries,Submodule.mem_comap]
  change (blockKernelRep k m h b hb (red k m p)).1 ∈
    LinearMap.range (blockMul k m c b) ↔ _
  rw [blockKernelRep_red,blockMul_range_proj k m c b hb,pow_mul_dvd_iff k]
  exact (red_mem_block_ideal k m _ (by omega) p).symm

/-- An actual R-linear equivalence from the computed kernel/image quotient
to a cyclic block. Its exponent is obtained by the exact polynomial
annihilator, not merely by equality of vector-space dimensions. -/
def blockHomologyEquiv (h c b : ℕ) (hb : b ≤ m) :
    BlockHomology k m h c b ≃ₗ[R] Block k m (min b c-(b-h)) :=
  ((Submodule.quotEquivOfEq _ _ (blockHomologyRep_kernel k m h c b hb).symm).trans
    ((blockHomologyRep k m h c b hb).quotKerEquivOfSurjective
      (blockHomologyRep_surj k m h c b hb))).symm

def ell (a b : ℕ) : ℕ := min (min a b) (min (m-a) (m-b))

lemma complementary_ell (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    min b (m-a)-(b-a) = ell m a b := by
  unfold ell
  omega

lemma complementary_ell_swap (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    min b a-(b-(m-a)) = ell m a b := by
  unfold ell
  omega

/-- Both of the positive-degree kernel/image quotients are actually the
same cyclic R-module M_ell, even though their representatives differ. -/
def blockHomologyComplementEquiv (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    BlockHomology k m a (m-a) b ≃ₗ[R] Block k m (ell m a b) :=
  (blockHomologyEquiv k m a (m-a) b hb).trans (by rw [complementary_ell m a b ha hb])

def blockHomologyComplementSwapEquiv (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    BlockHomology k m (m-a) a b ≃ₗ[R] Block k m (ell m a b) :=
  (blockHomologyEquiv k m (m-a) a b hb).trans (by rw [complementary_ell_swap m a b ha hb])

abbrev regularObj : ModuleCat R := ModuleCat.of R R
abbrev blockObj (b : ℕ) : ModuleCat R := ModuleCat.of R (Block k m b)

def power (a i : ℕ) : ℕ := if i % 2 = 0 then a else m-a

@[simp] lemma power_zero (a : ℕ) : power m a 0 = a := rfl

lemma power_add_next (a i : ℕ) (ha : a ≤ m) :
    power m a i + power m a (i+1) = m := by
  unfold power
  split <;> split <;> omega

lemma power_next (a i : ℕ) (ha : a ≤ m) :
    power m a (i+1) = m-power m a i := by
  have h := power_add_next m a i ha
  omega

def periodicDifferential (a i : ℕ) : regularObj k m ⟶ regularObj k m :=
  ModuleCat.ofHom (regularMul k m (power m a i))

lemma periodicDifferential_comp (a i : ℕ) (ha : a ≤ m) :
    periodicDifferential k m a (i+1) ≫ periodicDifferential k m a i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (x k m)^(power m a i) * ((x k m)^(power m a (i+1))*y) = 0
  rw [← mul_assoc,← pow_add,power_add_next m a i ha,x_pow_m,zero_mul]

/-- The genuine periodic free chain complex over the truncated algebra. -/
def periodicComplex (a : ℕ) (ha : a ≤ m) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun _ => regularObj k m) (fun i => periodicDifferential k m a i)
    (fun i => periodicDifferential_comp k m a i ha)

lemma periodicComplex_d (a i : ℕ) (ha : a ≤ m) :
    (periodicComplex k m a ha).d (i+1) i = periodicDifferential k m a i :=
  ChainComplex.of_d _ _ _ i

def augmentation (a : ℕ) : regularObj k m ⟶ blockObj k m a :=
  ModuleCat.ofHom (blockIdeal k m a).mkQ

lemma augmentation_zero (a : ℕ) :
    periodicDifferential k m a 0 ≫ augmentation k m a = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change blockRed k m a ((x k m)^(power m a 0)*r) = 0
  rw [power_zero,blockRed,Ideal.Quotient.eq_zero_iff_mem,blockIdeal,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

lemma augmentation_exact (a : ℕ) :
    Function.Exact (periodicDifferential k m a 0) (augmentation k m a) := by
  intro r
  change blockRed k m a r = 0 ↔ ∃ y, (x k m)^a*y = r
  rw [blockRed,Ideal.Quotient.eq_zero_iff_mem,blockIdeal,Ideal.mem_span_singleton]
  exact exists_congr (fun y => eq_comm)

lemma periodic_pair_exact (a i : ℕ) (ha : a ≤ m) :
    Function.Exact (periodicDifferential k m a (i+1)) (periodicDifferential k m a i) := by
  change Function.Exact (regularMul k m (power m a (i+1))) (regularMul k m (power m a i))
  rw [power_next m a i ha]
  apply regularMul_exact
  unfold power
  split <;> omega

/-- The actual projective resolution of R/(X^a) over R, for a ≤ m.
Every term is the regular module; complementary power multiplication
is exact by the polynomial representative argument above. -/
def periodicResolution (a : ℕ) (ha : a ≤ m) : ProjectiveResolution (blockObj k m a) := by
  let K := periodicComplex k m a ha
  let f := periodicDifferential k m a 0
  let g := augmentation k m a
  let S := ShortComplex.mk f g (augmentation_zero k m a)
  have hex : S.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact augmentation_exact k m a
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.mk_surjective
  have hw : K.d 1 0 ≫ g = 0 := by
    rw [periodicComplex_d]
    exact augmentation_zero k m a
  let π := (ChainComplex.toSingle₀Equiv K (blockObj k m a)).symm ⟨g,hw⟩
  have hπ : π.f 0 = g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine { complex := K, projective := fun _ => ?_, π := π, quasiIso := ⟨?_⟩ }
  · change Projective (ModuleCat.of R R)
    infer_instance
  · intro i
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex,hep⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 S.X₁) ≫ S.f = K.d 1 0 ≫ (𝟙 S.X₂)
            rw [periodicComplex_d,Category.id_comp]
            exact (Category.comp_id f).symm)
          (by
            change (𝟙 S.X₂) ≫ S.g = π.f 0 ≫ (𝟙 S.X₃)
            rw [hπ,Category.id_comp]
            exact (Category.comp_id g).symm)
      all_goals rfl
    | succ i =>
      refine (quasiIsoAt_iff_exactAt' π (i+1) (ChainComplex.exactAt_succ_single_obj _ i)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K (i+2) (i+1) i (by simp) (by simp),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      let T := K.sc' (i+2) (i+1) i
      have hTf : T.f = periodicDifferential k m a (i+1) := periodicComplex_d k m a (i+1) ha
      have hTg : T.g = periodicDifferential k m a i := periodicComplex_d k m a i ha
      change Function.Exact (ConcreteCategory.hom T.f) (ConcreteCategory.hom T.g)
      rw [hTf,hTg]
      exact periodic_pair_exact k m a i ha

theorem periodicResolution_d (a i : ℕ) (ha : a ≤ m) :
    (periodicResolution k m a ha).complex.d (i+1) i = periodicDifferential k m a i :=
  periodicComplex_d k m a i ha

def blockMulHom (h b : ℕ) : blockObj k m b ⟶ blockObj k m b :=
  ModuleCat.ofHom (blockMul k m h b)

def blockShort (h c b : ℕ) (hc : h+c=m) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (blockMulHom k m c b) (blockMulHom k m h b) (by
    apply ModuleCat.hom_ext
    exact blockMul_comp_zero k m h c b hc)

lemma blockShort_boundaries (h c b : ℕ) (hc : h+c=m) :
    LinearMap.range (blockShort k m h c b hc).moduleCatToCycles =
      blockBoundaries k m h c b := by
  ext y
  change (∃ z, (blockShort k m h c b hc).moduleCatToCycles z = y) ↔
    ∃ z, blockMul k m c b z = y.1
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,Subtype.ext hz⟩

/-- The actual homology of the short multiplication complex is the
explicit kernel modulo incoming power-multiples, as R-linear modules. -/
def blockShortHomologyEquiv (h c b : ℕ) (hc : h+c=m) :
    (blockShort k m h c b hc).homology ≃ₗ[R] BlockHomology k m h c b :=
  (blockShort k m h c b hc).moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (blockShort_boundaries k m h c b hc))

set_option synthInstance.maxHeartbeats 200000 in
lemma tensor_mul_comm (h b : ℕ) :
    (tensorRight (blockObj k m b)).map (ModuleCat.ofHom (regularMul k m h)) ≫
        (λ_ (blockObj k m b)).hom =
      (λ_ (blockObj k m b)).hom ≫ blockMulHom k m h b := by
  let F := tensorRight (blockObj k m b)
  let r : R := (x k m)^h
  have hf : ModuleCat.ofHom (regularMul k m h) = r • 𝟙 (regularObj k m) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rfl
  rw [hf]
  change F.map (r • 𝟙 (regularObj k m)) ≫ _ = _ ≫ (r • 𝟙 (blockObj k m b))
  have hmap : F.map (r • 𝟙 (regularObj k m)) = r • F.map (𝟙 (regularObj k m)) :=
    F.map_smul r _
  rw [hmap, F.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (λ_ (blockObj k m b)).hom.hom (r • y) =
    r • (λ_ (blockObj k m b)).hom.hom y
  exact (λ_ (blockObj k m b)).hom.hom.map_smul r y

/-- Resolving the first argument, actual positive Tor equals the
alternating power kernel/image quotient (in the original homological
degree convention of the textbook). -/
def positiveTorQuotientEquiv (a b i : ℕ) (ha : a ≤ m) :
    (((Tor' (ModuleCat R) (i+1)).obj (blockObj k m a)).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m (power m a i) (power m a (i+1)) b := by
  let P := periodicResolution k m a ha
  let F := tensorRight (blockObj k m b)
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let S := blockShort k m (power m a i) (power m a (i+1)) b (power_add_next m a i ha)
  let e : (C.sc' (i+2) (i+1) i) ≅ S :=
    ShortComplex.isoMk (λ_ (blockObj k m b)) (λ_ (blockObj k m b)) (λ_ (blockObj k m b))
      (by
        change (λ_ (blockObj k m b)).hom ≫ blockMulHom k m (power m a (i+1)) b =
          F.map (P.complex.d (i+2) (i+1)) ≫ (λ_ (blockObj k m b)).hom
        rw [periodicResolution_d]
        exact (tensor_mul_comm k m _ b).symm)
      (by
        change (λ_ (blockObj k m b)).hom ≫ blockMulHom k m (power m a i) b =
          F.map (P.complex.d (i+1) i) ≫ (λ_ (blockObj k m b)).hom
        rw [periodicResolution_d]
        exact (tensor_mul_comm k m _ b).symm)
  exact ((P.isoLeftDerivedObj F (i+1) ≪≫
      C.homologyIsoSc' (i+2) (i+1) i (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso e).toLinearEquiv).trans
    (blockShortHomologyEquiv k m _ _ b (power_add_next m a i ha))

/-- Evaluation on 1 identifies module morphisms out of the free rank-one
module with actual coefficient module B, linearly over the truncated ring. -/
def regularHomEval (b : ℕ) :
    (regularObj k m ⟶ blockObj k m b) ≃ₗ[R] Block k m b :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R (Block k m b))

def regularHomEvalIso (b : ℕ) :
    ModuleCat.of R (regularObj k m ⟶ blockObj k m b) ≅ blockObj k m b :=
  (regularHomEval k m b).toModuleIso

lemma hom_mul_comm (h b : ℕ) :
    (ModuleCat.ofHom (Linear.leftComp R (blockObj k m b) (ModuleCat.ofHom (regularMul k m h)))) ≫
        (regularHomEvalIso k m b).hom =
      (regularHomEvalIso k m b).hom ≫ blockMulHom k m h b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change f.hom ((x k m)^h * 1) = (x k m)^h • f.hom (1 : R)
  exact f.hom.map_smul _ _

/-- Actual R-linear derived Ext computed by the projective resolution.
Since Hom reverses the maps, positive odd/even kernel-image formulas are
opposite to the Tor formulas. -/
def positiveExtQuotientEquiv (a b i : ℕ) (ha : a ≤ m) :
    (((Ext R (ModuleCat R) (i+1)).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m (power m a (i+1)) (power m a i) b := by
  let P := periodicResolution k m a ha
  let C := P.complex.linearYonedaObj R (blockObj k m b)
  have hc := (power_add_next m a i ha)
  rw [Nat.add_comm] at hc
  let S := blockShort k m (power m a (i+1)) (power m a i) b hc
  let e : (C.sc' i (i+1) (i+2)) ≅ S :=
    ShortComplex.isoMk (regularHomEvalIso k m b) (regularHomEvalIso k m b)
      (regularHomEvalIso k m b)
      (by
        change (regularHomEvalIso k m b).hom ≫ blockMulHom k m (power m a i) b =
          C.d i (i+1) ≫ (regularHomEvalIso k m b).hom
        rw [ChainComplex.linearYonedaObj_d,periodicResolution_d]
        exact (hom_mul_comm k m _ b).symm)
      (by
        change (regularHomEvalIso k m b).hom ≫ blockMulHom k m (power m a (i+1)) b =
          C.d (i+1) (i+2) ≫ (regularHomEvalIso k m b).hom
        rw [ChainComplex.linearYonedaObj_d,periodicResolution_d]
        exact (hom_mul_comm k m _ b).symm)
  exact ((@ProjectiveResolution.isoExt (Trunc k m) _ (ModuleCat (Trunc k m)) _ _ _ _ _ P (i+1) (blockObj k m b) ≪≫
    C.homologyIsoSc' i (i+1) (i+2) (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso e).toLinearEquiv).trans
    (blockShortHomologyEquiv k m _ _ b hc)

/-- All positive degrees of the genuine first-variable Tor functor are
isomorphic, as R-modules, to the block of length min(a,b,m-a,m-b). -/
def positiveTorEquiv (a b i : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    (((Tor' (ModuleCat R) (i+1)).obj (blockObj k m a)).obj (blockObj k m b)) ≃ₗ[R]
      Block k m (ell m a b) :=
  (positiveTorQuotientEquiv k m a b i ha).trans (by
    by_cases hi : i%2=0
    · rw [power_next m a i ha, power, if_pos hi]
      exact blockHomologyComplementEquiv k m a b ha hb
    · rw [power_next m a i ha, power, if_neg hi]
      have h : m-(m-a)=a := by omega
      rw [h]
      exact blockHomologyComplementSwapEquiv k m a b ha hb)

/-- All positive degrees of the genuine R-linear derived Ext functor
have the same block length, with its kernel and image factors reversed. -/
def positiveExtEquiv (a b i : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    (((Ext R (ModuleCat R) (i+1)).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      Block k m (ell m a b) :=
  (positiveExtQuotientEquiv k m a b i ha).trans (by
    by_cases hi : i%2=0
    · rw [power_next m a i ha, power, if_pos hi]
      exact blockHomologyComplementSwapEquiv k m a b ha hb
    · rw [power_next m a i ha, power, if_neg hi]
      have h : m-(m-a)=a := by omega
      rw [h]
      exact blockHomologyComplementEquiv k m a b ha hb)

/-- The block of length zero is the actual zero module. -/
lemma zero_block_subsingleton : Subsingleton (Block k m 0) := by
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨p,rfl⟩ := block_proj_surj k m 0 y
  exact (block_proj_zero k m 0 (Nat.zero_le _) p).mpr (by simp)

lemma ell_zero_of_free (a b : ℕ) (h : a=m ∨ b=m) : ell m a b = 0 := by
  rcases h with rfl | rfl <;> simp [ell]

theorem positiveTor_zero_of_free (a b i : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (h : a=m ∨ b=m) :
    Subsingleton (((Tor' (ModuleCat R) (i+1)).obj (blockObj k m a)).obj (blockObj k m b)) := by
  haveI : Subsingleton (Block k m (ell m a b)) := by
    rw [ell_zero_of_free m a b h]
    exact zero_block_subsingleton k m
  exact (positiveTorEquiv k m a b i ha hb).injective.subsingleton

theorem positiveExt_zero_of_free (a b i : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (h : a=m ∨ b=m) :
    Subsingleton (((Ext R (ModuleCat R) (i+1)).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) := by
  haveI : Subsingleton (Block k m (ell m a b)) := by
    rw [ell_zero_of_free m a b h]
    exact zero_block_subsingleton k m
  exact (positiveExtEquiv k m a b i ha hb).injective.subsingleton

/-- Degree zero Tor is the cokernel of multiplication by x^a on B,
obtained from the zero outgoing differential of the actual resolution. -/
def zeroTorEquiv (a b : ℕ) (ha : a ≤ m) :
    (((Tor' (ModuleCat R) 0).obj (blockObj k m a)).obj (blockObj k m b)) ≃ₗ[R]
      (Block k m b ⧸ LinearMap.range (blockMul k m a b)) := by
  let P := periodicResolution k m a ha
  let F := tensorRight (blockObj k m b)
  let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let E : C.opcycles 0 ≅ cokernel (C.d 1 0) :=
    IsColimit.coconePointUniqueUpToIso (C.opcyclesIsCokernel (i := 1) (j := 0) (by simp))
      (colimit.isColimit _)
  let e : cokernel (C.d 1 0) ≅ cokernel (blockMulHom k m a b) :=
    cokernel.mapIso _ _ (λ_ (blockObj k m b)) (λ_ (blockObj k m b)) (by
      change F.map (P.complex.d 1 0) ≫ (λ_ (blockObj k m b)).hom =
        (λ_ (blockObj k m b)).hom ≫ blockMulHom k m a b
      rw [periodicResolution_d]
      exact tensor_mul_comm k m _ b)
  exact (P.isoLeftDerivedObj F 0 ≪≫ ChainComplex.isoHomologyι₀ C ≪≫ E ≪≫ e ≪≫
    ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv

/-- Degree zero Ext is the kernel of multiplication by x^a on B,
obtained from the zero incoming differential of the actual Hom complex. -/
def zeroExtEquiv (a b : ℕ) (ha : a ≤ m) :
    (((Ext R (ModuleCat R) 0).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      BlockCycles k m a b := by
  let P := periodicResolution k m a ha
  let C := P.complex.linearYonedaObj R (blockObj k m b)
  let E : C.cycles 0 ≅ kernel (C.d 0 1) :=
    IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel (i := 0) (j := 1) (by simp))
      (limit.isLimit _)
  let e : kernel (C.d 0 1) ≅ kernel (blockMulHom k m a b) :=
    kernel.mapIso _ _ (regularHomEvalIso k m b) (regularHomEvalIso k m b) (by
      rw [ChainComplex.linearYonedaObj_d,periodicResolution_d]
      exact hom_mul_comm k m _ b)
  exact ((@ProjectiveResolution.isoExt (Trunc k m) _ (ModuleCat (Trunc k m)) _ _ _ _ _ P 0 (blockObj k m b)) ≪≫
    C.isoHomologyπ₀.symm ≪≫ E ≪≫ e ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

set_option synthInstance.maxHeartbeats 200000

/-- Evaluation at 1 identifies the ordinary Hom module with the
annihilator of x^a in the target block, via the actual quotient. -/
def blockHomEval (a b : ℕ) :
    (Block k m a →ₗ[R] Block k m b) →ₗ[R] BlockCycles k m a b where
  toFun f := ⟨f ((blockIdeal k m a : Submodule R R).mkQ 1), by
    let q := (blockIdeal k m a : Submodule R R).mkQ
    change (x k m)^a • f (q 1) = 0
    rw [← f.map_smul]
    have h : q ((x k m)^a • (1 : R)) = 0 := by
      change q ((x k m)^a * 1) = 0
      rw [mul_one]
      change Submodule.Quotient.mk (p := (blockIdeal k m a : Submodule R R)) ((x k m)^a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hq : (x k m)^a • q 1 = 0 :=
      (q.map_smul ((x k m)^a) 1).symm.trans h
    exact (congrArg f hq).trans (map_zero f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma blockHomEval_injective (a b : ℕ) : Function.Injective (blockHomEval k m a b) := by
  intro f g h
  let q := (blockIdeal k m a : Submodule R R).mkQ
  have h1 : f (q 1) = g (q 1) := congrArg Subtype.val h
  apply LinearMap.ext
  intro y
  obtain ⟨r,rfl⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective y
  have hq : q r = r • q 1 := by
    rw [← q.map_smul]
    change q r = q (r * 1)
    rw [mul_one]
  change f (q r) = g (q r)
  rw [hq]
  calc
    _ = r • f (q 1) := f.map_smul r (q 1)
    _ = r • g (q 1) := congrArg (fun t => r • t) h1
    _ = _ := (g.map_smul r (q 1)).symm

lemma blockHomEval_surjective (a b : ℕ) : Function.Surjective (blockHomEval k m a b) := by
  intro z
  let L := LinearMap.toSpanSingleton R (Block k m b) z.1
  have hL : (blockIdeal k m a : Submodule R R) ≤ LinearMap.ker L := by
    intro r hr
    have h := z.2
    change (x k m)^a • z.1 = 0 at h
    change r ∈ blockIdeal k m a at hr
    rw [blockIdeal,Ideal.mem_span_singleton] at hr
    obtain ⟨t,rfl⟩ := hr
    change ((x k m)^a * t) • z.1 = 0
    rw [mul_comm]
    exact (mul_smul t ((x k m)^a) z.1).trans (by rw [h,smul_zero])
  let f := (blockIdeal k m a : Submodule R R).liftQ L hL
  refine ⟨f,Subtype.ext ?_⟩
  change L 1 = z.1
  exact LinearMap.toSpanSingleton_apply_one _ _ _

def ordinaryHomEquiv (a b : ℕ) :
    (Block k m a →ₗ[R] Block k m b) ≃ₗ[R] BlockCycles k m a b :=
  LinearEquiv.ofBijective (blockHomEval k m a b)
    ⟨blockHomEval_injective k m a b,blockHomEval_surjective k m a b⟩

/-- The actual zero-degree Ext object identifies with the ordinary Hom
module, in the coordinates used in the textbook. -/
def zeroExtHomEquiv (a b : ℕ) (ha : a ≤ m) :
    (((Ext R (ModuleCat R) 0).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      (Block k m a →ₗ[R] Block k m b) :=
  (zeroExtEquiv k m a b ha).trans (ordinaryHomEquiv k m a b).symm

/-- Equality of submodules, not just of their dimensions: the annihilator
of x^h consists exactly of the multiples of x^(max(0,b-h)). -/
theorem blockMul_kernel_eq_range (h b : ℕ) (hb : b ≤ m) :
    LinearMap.ker (blockMul k m h b) = LinearMap.range (blockMul k m (b-h) b) := by
  ext y
  obtain ⟨p,rfl⟩ := block_proj_surj k m b y
  rw [LinearMap.mem_ker,blockMul_kernel_proj k m h b hb,blockMul_range_proj k m (b-h) b hb,
    Nat.min_eq_right (Nat.sub_le b h)]

/-- The two parity branches are asserted on the actual positive Tor and
Ext objects. In these declarations n=i+1 is the ordinary positive degree. -/
def torOddQuotient (a b i : ℕ) (ha : a ≤ m) (hodd : (i+1)%2=1) :
    (((Tor' (ModuleCat R) (i+1)).obj (blockObj k m a)).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m a (m-a) b := by
  have hi : i%2=0 := by omega
  have h1 : power m a i = a := if_pos hi
  have h2 : power m a (i+1) = m-a := if_neg (by omega)
  have e := positiveTorQuotientEquiv k m a b i ha
  rw [h1,h2] at e
  exact e

def torEvenQuotient (a b i : ℕ) (ha : a ≤ m) (heven : (i+1)%2=0) :
    (((Tor' (ModuleCat R) (i+1)).obj (blockObj k m a)).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m (m-a) a b := by
  have hi : ¬ i%2=0 := by omega
  have h1 : power m a i = m-a := if_neg hi
  have h2 : power m a (i+1) = a := if_pos heven
  have e := positiveTorQuotientEquiv k m a b i ha
  rw [h1,h2] at e
  exact e

def extOddQuotient (a b i : ℕ) (ha : a ≤ m) (hodd : (i+1)%2=1) :
    (((Ext R (ModuleCat R) (i+1)).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m (m-a) a b := by
  have hi : i%2=0 := by omega
  have h1 : power m a i = a := if_pos hi
  have h2 : power m a (i+1) = m-a := if_neg (by omega)
  have e := positiveExtQuotientEquiv k m a b i ha
  rw [h1,h2] at e
  exact e

def extEvenQuotient (a b i : ℕ) (ha : a ≤ m) (heven : (i+1)%2=0) :
    (((Ext R (ModuleCat R) (i+1)).obj (Opposite.op (blockObj k m a))).obj (blockObj k m b)) ≃ₗ[R]
      BlockHomology k m a (m-a) b := by
  have hi : ¬ i%2=0 := by omega
  have h1 : power m a i = m-a := if_neg hi
  have h2 : power m a (i+1) = a := if_pos heven
  have e := positiveExtQuotientEquiv k m a b i ha
  rw [h1,h2] at e
  exact e

end
end MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
