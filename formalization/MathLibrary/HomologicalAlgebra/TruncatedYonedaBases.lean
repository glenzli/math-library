import MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
import MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
import Mathlib.Tactic

/-!
# Actual coefficient spaces for truncated Yoneda classes
Independent continuation of theorem 21.2: use the actual contravariant Ext
long exact sequence to identify odd/even coefficient modules of the genuine
Yoneda extension generators, not the old additive derived Ext model.
-/

namespace MathLibrary.HomologicalAlgebra.TruncatedYonedaBases

open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "Xbar" => x k m
abbrev E (a c n : ℕ) := Abelian.Ext (M k m a) (M k m c) n

/-- The first connecting map as a genuine linear map from Hom to Ext¹. -/
def firstMap (a b c : ℕ) (hab : a+b=m) :
    (M k m b ⟶ M k m c) →ₗ[R] E k m a c 1 where
  toFun f := (delta k m a b hab).comp (Abelian.Ext.mk₀ f) (add_zero 1)
  map_add' f g := by
    rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
  map_smul' r f := by
    have h : Abelian.Ext.mk₀ (r • f) = r • Abelian.Ext.mk₀ f := Abelian.Ext.mk₀_smul r f
    change (delta k m a b hab).comp (Abelian.Ext.mk₀ (r • f)) _ =
      r • (delta k m a b hab).comp (Abelian.Ext.mk₀ f) _
    exact (congrArg (fun z => (delta k m a b hab).comp z (add_zero 1)) h).trans
      (Abelian.Ext.comp_smul _ _ _ _)

theorem firstMap_surjective (a b c : ℕ) (hab : a+b=m) :
    Function.Surjective (firstMap k m a b c hab) := by
  intro z
  letI : Projective (S k m a b hab).X₂ := by
    change Projective (Reg k m)
    infer_instance
  have hz : (Abelian.Ext.mk₀ (S k m a b hab).g).comp z (zero_add 1) = 0 :=
    Abelian.Ext.eq_zero_of_projective _
  obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ (S_exact k m a b hab)
    (M k m c) z hz (show 1+0=1 by decide)
  refine ⟨Abelian.Ext.homEquiv₀ w, ?_⟩
  change (delta k m a b hab).comp (Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ w)) (add_zero 1) = z
  rw [Abelian.Ext.mk₀_homEquiv₀_apply]
  exact hw

theorem firstMap_kernel_iff (a b c : ℕ) (hab : a+b=m) (f : M k m b ⟶ M k m c) :
    firstMap k m a b c hab f = 0 ↔
      ∃ L : Reg k m ⟶ M k m c, (S k m a b hab).f ≫ L = f := by
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₁
      (S_exact k m a b hab) (M k m c) (Abelian.Ext.mk₀ f) rfl hz
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply w, Abelian.Ext.mk₀_comp_mk₀] at hw
    exact ⟨Abelian.Ext.homEquiv₀ w, (Abelian.Ext.mk₀_bijective _ _).1 hw⟩
  · rintro ⟨L,rfl⟩
    change (delta k m a b hab).comp
      (Abelian.Ext.mk₀ ((S k m a b hab).f ≫ L)) (add_zero 1) = 0
    have hmk : Abelian.Ext.mk₀ ((S k m a b hab).f ≫ L) =
        (Abelian.Ext.mk₀ (S k m a b hab).f).comp (Abelian.Ext.mk₀ L) rfl :=
      (Abelian.Ext.mk₀_comp_mk₀ _ _).symm
    calc
      _ = (delta k m a b hab).comp
          ((Abelian.Ext.mk₀ (S k m a b hab).f).comp (Abelian.Ext.mk₀ L) rfl) _ :=
        congrArg (fun z => (delta k m a b hab).comp z (add_zero 1)) hmk
      _ = ((delta k m a b hab).comp (Abelian.Ext.mk₀ (S k m a b hab).f) (add_zero 1)).comp
          (Abelian.Ext.mk₀ L) (add_zero 1) :=
        (Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
      _ = 0 := by
        have h := (S_exact k m a b hab).extClass_comp
        change (delta k m a b hab).comp (Abelian.Ext.mk₀ (S k m a b hab).f) (add_zero 1) = 0 at h
        rw [h]
        simp

/-- Restriction from the regular module into its quotient M_a is zero. -/
theorem restrict_to_self_zero (a b : ℕ) (hab : a+b=m) (L : Reg k m ⟶ M k m a) :
    (S k m a b hab).f ≫ L = 0 := by
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  change L.hom (inj k m a b hab (gen k m b)) = 0
  rw [inj_gen]
  have h := L.hom.map_smul (Xbar^a) (show Reg k m from (1 : R))
  have h1 : Xbar^a • (show Reg k m from (1 : R)) = (show Reg k m from Xbar^a) := by
    change Xbar^a*1=Xbar^a
    exact mul_one _
  rw [h1] at h
  exact h.trans (power_annihilates k m a a (by omega) _)

/-- The actual map from Hom(M_b,M_a) to Ext¹(M_a,M_a) is an isomorphism. -/
def firstSelfEquiv (a b : ℕ) (hab : a+b=m) :
    (M k m b ⟶ M k m a) ≃ₗ[R] E k m a a 1 := by
  refine LinearEquiv.ofBijective (firstMap k m a b a hab) ⟨?_, firstMap_surjective k m a b a hab⟩
  intro f g h
  have h' : firstMap k m a b a hab (f-g) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨L,hL⟩ := (firstMap_kernel_iff k m a b a hab (f-g)).mp h'
  rw [restrict_to_self_zero] at hL
  exact sub_eq_zero.mp hL.symm

theorem firstSelfEquiv_eta (a b : ℕ) (hab : a+b=m) :
    firstSelfEquiv k m a b hab (powHom k m b a (a-b) (by omega)) = eta k m a b hab := rfl

/-- Evaluation gives the true cyclic relation-module annihilator. -/
def firstSelfAnn (a b : ℕ) (hab : a+b=m) :
    E k m a a 1 ≃ₗ[R] BlockCycles k m b a :=
  (firstSelfEquiv k m a b hab).symm.trans
    (ModuleCat.homLinearEquiv.trans (ordinaryHomEquiv k m b a))

theorem firstSelfAnn_eta (a b : ℕ) (hab : a+b=m) :
    (firstSelfAnn k m a b hab (eta k m a b hab)).val =
      Xbar^(a-b) • gen k m a := by
  change ((ordinaryHomEquiv k m b a)
    (((firstSelfEquiv k m a b hab).symm (eta k m a b hab)).hom)).val = _
  rw [← firstSelfEquiv_eta k m a b hab, LinearEquiv.symm_apply_apply]
  exact powerMap_gen k m b a (a-b) (by omega)

/-- The whole coefficient module for the actual first class, as a quotient
of the regular ring by the correct annihilator. -/
def oddCoefficient (a b : ℕ) (hab : a+b=m) : Block k m (min a b) →ₗ[R] E k m a a 1 :=
  (blockIdeal k m (min a b) : Submodule R R).liftQ
    (LinearMap.toSpanSingleton R _ (eta k m a b hab)) (by
      intro r hr
      change r ∈ blockIdeal k m (min a b) at hr
      rw [blockIdeal, Ideal.mem_span_singleton] at hr
      obtain ⟨w,rfl⟩ := hr
      change (Xbar^(min a b)*w) • eta k m a b hab = 0
      rw [mul_comm,mul_smul,eta_annihilator,smul_zero])

theorem oddCoefficient_q (a b : ℕ) (hab : a+b=m) (r : R) :
    oddCoefficient k m a b hab (q k m (min a b) r) = r • eta k m a b hab := rfl

theorem oddCoefficient_gen (a b : ℕ) (hab : a+b=m) :
    oddCoefficient k m a b hab (gen k m (min a b)) = eta k m a b hab := by
  rw [gen,oddCoefficient_q,one_smul]

theorem oddCoefficient_injective (a b : ℕ) (hab : a+b=m) :
    Function.Injective (oddCoefficient k m a b hab) := by
  apply LinearMap.ker_eq_bot.1
  apply bot_unique
  intro z hz
  obtain ⟨p,rfl⟩ := block_proj_surj k m (min a b) z
  change oddCoefficient k m a b hab (q k m (min a b) (red k m p)) = 0 at hz
  rw [oddCoefficient_q] at hz
  have hy := congrArg (firstSelfAnn k m a b hab) hz
  rw [map_smul, map_zero] at hy
  have h := congrArg Subtype.val hy
  change (red k m p) • (firstSelfAnn k m a b hab (eta k m a b hab)).val = 0 at h
  rw [firstSelfAnn_eta] at h
  change blockRed k m a (red k m p * (Xbar^(a-b)*1)) = 0 at h
  rw [mul_one,mul_comm,x_pow_red] at h
  have hd := (block_proj_zero k m a (by omega) (Polynomial.X^(a-b)*p)).mp h
  have hd' := (pow_mul_dvd_iff k (a-b) a p).mp hd
  have he : a-(a-b)=min a b := by omega
  rw [he] at hd'
  exact (block_proj_zero k m (min a b) (by omega) p).mpr hd'

theorem oddCoefficient_surjective (a b : ℕ) (hab : a+b=m) :
    Function.Surjective (oddCoefficient k m a b hab) := by
  intro z
  let y := firstSelfAnn k m a b hab z
  have hy : y.val ∈ LinearMap.range (blockMul k m (a-b) a) := by
    rw [← blockMul_kernel_eq_range k m b a (by omega)]
    exact y.property
  obtain ⟨v,hv⟩ := hy
  obtain ⟨r,hr⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective v
  refine ⟨q k m (min a b) r, ?_⟩
  rw [oddCoefficient_q]
  apply (firstSelfAnn k m a b hab).injective
  apply Subtype.ext
  rw [(firstSelfAnn k m a b hab).map_smul]
  change r • (firstSelfAnn k m a b hab (eta k m a b hab)).val = y.val
  rw [← hr] at hv
  rw [firstSelfAnn_eta]
  change blockRed k m a (r*(Xbar^(a-b)*1)) = y.val
  change blockRed k m a (Xbar^(a-b)*r) = y.val at hv
  rw [mul_one,mul_comm]
  exact hv

def oddEquiv (a b : ℕ) (hab : a+b=m) : Block k m (min a b) ≃ₗ[R] E k m a a 1 :=
  LinearEquiv.ofBijective (oddCoefficient k m a b hab)
    ⟨oddCoefficient_injective k m a b hab, oddCoefficient_surjective k m a b hab⟩

theorem oddEquiv_gen (a b : ℕ) (hab : a+b=m) :
    oddEquiv k m a b hab (gen k m (min a b)) = eta k m a b hab :=
  oddCoefficient_gen k m a b hab

/-- Compose the actual first connecting map for the complementary syzygy
with the positive degree shift. This is a real linear map to Ext². -/
def evenFactor (a b : ℕ) (hab : a+b=m) :
    (M k m a ⟶ M k m a) →ₗ[R] E k m a a 2 :=
  (shiftPositive k m a b a 0 hab).toLinearMap.comp
    (firstMap k m b a a (by omega))

theorem evenFactor_id (a b : ℕ) (hab : a+b=m) :
    evenFactor k m a b hab (𝟙 (M k m a)) = zeta k m a b hab := by
  change (delta k m a b hab).comp
    ((delta k m b a (by omega)).comp (Abelian.Ext.mk₀ (𝟙 (M k m a))) (add_zero 1)) rfl = _
  rw [Abelian.Ext.comp_mk₀_id]
  rfl

theorem evenFactor_surjective (a b : ℕ) (hab : a+b=m) :
    Function.Surjective (evenFactor k m a b hab) :=
  (shiftPositive k m a b a 0 hab).surjective.comp (firstMap_surjective k m b a a (by omega))

theorem evenFactor_kernel_iff (a b : ℕ) (hab : a+b=m) (f : M k m a ⟶ M k m a) :
    evenFactor k m a b hab f = 0 ↔
      ∃ L : Reg k m ⟶ M k m a, (S k m b a (by omega)).f ≫ L = f := by
  trans firstMap k m b a a (by omega) f = 0
  · constructor
    · intro h
      apply (shiftPositive k m a b a 0 hab).injective
      exact h.trans ((shiftPositive k m a b a 0 hab).map_zero).symm
    · intro h
      change (shiftPositive k m a b a 0 hab) (firstMap k m b a a (by omega) f) = 0
      rw [h,map_zero]
  · exact firstMap_kernel_iff k m b a a (by omega) f

/-- The true coefficient quotient for the actual two-fold splice class. -/
def evenCoefficient (a b : ℕ) (hab : a+b=m) : Block k m (min a b) →ₗ[R] E k m a a 2 :=
  (blockIdeal k m (min a b) : Submodule R R).liftQ
    (LinearMap.toSpanSingleton R _ (zeta k m a b hab)) (by
      intro r hr
      change r ∈ blockIdeal k m (min a b) at hr
      rw [blockIdeal, Ideal.mem_span_singleton] at hr
      obtain ⟨w,rfl⟩ := hr
      change (Xbar^(min a b)*w) • zeta k m a b hab = 0
      rw [mul_comm,mul_smul,zeta_annihilator,smul_zero])

theorem evenCoefficient_q (a b : ℕ) (hab : a+b=m) (r : R) :
    evenCoefficient k m a b hab (q k m (min a b) r) = r • zeta k m a b hab := rfl

theorem evenCoefficient_gen (a b : ℕ) (hab : a+b=m) :
    evenCoefficient k m a b hab (gen k m (min a b)) = zeta k m a b hab := by
  rw [gen,evenCoefficient_q,one_smul]

/-- Each endomorphism of the cyclic block is actual scalar multiplication. -/
theorem cyclicEnd_scalar (a : ℕ) (f : M k m a ⟶ M k m a) :
    ∃ r : R, f = r • 𝟙 (M k m a) := by
  obtain ⟨r,hr⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective (f.hom (gen k m a))
  refine ⟨r, ?_⟩
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  change f.hom (gen k m a) = r • gen k m a
  rw [← block_q_eq_smul_gen]
  exact hr.symm

theorem evenCoefficient_surjective (a b : ℕ) (hab : a+b=m) :
    Function.Surjective (evenCoefficient k m a b hab) := by
  intro z
  obtain ⟨f,rfl⟩ := evenFactor_surjective k m a b hab z
  obtain ⟨r,rfl⟩ := cyclicEnd_scalar k m a f
  refine ⟨q k m (min a b) r, ?_⟩
  rw [evenCoefficient_q, map_smul, evenFactor_id]

theorem evenCoefficient_injective (a b : ℕ) (hab : a+b=m) :
    Function.Injective (evenCoefficient k m a b hab) := by
  apply LinearMap.ker_eq_bot.1
  apply bot_unique
  intro z hz
  obtain ⟨p,rfl⟩ := block_proj_surj k m (min a b) z
  change evenCoefficient k m a b hab (q k m (min a b) (red k m p)) = 0 at hz
  rw [evenCoefficient_q] at hz
  have hx : evenFactor k m a b hab ((red k m p) • 𝟙 (M k m a)) = 0 := by
    rw [map_smul,evenFactor_id]
    exact hz
  obtain ⟨L,hL⟩ := (evenFactor_kernel_iff k m a b hab _).mp hx
  have h := congrArg (fun f : M k m a ⟶ M k m a => f.hom (gen k m a)) hL
  change L.hom (inj k m b a (by omega) (gen k m a)) = (red k m p) • gen k m a at h
  rw [inj_gen] at h
  have he := L.hom.map_smul (Xbar^b) (show Reg k m from (1 : R))
  have h1 : Xbar^b • (show Reg k m from (1 : R)) = (show Reg k m from Xbar^b) := by
    change Xbar^b*1 = Xbar^b
    exact mul_one _
  rw [h1] at he
  have hq := he.symm.trans h
  have hmemb : blockProj k m a p ∈ LinearMap.range (blockMul k m b a) := by
    refine ⟨L.hom (show Reg k m from (1 : R)), ?_⟩
    change Xbar^b • L.hom 1 = blockRed k m a (red k m p)
    change Xbar^b • L.hom 1 = blockRed k m a (red k m p * 1) at hq
    rw [mul_one] at hq
    exact hq
  exact (block_proj_zero k m (min a b) (by omega) p).mpr
    ((blockMul_range_proj k m b a (by omega) p).mp hmemb)

def evenEquiv (a b : ℕ) (hab : a+b=m) : Block k m (min a b) ≃ₗ[R] E k m a a 2 :=
  LinearEquiv.ofBijective (evenCoefficient k m a b hab)
    ⟨evenCoefficient_injective k m a b hab, evenCoefficient_surjective k m a b hab⟩

theorem evenEquiv_gen (a b : ℕ) (hab : a+b=m) :
    evenEquiv k m a b hab (gen k m (min a b)) = zeta k m a b hab :=
  evenCoefficient_gen k m a b hab

/-- Evaluation at 1 identifies the true endomorphism module with the cyclic
block itself; every such endomorphism is scalar multiplication. -/
def endoEval (a : ℕ) : (M k m a ⟶ M k m a) ≃ₗ[R] Block k m a := by
  let ev : (M k m a ⟶ M k m a) →ₗ[R] Block k m a :=
    { toFun f := f.hom (gen k m a)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine LinearEquiv.ofBijective ev ⟨?_,?_⟩
  · intro f g h
    apply ModuleCat.hom_ext
    apply cyclic_map_ext k m
    exact h
  · intro y
    obtain ⟨r,hr⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective y
    refine ⟨r • 𝟙 (M k m a), ?_⟩
    change r • gen k m a = y
    rw [← block_q_eq_smul_gen]
    exact hr

theorem endoEval_apply (a : ℕ) (f : M k m a ⟶ M k m a) :
    endoEval k m a f = f.hom (gen k m a) := rfl

def zeroEquiv (a : ℕ) : Block k m a ≃ₗ[R] E k m a a 0 :=
  (endoEval k m a).symm.trans (Abelian.Ext.linearEquiv₀ («R» := Trunc k m) (X := M k m a) (Y := M k m a)).symm

theorem zeroEquiv_gen (a : ℕ) :
    zeroEquiv k m a (gen k m a) = Abelian.Ext.mk₀ (𝟙 (M k m a)) := by
  change (Abelian.Ext.linearEquiv₀ («R» := Trunc k m) (X := M k m a) (Y := M k m a)).symm
    ((endoEval k m a).symm (gen k m a)) = _
  have he : (endoEval k m a).symm (gen k m a) = 𝟙 (M k m a) :=
    (endoEval k m a).symm_apply_eq.mpr rfl
  rw [he]
  rfl

/-- Actual two-degree shift starting at any positive degree. -/
def zetaShiftAt (a b d : ℕ) (hab : a+b=m) (hd : 0<d) :
    E k m a a d ≃ₗ[R] E k m a a (d+2) := by
  cases d with
  | zero => omega
  | succ n => exact zetaShift k m a b a n hab

theorem zetaShiftAt_apply (a b d : ℕ) (hab : a+b=m) (hd : 0<d) (z : E k m a a d) :
    zetaShiftAt k m a b d hab hd z = (zeta k m a b hab).comp z (by omega) := by
  cases d with
  | zero => omega
  | succ n => exact zetaShift_apply k m a b a n hab z

/-- Recursive degree, so the actual recursive Yoneda powers have exact
dependent indices without introducing a second multiplication. -/
def degree (d : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 => degree d j+2

theorem degree_formula (d j : ℕ) : degree d j = d+2*j := by
  induction j with
  | zero => simp [degree]
  | succ j ih => simp [degree, ih, Nat.mul_succ, Nat.add_assoc]

theorem degree_pos (d j : ℕ) (hd : 0<d) : 0<degree d j := by
  rw [degree_formula]
  omega

/-- Genuine repeated multiplication by ζ in the actual Ext groups. -/
def zetaIterate (a b d : ℕ) (hab : a+b=m) (z : E k m a a d) :
    (j : ℕ) → E k m a a (degree d j)
  | 0 => z
  | j+1 => (zeta k m a b hab).comp (zetaIterate a b d hab z j) (by
      change 2+degree d j=degree d j+2
      omega)

/-- Iterating true ζ-shift preserves the complete coefficient module. -/
def iterEquiv (a b d : ℕ) (hab : a+b=m) (hd : 0<d)
    (e : Block k m (min a b) ≃ₗ[R] E k m a a d) :
    (j : ℕ) → Block k m (min a b) ≃ₗ[R] E k m a a (degree d j)
  | 0 => e
  | j+1 => (iterEquiv a b d hab hd e j).trans
      (zetaShiftAt k m a b (degree d j) hab (degree_pos d j hd))

theorem iterEquiv_gen (a b d : ℕ) (hab : a+b=m) (hd : 0<d)
    (e : Block k m (min a b) ≃ₗ[R] E k m a a d) (j : ℕ) :
    iterEquiv k m a b d hab hd e j (gen k m (min a b)) =
      zetaIterate k m a b d hab (e (gen k m (min a b))) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change zetaShiftAt k m a b (degree d j) hab _ (iterEquiv k m a b d hab hd e j (gen k m (min a b))) = _
    rw [ih, zetaShiftAt_apply]
    rfl

def oddIterEquiv (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    Block k m (min a b) ≃ₗ[R] E k m a a (degree 1 j) :=
  iterEquiv k m a b 1 hab (by decide) (oddEquiv k m a b hab) j

def evenIterEquiv (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    Block k m (min a b) ≃ₗ[R] E k m a a (degree 2 j) :=
  iterEquiv k m a b 2 hab (by decide) (evenEquiv k m a b hab) j

theorem oddIter_gen (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    oddIterEquiv k m a b hab j (gen k m (min a b)) =
      zetaIterate k m a b 1 hab (eta k m a b hab) j := by
  rw [oddIterEquiv, iterEquiv_gen, oddEquiv_gen]

theorem evenIter_gen (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    evenIterEquiv k m a b hab j (gen k m (min a b)) =
      zetaIterate k m a b 2 hab (zeta k m a b hab) j := by
  rw [evenIterEquiv, iterEquiv_gen, evenEquiv_gen]

/- Coefficient bases over the actual ground field, transported from the
already checked monomial basis of the genuine truncated block. -/
open MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives

def extObject (a d : ℕ) : ModuleCat R := ModuleCat.of R (E k m a a d)

def transportedPowerBasis (a d l : ℕ) (hl : l≤m)
    (e : Block k m l ≃ₗ[R] E k m a a d) :
    Module.Basis (Fin l) k (scalarObj k m (extObject k m a d)) :=
  (blockPowerBasis k m l hl).map ((blockRestrictionIso k m l).symm.toLinearEquiv.trans
    (scalarLinearEquiv k m (A := M k m l) (B := extObject k m a d) e))

theorem transportedPowerBasis_repr (a d l : ℕ) (hl : l≤m)
    (e : Block k m l ≃ₗ[R] E k m a a d) (i : Fin l) :
    (transportedPowerBasis k m a d l hl e i : E k m a a d) = Xbar^(i : ℕ) • e (gen k m l) := by
  rw [transportedPowerBasis, Module.Basis.map_apply]
  change e (blockPowerBasis k m l hl i) = _
  rw [blockPowerBasis_apply]
  have h : blockProj k m l (Polynomial.X^(i : ℕ)) = Xbar^(i : ℕ) • gen k m l := by
    change blockRed k m l (red k m (Polynomial.X^(i : ℕ))) =
      blockRed k m l (Xbar^(i : ℕ)*1)
    rw [mul_one, x, map_pow]
  rw [h, map_smul]

/-- Actual zero, positive odd, positive even k-bases in every degree. -/
def zeroBasis (a : ℕ) (ha : a≤m) :
    Module.Basis (Fin a) k (scalarObj k m (extObject k m a 0)) :=
  transportedPowerBasis k m a 0 a ha (zeroEquiv k m a)

def oddBasis (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    Module.Basis (Fin (min a b)) k (scalarObj k m (extObject k m a (degree 1 j))) :=
  transportedPowerBasis k m a (degree 1 j) (min a b) (by omega)
    (oddIterEquiv k m a b hab j)

def evenBasis (a b : ℕ) (hab : a+b=m) (j : ℕ) :
    Module.Basis (Fin (min a b)) k (scalarObj k m (extObject k m a (degree 2 j))) :=
  transportedPowerBasis k m a (degree 2 j) (min a b) (by omega)
    (evenIterEquiv k m a b hab j)

theorem zeroBasis_repr (a : ℕ) (ha : a≤m) (i : Fin a) :
    (zeroBasis k m a ha i : E k m a a 0) =
      Xbar^(i : ℕ) • Abelian.Ext.mk₀ (𝟙 (M k m a)) := by
  rw [zeroBasis,transportedPowerBasis_repr,zeroEquiv_gen]

theorem oddBasis_repr (a b : ℕ) (hab : a+b=m) (j : ℕ) (i : Fin (min a b)) :
    (oddBasis k m a b hab j i : E k m a a (degree 1 j)) =
      Xbar^(i : ℕ) • zetaIterate k m a b 1 hab (eta k m a b hab) j := by
  rw [oddBasis,transportedPowerBasis_repr,oddIter_gen]

theorem evenBasis_repr (a b : ℕ) (hab : a+b=m) (j : ℕ) (i : Fin (min a b)) :
    (evenBasis k m a b hab j i : E k m a a (degree 2 j)) =
      Xbar^(i : ℕ) • zetaIterate k m a b 2 hab (zeta k m a b hab) j := by
  rw [evenBasis,transportedPowerBasis_repr,evenIter_gen]

end

end MathLibrary.HomologicalAlgebra.TruncatedYonedaBases

/-! The source theorem’s concrete m=5, a=2 example in the actual Ext ring. -/
namespace MathLibrary.HomologicalAlgebra.TruncatedYonedaBases.Example
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
open MathLibrary.HomologicalAlgebra.TruncatedYonedaBases
open CategoryTheory CategoryTheory.Limits
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
universe u
variable (k : Type u) [Field k]
local notation "η" => eta k 5 2 3 (by decide)
local notation "ζ" => zeta k 5 2 3 (by decide)
local notation "Xbar" => x k 5
def eta2 : E k 5 2 2 2 := (η).comp η rfl
def eta3 : E k 5 2 2 3 := (eta2 k).comp η rfl
def eta4 : E k 5 2 2 4 := (eta2 k).comp (eta2 k) rfl
theorem eta2_eq : eta2 k = Xbar • ζ := by
  simpa [eta2] using eta_square_smul k 5 2 3 (by decide)
theorem eta2_nonzero : eta2 k ≠ 0 := by
  rw [eta2_eq]
  have hb := evenBasis_repr k 5 2 3 (by decide) 0 (⟨1,by decide⟩ : Fin (min 2 3))
  have h := (evenBasis k 5 2 3 (by decide) 0).ne_zero (⟨1,by decide⟩ : Fin (min 2 3))
  change (_ : E k 5 2 2 2) ≠ 0 at h
  rw [hb] at h
  simpa only [pow_one, zetaIterate] using h
theorem eta3_eq : eta3 k = Xbar • (ζ).comp η rfl := by
  rw [eta3,eta2_eq,Abelian.Ext.smul_comp]
theorem eta3_nonzero : eta3 k ≠ 0 := by
  rw [eta3_eq]
  have hb := oddBasis_repr k 5 2 3 (by decide) 1 (⟨1,by decide⟩ : Fin (min 2 3))
  have h := (oddBasis k 5 2 3 (by decide) 1).ne_zero (⟨1,by decide⟩ : Fin (min 2 3))
  change (_ : E k 5 2 2 3) ≠ 0 at h
  rw [hb] at h
  simpa only [pow_one, zetaIterate] using h
theorem eta4_zero : eta4 k = 0 := by
  rw [eta4,eta2_eq,Abelian.Ext.smul_comp,Abelian.Ext.comp_smul,smul_smul]
  have h : (Xbar*Xbar) • (ζ).comp ζ rfl = 0 := by
    rw [← pow_two,← Abelian.Ext.smul_comp]
    have hz : Xbar^2 • ζ = 0 := zeta_annihilator k 5 2 3 (by decide)
    rw [hz]
    simp
  exact h
theorem eta4_iter_eq : (eta3 k).comp η rfl = eta4 k := by
  unfold eta4 eta3 eta2
  exact Abelian.Ext.comp_assoc _ _ _ rfl rfl rfl
theorem zeta_powers_nonzero (j : ℕ) :
    zetaIterate k 5 2 3 2 (by decide) ζ j ≠ 0 := by
  have hb := evenBasis_repr k 5 2 3 (by decide) j (⟨0,by decide⟩ : Fin (min 2 3))
  have h := (evenBasis k 5 2 3 (by decide) j).ne_zero (⟨0,by decide⟩ : Fin (min 2 3))
  change (_ : E k 5 2 2 (degree 2 j)) ≠ 0 at h
  rw [hb] at h
  simpa only [pow_zero,one_smul] using h
end
end MathLibrary.HomologicalAlgebra.TruncatedYonedaBases.Example
