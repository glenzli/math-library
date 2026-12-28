import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-! The direct averaging contraction of homogeneous group cochains,
without using transfer, for coefficients on which multiplication by the
cardinality of the finite group is invertible. -/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Finsupp
open scoped BigOperators

namespace MathLibrary.HomologicalAlgebra.HomogeneousBarAverage

noncomputable section
variable (k G : Type) [CommRing k] [Group G] [Fintype G]

abbrev P := Rep.standardComplex k G
abbrev Tuple (n : ℕ) := Fin (n+1) → G

def basis (n : ℕ) (c : Tuple G n) : (P k G).X n := Finsupp.single c 1

/-- Prefix every possible element, without dividing in the integral group
ring. Division will act on coefficients, not on the bar resolution. -/
def prefixUnderlying (n : ℕ) :
    (P k G).X n →ₗ[k] (P k G).X (n+1) :=
  Finsupp.linearCombination k (fun c : Tuple G n =>
    ∑ x : G, basis k G (n+1) (Fin.cons x c))

theorem prefix_basis (n : ℕ) (c : Tuple G n) :
    prefixUnderlying k G n (basis k G n c) =
      ∑ x : G, basis k G (n+1) (Fin.cons x c) := by
  change Finsupp.linearCombination k (fun c : Tuple G n =>
    ∑ x : G, basis k G (n+1) (Fin.cons x c)) (Finsupp.single c (1:k)) = _
  rw [Finsupp.linearCombination_single, one_smul]

omit [Fintype G] in
theorem basis_action (n : ℕ) (g : G) (c : Tuple G n) :
    ((P k G).X n).ρ g (basis k G n c) = basis k G n (fun i => g*c i) := by
  change Representation.ofMulAction k G (Tuple G n) g (Finsupp.single c 1) = _
  rw [Representation.ofMulAction_single]
  rfl

theorem prefix_equivariant (n : ℕ) (g : G) :
    (prefixUnderlying k G n).comp (((P k G).X n).ρ g) =
      (((P k G).X (n+1)).ρ g).comp (prefixUnderlying k G n) := by
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  change prefixUnderlying k G n (((P k G).X n).ρ g (basis k G n c)) =
    ((P k G).X (n+1)).ρ g (prefixUnderlying k G n (basis k G n c))
  rw [basis_action, prefix_basis, prefix_basis, map_sum]
  simp_rw [basis_action]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- A genuine equivariant prefix-sum morphism on the homogeneous resolution. -/
def prefixMap (n : ℕ) : (P k G).X n ⟶ (P k G).X (n+1) :=
  Rep.ofHom ⟨prefixUnderlying k G n, prefix_equivariant k G n⟩

omit [Group G] [Fintype G] in
/-- Delete the newly prefixed element. -/
theorem delete_zero {n : ℕ} (x : G) (c : Tuple G n) :
    Fin.cons x c ∘ (0 : Fin (n+2)).succAbove = c := by
  funext i
  rfl

omit [Group G] [Fintype G] in
/-- Delete an old element instead: its index is shifted up by one. -/
theorem delete_old {n : ℕ} (x : G) (c : Tuple G (n+1)) (i : Fin (n+2)) :
    Fin.cons x c ∘ i.succ.succAbove = Fin.cons x (c ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change (Fin.cons x c : Fin (n+3) → G) (i.succ.succAbove 0) = x
    rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
    rfl
  · have h : i.succ.succAbove k.succ = (i.succAbove k).succ := by
      apply Fin.ext
      by_cases hh : k.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ hh,
          Fin.succAbove_of_castSucc_lt _ _ (by exact Fin.succ_lt_succ_iff.mpr hh)]
        rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp hh),
          Fin.succAbove_of_le_castSucc _ _ (by exact Fin.succ_le_succ_iff.mpr (Fin.not_lt.mp hh))]
    change (Fin.cons x c : Fin (n+3) → G) (i.succ.succAbove k.succ) = (c ∘ i.succAbove) k
    rw [h, Fin.cons_succ]
    rfl

omit [Fintype G] in
/-- The actual alternating deletion differential evaluated on its free basis. -/
theorem d_basis (n : ℕ) (c : Tuple G (n+1)) :
    ((P k G).d (n+1) n).hom (basis k G (n+1) c) =
      ∑ i : Fin (n+2), ((-1 : k) ^ (i : ℕ)) • basis k G n (c ∘ i.succAbove) := by
  rw [Rep.standardComplex.d_apply]
  change Rep.standardComplex.d k G (n+1) (Finsupp.single c 1) =
    ∑ i : Fin (n+2), ((-1 : k) ^ (i : ℕ)) • Finsupp.single (c ∘ i.succAbove) 1
  rw [Rep.standardComplex.d_of]
  simp only [smul_single, smul_eq_mul, mul_one]

omit [Fintype G] in
/-- For every fixed prefix x, deleting the first entry is the identity.
The other deletion terms carry the opposite signs. -/
theorem d_prefix_one (n : ℕ) (c : Tuple G (n+1)) (x : G) :
    ((P k G).d (n+2) (n+1)).hom (basis k G (n+2) (Fin.cons x c)) =
      basis k G (n+1) c -
      ∑ i : Fin (n+2), ((-1 : k) ^ (i : ℕ)) •
        basis k G (n+1) (Fin.cons x (c ∘ i.succAbove)) := by
  rw [d_basis, Fin.sum_univ_succ, delete_zero]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [delete_old, Fin.val_succ, pow_succ]
  simp

/-- The integral, equivariant homotopy identity before coefficient division. -/
theorem prefix_identity (n : ℕ) :
    prefixMap k G (n+1) ≫ (P k G).d (n+2) (n+1) +
      (P k G).d (n+1) n ≫ prefixMap k G n =
      Fintype.card G • 𝟙 ((P k G).X (n+1)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  change ((P k G).d (n+2) (n+1)).hom (prefixUnderlying k G (n+1) (basis k G (n+1) c)) +
    prefixUnderlying k G n (((P k G).d (n+1) n).hom (basis k G (n+1) c)) =
      Fintype.card G • basis k G (n+1) c
  rw [prefix_basis, map_sum]
  simp_rw [d_prefix_one]
  rw [d_basis, map_sum]
  simp_rw [map_smul, prefix_basis]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]
  abel

variable (A : Rep k G)
variable (h : Function.Bijective (fun v : A => Fintype.card G • v))

/-- The cardinality map on coefficients. Only its bijectivity is assumed. -/
def scale : A →ₗ[k] A := Fintype.card G • LinearMap.id

/-- The actual inverse of the cardinality map on the coefficient module. -/
def scaleIso : A ≃ₗ[k] A :=
  LinearEquiv.ofBijective (scale k G A) h

theorem scale_inverse (v : A) :
    Fintype.card G • (scaleIso k G A h).symm v = v :=
  (scaleIso k G A h).apply_symm_apply v

theorem inverse_scale (v : A) :
    (scaleIso k G A h).symm (Fintype.card G • v) = v :=
  (scaleIso k G A h).symm_apply_apply v

/-- Inverting the scalar map preserves equivariance, by injectivity of the
actual cardinality multiplication. -/
def divide : A ⟶ A := Rep.ofHom ⟨(scaleIso k G A h).symm.toLinearMap, fun g => by
  apply LinearMap.ext
  intro v
  change (scaleIso k G A h).symm (A.ρ g v) = A.ρ g ((scaleIso k G A h).symm v)
  apply h.1
  change Fintype.card G • (scaleIso k G A h).symm (A.ρ g v) =
    Fintype.card G • A.ρ g ((scaleIso k G A h).symm v)
  rw [scale_inverse, ← map_nsmul, scale_inverse]⟩

theorem divide_nsmul : Fintype.card G • divide k G A h = 𝟙 A := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change Fintype.card G • (scaleIso k G A h).symm v = v
  exact scale_inverse k G A h v

/-- True homogeneous Hom cochains using Mathlib's standard resolution. -/
abbrev C := (P k G).linearYonedaObj k A

/-- The averaging operation S : Cⁿ⁺¹ → Cⁿ defined on actual equivariant
maps. The division is on coefficients, not on integral chains. -/
def S (n : ℕ) : (C k G A).X (n+1) →ₗ[k] (C k G A).X n where
  toFun f := prefixMap k G n ≫ f ≫ divide k G A h
  map_add' f g := by
    let f' : (P k G).X (n+1) ⟶ A := f
    let g' : (P k G).X (n+1) ⟶ A := g
    change prefixMap k G n ≫ (f'+g') ≫ divide k G A h =
      (prefixMap k G n ≫ f' ≫ divide k G A h) + (prefixMap k G n ≫ g' ≫ divide k G A h)
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by
    let f' : (P k G).X (n+1) ⟶ A := f
    change prefixMap k G n ≫ (r • f') ≫ divide k G A h =
      r • (prefixMap k G n ≫ f' ≫ divide k G A h)
    rw [Linear.smul_comp, Linear.comp_smul]

/-- This is exactly the textbook averaging formula on tuples. -/
theorem S_basis (n : ℕ) (f : (C k G A).X (n+1)) (c : Tuple G n) :
    ((S k G A h n) f).hom (basis k G n c) =
      (scaleIso k G A h).symm (∑ x : G, f.hom (basis k G (n+1) (Fin.cons x c))) := by
  change (scaleIso k G A h).symm (f.hom (prefixUnderlying k G n (basis k G n c))) = _
  rw [prefix_basis,map_sum]

omit [Fintype G] in
/-- The true Hom differential is composition with the actual bar differential. -/
theorem delta (n : ℕ) (f : (C k G A).X n) :
    ((C k G A).d n (n+1)) f = (P k G).d (n+1) n ≫ f := by
  rw [ChainComplex.linearYonedaObj_d]
  rfl

/-- The direct, actual positive-degree cochain contraction, without transfer. -/
theorem contraction (n : ℕ) (f : (C k G A).X (n+1)) :
    S k G A h (n+1) (((C k G A).d (n+1) (n+2)) f) +
      ((C k G A).d n (n+1)) (S k G A h n f) = f := by
  rw [delta,delta]
  let f' : (P k G).X (n+1) ⟶ A := f
  change (prefixMap k G (n+1) ≫ ((P k G).d (n+2) (n+1) ≫ f') ≫ divide k G A h) +
    ((P k G).d (n+1) n ≫ (prefixMap k G n ≫ f' ≫ divide k G A h)) = f'
  calc
    _ = ((prefixMap k G (n+1) ≫ (P k G).d (n+2) (n+1) +
        (P k G).d (n+1) n ≫ prefixMap k G n) ≫ f' ≫ divide k G A h) := by
      rw [Preadditive.add_comp]
      simp only [Category.assoc]
    _ = _ := by
      rw [prefix_identity, Preadditive.nsmul_comp,Category.id_comp,
        ← Preadditive.comp_nsmul, divide_nsmul, Category.comp_id]

include h in
theorem exact_positive (n : ℕ) : (C k G A).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro f
  constructor
  · intro hf
    change ((C k G A).d (n+1) (n+2)) f = 0 at hf
    refine ⟨S k G A h n f, ?_⟩
    change ((C k G A).d n (n+1)) (S k G A h n f) = f
    have hh := contraction k G A h n f
    rw [hf, map_zero, zero_add] at hh
    exact hh
  · rintro ⟨a,rfl⟩
    have hh := congrArg (fun m : (C k G A).X n ⟶ (C k G A).X (n+2) => m a)
      ((C k G A).d_comp_d n (n+1) (n+2))
    exact hh

include h in
/-- Vanishing of the actual Mathlib group-cohomology objects in every
positive degree, by the actual homogeneous standard resolution. -/
theorem positive_cohomology_zero (n : ℕ) : IsZero (groupCohomology A (n+1)) := by
  apply IsZero.of_iso _ (groupCohomologyIso A (n+1) (Rep.standardResolution k G))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact exact_positive k G A h n

end

/-- Exact integral-coefficient formulation of the textbook exercise for
every finite group, without requiring a chosen enumeration as data. -/
theorem integral_positive_cohomology_zero (H : Type) [Group H] [Finite H]
    (B : Rep ℤ H) (hb : Function.Bijective (fun v : B => Nat.card H • v))
    (n : ℕ) : IsZero (groupCohomology B (n+1)) := by
  letI := Fintype.ofFinite H
  exact positive_cohomology_zero ℤ H B (by simpa only [Nat.card_eq_fintype_card] using hb) n

end MathLibrary.HomologicalAlgebra.HomogeneousBarAverage
