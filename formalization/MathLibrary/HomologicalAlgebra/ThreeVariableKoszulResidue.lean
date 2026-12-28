import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

/-! Three coordinate variables form a regular sequence. The actual
exterior-power Koszul complex tensored with their residue field has
zero differential and exterior basis in every degree. -/
set_option autoImplicit false
open CategoryTheory MvPolynomial Module Set
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.ThreeVariableKoszulResidue
noncomputable section
variable (k : Type) [Field k]

abbrev R := MvPolynomial (Fin 3) k
local instance (priority := 2000) selfModule : Module (R k) (R k) := Semiring.toModule
abbrev Remaining (S : Finset (Fin 3)) := {i : Fin 3 // i ∉ S}
abbrev Q (S : Finset (Fin 3)) := MvPolynomial (Remaining S) k

def ideal (S : Finset (Fin 3)) : Ideal (R k) :=
  Ideal.span ((X : Fin 3 → R k) '' (S : Set (Fin 3)))

def kill (S : Finset (Fin 3)) : R k →ₐ[k] Q k S :=
  aeval fun i => if h : i ∈ S then 0 else X ⟨i,h⟩

def includeVars (S : Finset (Fin 3)) : Q k S →ₐ[k] R k :=
  rename Subtype.val

theorem kill_X_in (S : Finset (Fin 3)) (i : Fin 3) (h : i ∈ S) :
    kill k S (X i) = 0 := by simp [kill,h]

theorem kill_X_out (S : Finset (Fin 3)) (i : Fin 3) (h : i ∉ S) :
    kill k S (X i) = X ⟨i,h⟩ := by simp [kill,h]

theorem ideal_le_ker (S : Finset (Fin 3)) : ideal k S ≤ RingHom.ker (kill k S).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact RingHom.mem_ker.mpr (kill_X_in k S i hi)

def killQuotient (S : Finset (Fin 3)) : R k ⧸ ideal k S →ₐ[k] Q k S :=
  Ideal.Quotient.liftₐ _ (kill k S) (fun _ hr => RingHom.mem_ker.mp (ideal_le_ker k S hr))

def includeQuotient (S : Finset (Fin 3)) : Q k S →ₐ[k] R k ⧸ ideal k S :=
  (Ideal.Quotient.mkₐ k (ideal k S)).comp (includeVars k S)

theorem kill_include (S : Finset (Fin 3)) :
    (killQuotient k S).comp (includeQuotient k S) = AlgHom.id _ _ := by
  ext i
  simp [killQuotient, includeQuotient, includeVars, kill, i.property]

theorem include_kill_on_polynomial (S : Finset (Fin 3)) :
    (includeQuotient k S).comp (kill k S) = Ideal.Quotient.mkₐ k (ideal k S) := by
  ext i
  by_cases hi : i ∈ S
  · rw [AlgHom.comp_apply, kill_X_in _ _ _ hi, map_zero]
    symm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨i,hi,rfl⟩
  · rw [AlgHom.comp_apply, kill_X_out _ _ _ hi]
    simp [includeQuotient, includeVars]

theorem include_kill (S : Finset (Fin 3)) (r : R k ⧸ ideal k S) :
    includeQuotient k S (killQuotient k S r) = r := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact congrArg (fun f : R k →ₐ[k] R k ⧸ ideal k S => f r) (include_kill_on_polynomial k S)

def quotientCoordinates (S : Finset (Fin 3)) : (R k ⧸ ideal k S) ≃ₐ[k] Q k S :=
  AlgEquiv.ofBijective (killQuotient k S) ⟨
    Function.LeftInverse.injective (include_kill k S),
    fun r => ⟨includeQuotient k S r, congrArg
      (fun f : Q k S →ₐ[k] Q k S => f r) (kill_include k S)⟩⟩

theorem variable_regular (S : Finset (Fin 3)) (i : Fin 3) (hi : i ∉ S) :
    Function.Injective (fun z : R k ⧸ ideal k S => Ideal.Quotient.mk (ideal k S) (X i) * z) := by
  intro a b h
  apply (quotientCoordinates k S).injective
  have h' := congrArg (quotientCoordinates k S) h
  simp only [map_mul] at h'
  have he : quotientCoordinates k S (Ideal.Quotient.mk (ideal k S) (X i)) = X ⟨i,hi⟩ :=
    kill_X_out k S i hi
  rw [he] at h'
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero _) h'

theorem ideal_proper (S : Finset (Fin 3)) : ideal k S ≠ ⊤ := by
  intro h
  have h1 : (1 : R k) ∈ ideal k S := by rw [h]; simp
  have hh := RingHom.mem_ker.mp (ideal_le_ker k S h1)
  rw [map_one] at hh
  exact one_ne_zero hh

theorem regular_first :
    Function.Injective (fun z : R k ⧸ ideal k ∅ => Ideal.Quotient.mk (ideal k ∅) (X 0) * z) :=
  variable_regular k ∅ 0 (by simp)
theorem regular_second :
    Function.Injective (fun z : R k ⧸ ideal k {0} => Ideal.Quotient.mk (ideal k {0}) (X 1) * z) :=
  variable_regular k {0} 1 (by decide)
theorem regular_third :
    Function.Injective (fun z : R k ⧸ ideal k {0,1} => Ideal.Quotient.mk (ideal k {0,1}) (X 2) * z) :=
  variable_regular k {0,1} 2 (by decide)

theorem regular_triple :
    Function.Injective (fun z : R k => X 0 * z) ∧
    Function.Injective (fun z : R k ⧸ ideal k {0} => Ideal.Quotient.mk (ideal k {0}) (X 1) * z) ∧
    Function.Injective (fun z : R k ⧸ ideal k {0,1} => Ideal.Quotient.mk (ideal k {0,1}) (X 2) * z) ∧
    ideal k ({0,1,2} : Finset (Fin 3)) ≠ ⊤ :=
  ⟨fun _ _ h => mul_left_cancel₀ (MvPolynomial.X_ne_zero _) h,
    regular_second k, regular_third k, ideal_proper k _⟩

local instance emptyRemaining : IsEmpty (Remaining Finset.univ) := ⟨fun i => i.property (Finset.mem_univ _)⟩

def residue : (R k ⧸ ideal k Finset.univ) ≃ₐ[k] k :=
  (quotientCoordinates k Finset.univ).trans (MvPolynomial.isEmptyAlgEquiv k (Remaining Finset.univ))

def residueEval : R k →+* k := MvPolynomial.eval (fun _ => 0)

theorem residue_compat : (residue k).toRingHom.comp (Ideal.Quotient.mk (ideal k Finset.univ)) =
    residueEval k := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change (residue k) ((Ideal.Quotient.mk (ideal k Finset.univ)) (C a)) = residueEval k (C a)
    rw [show Ideal.Quotient.mk (ideal k Finset.univ) (C a) = algebraMap k (R k ⧸ ideal k Finset.univ) a from rfl]
    simp [residueEval]
  · intro i
    change (residue k) (Ideal.Quotient.mk (ideal k Finset.univ) (X i)) = residueEval k (X i)
    have hz : Ideal.Quotient.mk (ideal k Finset.univ) (X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,Finset.mem_univ _,rfl⟩)
    rw [hz,map_zero]
    simp [residueEval]

local instance residueAlgebra : Algebra (R k) k := (residueEval k).toAlgebra

theorem residueEval_X (i : Fin 3) : algebraMap (R k) k (X i) = 0 := by
  change residueEval k (X i) = 0
  simp [residueEval]

abbrev Index (n : ℕ) := Set.powersetCard (Fin 3) n
abbrev E (n : ℕ) := ⋀[R k]^n (Fin 3 → R k)

def genericWedgeBasis (B : Type) [CommRing B] (n : ℕ) :
    Basis (Index n) B (⋀[B]^n (Fin 3 → B)) :=
  (Pi.basisFun B (Fin 3)).exteriorPower n

def wedgeBasis (n : ℕ) : Basis (Index n) (R k) (E k n) :=
  genericWedgeBasis (R k) n

def eraseIndex {n : ℕ} (s : Index (n+1)) (i : Fin 3) (hi : i ∈ s.val) : Index n :=
  ⟨s.val.erase i, by change (s.val.erase i).card = n; rw [Finset.card_erase_of_mem hi, s.property, Nat.add_sub_cancel]⟩

def position {n : ℕ} (s : Index n) (i : Fin 3) : ℕ :=
  (if (0 : Fin 3) ∈ s.val ∧ 0 < i then 1 else 0) +
    (if (1 : Fin 3) ∈ s.val ∧ 1 < i then 1 else 0) +
    (if (2 : Fin 3) ∈ s.val ∧ 2 < i then 1 else 0)

def d (n : ℕ) : E k (n+1) →ₗ[R k] E k n :=
  (wedgeBasis k (n+1)).constr (R k) fun s =>
    ∑ i : Fin 3, if hi : i ∈ s.val then
      (((-1 : R k) ^ position s i) * X i) • wedgeBasis k n (eraseIndex s i hi) else 0

theorem d_basis (n : ℕ) (s : Index (n+1)) :
    d k n (wedgeBasis k (n+1) s) =
    ∑ i : Fin 3, if hi : i ∈ s.val then
      (((-1 : R k) ^ position s i) * X i) • wedgeBasis k n (eraseIndex s i hi) else 0 := by
  exact (wedgeBasis k (n+1)).constr_basis _ _ _

set_option maxHeartbeats 1200000 in
theorem d_sq (n : ℕ) : (d k n).comp (d k (n+1)) = 0 := by
  apply (wedgeBasis k (n+2)).ext
  intro s
  change d k n (d k (n+1) (wedgeBasis k (n+2) s)) = 0
  have hcard : s.val.card = n+2 := s.property
  have hle := Finset.card_le_univ s.val
  simp at hle
  have hn : n=0 ∨ n=1 := by omega
  rcases hn with rfl | rfl
  · have he : ∀ a : Finset (Fin 3), a.card=2 → a={0,1} ∨ a={0,2} ∨ a={1,2} := by decide
    rcases he s.val hcard with hs | hs | hs
    · have eqs : s = ⟨{0,1}, by change ({0,1} : Finset (Fin 3)).card = 2; decide⟩ := Subtype.ext hs
      rw [eqs]
      simp [d_basis, Fin.sum_univ_three, eraseIndex, position]
      simp only [smul_smul]
      rw [mul_comm (X (1 : Fin 3) : R k) (X (0 : Fin 3))]
      exact add_neg_cancel _
    · have eqs : s = ⟨{0,2}, by change ({0,2} : Finset (Fin 3)).card = 2; decide⟩ := Subtype.ext hs
      rw [eqs]
      simp [d_basis, Fin.sum_univ_three, eraseIndex, position]
      simp only [smul_smul]
      rw [mul_comm (X (2 : Fin 3) : R k) (X (0 : Fin 3))]
      exact add_neg_cancel _
    · have eqs : s = ⟨{1,2}, by change ({1,2} : Finset (Fin 3)).card = 2; decide⟩ := Subtype.ext hs
      rw [eqs]
      simp [d_basis, Fin.sum_univ_three, eraseIndex, position]
      simp only [smul_smul]
      rw [mul_comm (X (2 : Fin 3) : R k) (X (1 : Fin 3))]
      exact add_neg_cancel _
  · have he : ∀ a : Finset (Fin 3), a.card=3 → a={0,1,2} := by decide
    have eqs : s = ⟨{0,1,2}, by change ({0,1,2} : Finset (Fin 3)).card = 3; decide⟩ := Subtype.ext (he s.val hcard)
    rw [eqs]
    simp [d_basis, Fin.sum_univ_three, eraseIndex, position]
    simp only [smul_smul]
    rw [mul_comm (X (1 : Fin 3) : R k) (X (0 : Fin 3)),
      mul_comm (X (2 : Fin 3) : R k) (X (0 : Fin 3)),
      mul_comm (X (2 : Fin 3) : R k) (X (1 : Fin 3))]
    let v0 := wedgeBasis k 1 ⟨{0}, by change ({0} : Finset (Fin 3)).card=1; decide⟩
    let v1 := wedgeBasis k 1 ⟨{1}, by change ({1} : Finset (Fin 3)).card=1; decide⟩
    let v2 := wedgeBasis k 1 ⟨{2}, by change ({2} : Finset (Fin 3)).card=1; decide⟩
    change ((X 0 * X 1 : R k) • v2 + -((X 0 * X 2 : R k) • v1)) +
      ((X 1 * X 2 : R k) • v0 + -((X 0 * X 1 : R k) • v2)) +
      ((X 0 * X 2 : R k) • v1 + -((X 1 * X 2 : R k) • v0)) = 0
    abel

def koszul : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of (R k) (E k n)) (fun n => ModuleCat.ofHom (d k n))
    (by intro n; apply ModuleCat.hom_ext; exact d_sq k n)

theorem koszul_d (n : ℕ) : (koszul k).d (n+1) n = ModuleCat.ofHom (d k n) :=
  ChainComplex.of_d _ _ _ _

abbrev Base (n : ℕ) := k ⊗[R k] E k n

def baseBasis (n : ℕ) : Basis (Index n) k (Base k n) :=
  (wedgeBasis k n).baseChange k

def baseD (n : ℕ) : Base k (n+1) →ₗ[R k] Base k n :=
  TensorProduct.map LinearMap.id (d k n)

theorem baseD_zero (n : ℕ) : baseD k n = 0 := by
  apply TensorProduct.ext'
  intro a w
  let L : E k (n+1) →ₗ[R k] Base k n :=
    (baseD k n).comp (TensorProduct.mk (R k) k (E k (n+1)) a)
  have hL : L = 0 := by
    apply (wedgeBasis k (n+1)).ext
    intro s
    change a ⊗ₜ[R k] (d k n (wedgeBasis k (n+1) s)) = 0
    rw [d_basis, TensorProduct.tmul_sum]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hz : (((-1 : R k) ^ position s i) * X i) • a = 0 := by
        rw [Algebra.smul_def, map_mul, residueEval_X, mul_zero,zero_mul]
      rw [hz, TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_zero]
  exact congrArg (fun f : E k (n+1) →ₗ[R k] Base k n => f w) hL

def baseComplex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of (R k) (Base k n)) (fun n => ModuleCat.ofHom (baseD k n))
    (by intro n; change ModuleCat.ofHom (baseD k (n+1)) ≫ ModuleCat.ofHom (baseD k n) = 0; rw [baseD_zero,baseD_zero]; exact Limits.zero_comp)

theorem baseComplex_d (n : ℕ) : (baseComplex k).d (n+1) n = ModuleCat.ofHom (baseD k n) :=
  ChainComplex.of_d _ _ _ _

theorem baseComplex_d_zero (i j : ℕ) : (baseComplex k).d i j = 0 := by
  by_cases h : i=j+1
  · subst i
    rw [baseComplex_d,baseD_zero]; rfl
  · exact HomologicalComplex.shape _ _ _ (by exact fun he => h he.symm)

open MonoidalCategory in
def tensorKoszul : ChainComplex (ModuleCat (R k)) ℕ :=
  ((tensorLeft (ModuleCat.of (R k) k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (koszul k)

open MonoidalCategory in
def tensorKoszulIso : tensorKoszul k ≅ baseComplex k := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) ?_
  intro i j hj
  change j+1=i at hj
  subst i
  simp only [Iso.refl_hom, baseComplex_d]
  change ModuleCat.ofHom (baseD k j) =
    (tensorLeft (ModuleCat.of (R k) k)).map ((koszul k).d (j+1) j)
  rw [koszul_d]
  rfl

def baseHomology (n : ℕ) :
    (baseComplex k).homology n ≅ ModuleCat.of (R k) (Base k n) := by
  let S := (baseComplex k).sc n
  let hd := ShortComplex.HomologyData.ofZeros S (baseComplex_d_zero k _ _) (baseComplex_d_zero k _ _)
  exact hd.left.homologyIso

def baseCoordinates (n : ℕ) : Base k n ≃ₗ[k] (Index n → k) :=
  Algebra.TensorProduct.equivPiOfFiniteBasis k (wedgeBasis k n)

theorem exterior_count (n : ℕ) : Nat.card (Index n) = Nat.choose 3 n := by
  rw [Set.powersetCard.card]
  simp

def baseRankCoordinates (n : ℕ) : Base k n ≃ₗ[k] (Fin (Nat.choose 3 n) → k) := by
  let e : Index n ≃ Fin (Nat.choose 3 n) :=
    (Finite.equivFinOfCardEq (exterior_count n))
  exact (baseCoordinates k n).trans (LinearEquiv.funCongrLeft k k e.symm)

def baseHomologyCoordinates (n : ℕ) :
    (baseComplex k).homology n ≅ ModuleCat.of (R k) (Fin (Nat.choose 3 n) → k) :=
  baseHomology k n ≪≫ ((baseRankCoordinates k n).restrictScalars (R k)).toModuleIso

def tensorHomologyCoordinates (n : ℕ) :
    (tensorKoszul k).homology n ≅ ModuleCat.of (R k) (Fin (Nat.choose 3 n) → k) :=
  HomologicalComplex.homologyMapIso (tensorKoszulIso k) n ≪≫ baseHomologyCoordinates k n

theorem rank_values : Nat.choose 3 0=1 ∧ Nat.choose 3 1=3 ∧
    Nat.choose 3 2=3 ∧ Nat.choose 3 3=1 := by decide

theorem rank_higher_zero (n : ℕ) (hn : 3<n) : Nat.choose 3 n=0 :=
  Nat.choose_eq_zero_of_lt hn

theorem homology_higher_zero (n : ℕ) (hn : 3 < n) :
    Limits.IsZero ((baseComplex k).homology n) := by
  have h := rank_higher_zero n hn
  haveI : IsEmpty (Fin (Nat.choose 3 n)) := by rw [h]; infer_instance
  exact (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin (Nat.choose 3 n) → k))).of_iso
    (baseHomologyCoordinates k n)

end
end MathLibrary.HomologicalAlgebra.ThreeVariableKoszulResidue
