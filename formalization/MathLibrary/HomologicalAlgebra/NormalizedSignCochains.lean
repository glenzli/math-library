import MathLibrary.HomologicalAlgebra.CyclicGroupTrivialCoefficients
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Tactic

/-! The actual normalized inhomogeneous cochains for the order-two sign
representation. Degenerate inputs cancel in adjacent faces in every
degree, including zero. -/
set_option autoImplicit false
open CategoryTheory
namespace MathLibrary.HomologicalAlgebra.NormalizedSignCochains
noncomputable section

section Tuples
variable {G : Type} [Group G] {n : ℕ}

def delete (i : Fin (n+1)) (x : Fin (n+1) → G) (k : Fin n) : G :=
  if k.val < i.val then x k.castSucc else x k.succ

theorem contract_at_one (x : Fin (n+1) → G) (i : Fin (n+1)) (hi : x i = 1) :
    Fin.contractNth i (· * ·) x = delete i x := by
  funext k
  rcases lt_trichotomy k.val i.val with hk | hk | hk
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hk, delete, if_pos hk]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hk, delete, if_neg (by omega)]
    have he : k.castSucc = i := Fin.ext hk
    rw [he, hi, one_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hk, delete, if_neg (by omega)]

theorem contract_before_one (x : Fin (n+1) → G) (i j : Fin (n+1))
    (hj : j.val+1=i.val) (hi : x i=1) :
    Fin.contractNth j (· * ·) x = delete i x := by
  funext k
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hk, delete, if_pos (by omega)]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hk, delete, if_pos (by omega)]
    have he : k.succ = i := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [he, hi, mul_one]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hk, delete, if_neg (by omega)]

theorem contract_other_one (x : Fin (n+1) → G) (i j : Fin (n+1))
    (hi : x i=1) (hji : j ≠ i) (hpred : j.val+1 ≠ i.val) :
    ∃ k : Fin n, Fin.contractNth j (· * ·) x k = 1 := by
  have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
  by_cases hj : j.val < i.val
  · let k : Fin n := ⟨i.val-1, by omega⟩
    have hji' : j.val < k.val := by dsimp [k]; omega
    have he : k.succ = i := Fin.ext (by dsimp [k]; omega)
    exact ⟨k, by rw [Fin.contractNth_apply_of_gt _ _ _ _ hji', he, hi]⟩
  · let k : Fin n := ⟨i.val, by omega⟩
    have hji' : k.val < j.val := by dsimp [k]; omega
    have he : k.castSucc = i := Fin.ext rfl
    exact ⟨k, by rw [Fin.contractNth_apply_of_lt _ _ _ _ hji', he, hi]⟩

end Tuples

abbrev C2 := ℤˣ
abbrev t : C2 := CyclicGroupTrivialCoefficients.generator
abbrev sign := CyclicGroupTrivialCoefficients.sign
abbrev Cochains (n : ℕ) := (Fin n → C2) → ℤ

def normalized (n : ℕ) : Submodule ℤ (Cochains n) where
  carrier := {f | ∀ x i, x i = 1 → f x = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by intro x i hi; change f x + g x = 0; rw [hf x i hi,hg x i hi, add_zero]
  smul_mem' r f hf := by intro x i hi; change r * _ = 0; rw [hf x i hi,mul_zero]

def allT (n : ℕ) : Fin n → C2 := fun _ => t

def fromInteger (n : ℕ) (a : ℤ) : normalized n :=
  ⟨fun x => if x = allT n then a else 0, by
    intro x i hi
    have hn : x ≠ allT n := by
      intro he
      have hh := congrFun he i
      rw [hi] at hh
      exact (by decide : (1 : C2) ≠ t) hh
    exact if_neg hn⟩

theorem normalized_value (n : ℕ) (f : normalized n) (x : Fin n → C2) :
    f.val x = if x = allT n then f.val (allT n) else 0 := by
  split
  · rename_i hx; rw [hx]
  · rename_i hx
    have he : ∃ i, x i = 1 := by
      by_contra! hv
      apply hx
      funext i
      rcases Int.units_eq_one_or (x i) with h | h
      · exact False.elim (hv i h)
      · exact h
    obtain ⟨i, hi⟩ := he
    exact f.property x i hi

def normalizedCoordinates (n : ℕ) : normalized n ≃ₗ[ℤ] ℤ where
  toFun f := f.val (allT n)
  invFun := fromInteger n
  left_inv f := by apply Subtype.ext; funext x; exact (normalized_value n f x).symm
  right_inv a := by simp [fromInteger]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (n : ℕ) : Cochains n →ₗ[ℤ] Cochains (n+1) :=
  (inhomogeneousCochains.d sign n).hom

theorem delta_actual (n : ℕ) (f : Cochains n) :
    ((groupCohomology.inhomogeneousCochains sign).d n (n+1)) f = delta n f := by
  rw [groupCohomology.inhomogeneousCochains.d_def]
  rfl

theorem delta_formula (n : ℕ) (f : Cochains n) (x : Fin (n+1) → C2) :
    delta n f x = sign.ρ (x 0) (f (fun i => x i.succ)) +
      ∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) * f (Fin.contractNth j (· * ·) x) := rfl

/-- The actual differential preserves normalization. The proof cancels
the two exceptional faces and shows every other face still contains 1. -/
theorem delta_preserves (n : ℕ) (f : normalized n) : delta n f.val ∈ normalized (n+1) := by
  intro x i hi
  rw [delta_formula]
  by_cases hz : i = 0
  · subst i
    have hs : Fin.contractNth (0 : Fin (n+1)) (· * ·) x = fun k => x k.succ := by
      rw [contract_at_one x 0 hi]
      funext k; simp [delete]
    have hsum : (∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) * f.val (Fin.contractNth j (· * ·) x)) =
        -(f.val (fun k => x k.succ)) := by
      rw [Finset.sum_eq_single 0]
      · rw [hs]; simp
      · intro j _ hj
        obtain ⟨k,hk⟩ := contract_other_one x 0 j hi hj (by simp)
        rw [f.property _ k hk, mul_zero]
      · simp
    rw [hi,map_one,hsum]
    change f.val (fun k => x k.succ) + -f.val (fun k => x k.succ) = 0
    exact add_neg_cancel _
  · let p : Fin (n+1) := ⟨i.val-1, by omega⟩
    have hp : p.val+1=i.val := by dsimp [p]; have := Fin.pos_iff_ne_zero.mpr hz; omega
    have hpi : p ≠ i := by intro he; have := congrArg Fin.val he; omega
    have ht : f.val (fun k => x k.succ) = 0 := by
      let k : Fin n := ⟨i.val-1, by omega⟩
      have he : k.succ = i := Fin.ext (by dsimp [k]; omega)
      exact f.property _ k (by rw [he,hi])
    have hsum : (∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) * f.val (Fin.contractNth j (· * ·) x)) = 0 := by
      let S : Finset (Fin (n+1)) := {p,i}
      have hsub : S ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (by
        intro j _ hj
        have h1 : j ≠ i := by intro h; apply hj; simp [S,h]
        have h2 : j.val+1 ≠ i.val := by
          intro h
          have he : j = p := Fin.ext (by omega)
          apply hj; simp [S,he]
        obtain ⟨k,hk⟩ := contract_other_one x i j hi h1 h2
        rw [f.property _ k hk,mul_zero])]
      rw [Finset.sum_pair hpi, contract_before_one x i p hp hi, contract_at_one x i hi, hp, pow_succ]
      ring
    rw [ht,map_zero,hsum,add_zero]

theorem t_square : t*t = 1 := by decide

theorem allT_d (n : ℕ) (f : normalized n) :
    delta n f.val (allT (n+1)) =
      (-1 : ℤ) * f.val (allT n) + (-1 : ℤ) ^ (n+1) * f.val (allT n) := by
  rw [delta_formula]
  have htail : (fun i : Fin n => allT (n+1) i.succ) = allT n := rfl
  rw [htail]
  change sign.ρ t (f.val (allT n)) + _ = _
  rw [CyclicGroupTrivialCoefficients.sign_generator_apply]
  have hlast : Fin.contractNth (Fin.last n) (· * ·) (allT (n+1)) = allT n := by
    funext k
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    rfl
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [hlast]; simp
  · intro j _ hj
    have hjlt : j.val < n := by
      have hne : j.val ≠ n := by intro h; apply hj; exact Fin.ext h
      omega
    let k : Fin n := ⟨j.val,hjlt⟩
    have he : Fin.contractNth j (· * ·) (allT (n+1)) k = 1 := by
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
      exact t_square
    rw [f.property _ k he,mul_zero]
  · simp

def normalizedDelta (n : ℕ) : normalized n →ₗ[ℤ] normalized (n+1) :=
  { toFun f := ⟨delta n f.val,delta_preserves n f⟩
    map_add' f h := by apply Subtype.ext; exact (delta n).map_add _ _
    map_smul' r f := by apply Subtype.ext; exact (delta n).map_smul r _ }

theorem normalized_delta_even (n : ℕ) (hn : Even n) (f : normalized n) :
    normalizedCoordinates (n+1) (normalizedDelta n f) = (-2 : ℤ) * normalizedCoordinates n f := by
  change delta n f.val (allT (n+1)) = (-2 : ℤ) * f.val (allT n)
  rw [allT_d, pow_succ, hn.neg_one_pow]
  ring

theorem normalized_delta_odd (n : ℕ) (hn : Odd n) (f : normalized n) :
    normalizedCoordinates (n+1) (normalizedDelta n f) = 0 := by
  change delta n f.val (allT (n+1)) = 0
  rw [allT_d, pow_succ, hn.neg_one_pow]
  ring

theorem normalizedDelta_sq (n : ℕ) :
    (normalizedDelta (n+1)).comp (normalizedDelta n) = 0 := by
  apply LinearMap.ext
  intro f
  apply (normalizedCoordinates (n+2)).injective
  change normalizedCoordinates (n+2) (normalizedDelta (n+1) (normalizedDelta n f)) =
    normalizedCoordinates (n+2) 0
  rw [map_zero]
  by_cases he : Even n
  · exact normalized_delta_odd (n+1) (he.add_odd (by decide : Odd 1)) _
  · have ho := Nat.not_even_iff_odd.mp he
    rw [normalized_delta_even (n+1) (ho.add_odd (by decide : Odd 1)), normalized_delta_odd n ho, mul_zero]

/-- The actual normalized subcomplex in every degree. -/
def normalizedComplex : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (normalized n))
    (fun n => ModuleCat.ofHom (normalizedDelta n)) (by
      intro n
      apply ModuleCat.hom_ext
      exact normalizedDelta_sq n)

theorem normalizedComplex_d (n : ℕ) : normalizedComplex.d n (n+1) = ModuleCat.ofHom (normalizedDelta n) :=
  CochainComplex.of_d _ _ _ _

open Rep.FiniteCyclicGroup in
/-- Evaluation at the unique nondegenerate tuple gives an isomorphism
of the normalized cochain complex and the actual cyclic resolution
cochain complex. -/
def normalizedPeriodicIso : normalizedComplex ≅ moduleCatCochainComplex sign t := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (normalizedCoordinates n).toModuleIso) ?_
  intro i j hj
  change i+1 = j at hj
  subst j
  rw [normalizedComplex_d]
  by_cases he : Even i
  · rw [CyclicGroupTrivialCoefficients.sign_cochain_d_even i he]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (normalized_delta_even i he f).symm
  · have ho := Nat.not_even_iff_odd.mp he
    rw [CyclicGroupTrivialCoefficients.sign_cochain_d_odd i ho]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (normalized_delta_odd i ho f).symm

open Rep.FiniteCyclicGroup in
/-- A true comparison of the cohomology of the normalized subcomplex
with Mathlib group cohomology, through the periodic resolution. -/
def normalizedCohomologyIso (n : ℕ) :
    normalizedComplex.homology n ≅ groupCohomology sign n :=
  HomologicalComplex.homologyMapIso normalizedPeriodicIso n ≪≫
    (HomologicalComplex.homologyMapIso (homResolutionIso sign t
      CyclicGroupTrivialCoefficients.generator_generates) n).symm ≪≫
    (groupCohomologyIso sign n
      (resolution ℤ t CyclicGroupTrivialCoefficients.generator_generates)).symm

theorem cohom_even_isZero (n : ℕ) (hn : Even n) :
    Limits.IsZero (groupCohomology sign n) :=
  CyclicGroupTrivialCoefficients.signEven_isZero n hn

def cohom_odd (n : ℕ) (hn : Odd n) :
    groupCohomology sign n ≅ ModuleCat.of ℤ (ZMod 2) :=
  CyclicGroupTrivialCoefficients.signOddCoordinate n hn

theorem normalized_even_isZero (n : ℕ) (hn : Even n) :
    Limits.IsZero (normalizedComplex.homology n) :=
  (cohom_even_isZero n hn).of_iso (normalizedCohomologyIso n)

def normalized_odd (n : ℕ) (hn : Odd n) :
    normalizedComplex.homology n ≅ ModuleCat.of ℤ (ZMod 2) :=
  normalizedCohomologyIso n ≪≫ cohom_odd n hn

end
end MathLibrary.HomologicalAlgebra.NormalizedSignCochains
