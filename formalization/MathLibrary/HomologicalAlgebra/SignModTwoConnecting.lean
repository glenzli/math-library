import MathLibrary.HomologicalAlgebra.NormalizedSignCochains
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Tactic

/-! The actual connecting homomorphisms for the sign lattice modulo two.
The normalized representative is lifted in the full group cochain
complex, and is detected by summing over all tuples over the two-element
group. -/
set_option autoImplicit false
open CategoryTheory groupCohomology
open MathLibrary.HomologicalAlgebra.NormalizedSignCochains
namespace MathLibrary.HomologicalAlgebra.SignModTwoConnecting
noncomputable section

abbrev modTwo : Rep ℤ C2 := Rep.trivial ℤ C2 (ZMod 2)

def twice : sign ⟶ sign := (2 : ℤ) • 𝟙 sign

theorem twice_apply (a : ℤ) : twice.hom a = 2*a := rfl

def reduce : sign ⟶ modTwo :=
  Rep.ofHom ⟨(Int.castAddHom (ZMod 2)).toIntLinearMap, by
    intro g
    apply LinearMap.ext
    intro a
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · change ((sign.ρ t a : ℤ) : ZMod 2) = (a : ZMod 2)
      rw [CyclicGroupTrivialCoefficients.sign_generator_apply]
      rw [Int.cast_neg]
      have h : (2 : ZMod 2) = 0 := by decide
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul, h, zero_mul]⟩

theorem reduce_apply (a : ℤ) : reduce.hom a = (a : ZMod 2) := rfl

def coefficientSequence : ShortComplex (Rep ℤ C2) :=
  ShortComplex.mk twice reduce (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change ((2*a : ℤ) : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨a,rfl⟩)

theorem representation_exact_of_function {k G : Type} [CommRing k] [Group G]
    (S : ShortComplex (Rep k G))
    (he : ∀ x : S.X₂, S.g.hom x = 0 ↔ ∃ y : S.X₁, S.f.hom y = x) : S.Exact := by
  apply (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact he

theorem coefficientSequence_shortExact : coefficientSequence.ShortExact := by
  refine { exact := representation_exact_of_function coefficientSequence ?_, mono_f := ?_, epi_g := ?_ }
  · change ∀ x : ℤ, (x : ZMod 2)=0 ↔ ∃ y : ℤ, 2*y=x
    intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr (fun y => eq_comm)
  · rw [Rep.mono_iff_injective]
    change Function.Injective (fun y : ℤ => 2*y)
    intro a b h
    change (2 : ℤ)*a = 2*b at h
    omega
  · rw [Rep.epi_iff_surjective]
    change Function.Surjective (fun y : ℤ => (y : ZMod 2))
    exact ZMod.intCast_surjective

theorem modTwo_card : Fintype.card C2 = 2 := by decide

def modTwoCoordinate (n : ℕ) : groupCohomology modTwo n ≅ ModuleCat.of ℤ (ZMod 2) :=
  CyclicGroupTrivialCoefficients.modularCoordinate (by rw [modTwo_card]) t
    CyclicGroupTrivialCoefficients.generator_generates n

def connecting (n : ℕ) : groupCohomology modTwo n ⟶ groupCohomology sign (n+1) :=
  groupCohomology.δ coefficientSequence_shortExact n (n+1) rfl

theorem connecting_mono (n : ℕ) (hn : Even n) : Mono (connecting n) :=
  groupCohomology.mono_δ_of_isZero coefficientSequence_shortExact n (cohom_even_isZero n hn)

theorem connecting_isIso (n : ℕ) (hn : Even n) : IsIso (connecting n) := by
  haveI : Mono (connecting n) := connecting_mono n hn
  let e := modTwoCoordinate n
  let e' := cohom_odd (n+1) (hn.add_odd (by decide : Odd 1))
  let f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) := e.inv ≫ connecting n ≫ e'.hom
  haveI : Mono f := inferInstance
  have hu : Function.Injective f := (ModuleCat.mono_iff_injective f).mp inferInstance
  have hs : Function.Surjective f := Finite.injective_iff_surjective.mp hu
  haveI : Epi f := (ModuleCat.epi_iff_surjective f).mpr hs
  haveI : IsIso f := isIso_of_mono_of_epi f
  have he : connecting n = e.hom ≫ f ≫ e'.inv := by simp [f]
  rw [he]
  infer_instance

abbrev Zcoch (n : ℕ) := (Fin n → C2) → ℤ
abbrev Fcoch (n : ℕ) := (Fin n → C2) → ZMod 2

def liftOne (n : ℕ) : Zcoch n := (fromInteger n 1).val
def liftMinusOne (n : ℕ) : Zcoch n := (fromInteger n (-1)).val
def modOne (n : ℕ) : Fcoch n := fun x => ((liftOne n x : ℤ) : ZMod 2)

theorem lift_boundary (n : ℕ) (hn : Even n) :
    (inhomogeneousCochains.d sign n) (liftOne n) = (fun x => 2 * liftMinusOne (n+1) x) := by
  have h : normalizedDelta n (fromInteger n 1) = (2 : ℤ) • fromInteger (n+1) (-1) := by
    apply (normalizedCoordinates (n+1)).injective
    rw [normalized_delta_even n hn, map_smul]
    change (-2 : ℤ) * normalizedCoordinates n (fromInteger n 1) =
      (2 : ℤ) * normalizedCoordinates (n+1) (fromInteger (n+1) (-1))
    have hi (m : ℕ) (a : ℤ) : normalizedCoordinates m (fromInteger m a) = a := by
      exact (normalizedCoordinates m).apply_symm_apply a
    rw [hi,hi]
    decide
  exact congrArg (fun f : normalized (n+1) => f.val) h

theorem lift_cochain (n : ℕ) :
    (cochainsMap (A := sign) (B := modTwo) (MonoidHom.id C2) reduce).f n (liftOne n) = modOne n := rfl

theorem lift_preimage (n : ℕ) (hn : Even n) :
    coefficientSequence.f.hom ∘ liftMinusOne (n+1) =
      (groupCohomology.inhomogeneousCochains sign).d n (n+1) (liftOne n) := by
  rw [groupCohomology.inhomogeneousCochains.d_def]
  exact (lift_boundary n hn).symm

theorem modOne_closed (n : ℕ) (hn : Even n) :
    (groupCohomology.inhomogeneousCochains modTwo).d n (n+1) (modOne n) = 0 := by
  rw [← lift_cochain]
  have hc := congrArg (fun f => f (liftOne n))
    ((cochainsMap (A := sign) (B := modTwo) (MonoidHom.id C2) reduce).comm n (n+1))
  change (groupCohomology.inhomogeneousCochains modTwo).d n (n+1)
    ((cochainsMap (A := sign) (B := modTwo) (MonoidHom.id C2) reduce).f n (liftOne n)) =
    (cochainsMap (A := sign) (B := modTwo) (MonoidHom.id C2) reduce).f (n+1)
      ((groupCohomology.inhomogeneousCochains sign).d n (n+1) (liftOne n)) at hc
  rw [hc,groupCohomology.inhomogeneousCochains.d_def]
  have hb := congrArg (fun z : Zcoch (n+1) => (cochainsMap (A := sign) (B := modTwo) (MonoidHom.id C2) reduce).f (n+1) z) (lift_boundary n hn)
  apply hb.trans
  funext x
  change ((2 * liftMinusOne (n+1) x : ℤ) : ZMod 2) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨liftMinusOne (n+1) x,rfl⟩

def toggle {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (x : Fin n → C2) : Fin n → C2 :=
  fun j => if P j then t * x j else x j

theorem toggle_sq {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (x : Fin n → C2) :
    toggle P (toggle P x) = x := by
  funext j
  by_cases hj : P j
  · simp [toggle,hj]
  · simp [toggle,hj]

theorem toggle_ne {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : Fin n) (hi : P i)
    (x : Fin n → C2) : toggle P x ≠ x := by
  intro h
  have hh := congrFun h i
  change (if P i then t*x i else x i) = x i at hh
  rw [if_pos hi] at hh
  have hh' : t*x i = 1*x i := hh.trans (one_mul _).symm
  exact (by decide : t ≠ 1) (mul_right_cancel hh')

theorem sum_toggle_zero {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : Fin n) (hi : P i)
    (f : Fcoch n) (hf : ∀ x, f (toggle P x) = f x) : ∑ x, f x = 0 := by
  apply Finset.sum_ninvolution (toggle P)
  · intro x; rw [hf,← two_mul]; exact (show (2 : ZMod 2) = 0 by decide).symm ▸ zero_mul _
  · intro x _; exact toggle_ne P i hi x
  · simp
  · exact toggle_sq P

theorem sum_tail_zero (n : ℕ) (f : Fcoch n) :
    ∑ x : Fin (n+1) → C2, f (fun i => x i.succ) = 0 := by
  apply sum_toggle_zero (fun j : Fin (n+1) => j = 0) 0 rfl
  intro x
  congr 1

theorem toggle_contract (n : ℕ) (j : Fin (n+1)) (x : Fin (n+1) → C2) :
    Fin.contractNth j (· * ·) (toggle (fun i => i.val=j.val ∨ i.val=j.val+1) x) =
      Fin.contractNth j (· * ·) x := by
  funext k
  rcases lt_trichotomy k.val j.val with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    change (if k.val=j.val ∨ k.val=j.val+1 then _ else _) = _
    rw [if_neg (by omega)]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h]
    have he : k.castSucc.val=j.val := h
    have he' : k.succ.val=j.val+1 := by simp [h]
    simp only [toggle,he,he',true_or,or_true,if_true]
    calc
      (t*x k.castSucc)*(t*x k.succ) =
        (t*t)*(x k.castSucc*x k.succ) := by ac_rfl
      _ = _ := by rw [t_square,one_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    change (if k.val+1=j.val ∨ k.val+1=j.val+1 then _ else _) = _
    rw [if_neg (by omega)]

theorem sum_contract_zero (n : ℕ) (j : Fin (n+1)) (f : Fcoch n) :
    ∑ x : Fin (n+1) → C2, f (Fin.contractNth j (· * ·) x) = 0 := by
  apply sum_toggle_zero (fun i => i.val=j.val ∨ i.val=j.val+1) j (Or.inl rfl)
  intro x
  rw [toggle_contract]

theorem delta_sum_zero (n : ℕ) (f : Fcoch n) :
    ∑ x : Fin (n+1) → C2, (inhomogeneousCochains.d modTwo n) f x = 0 := by
  change ∑ x : Fin (n+1) → C2, (f (fun i => x i.succ) +
    ∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) • f (Fin.contractNth j (· * ·) x)) = 0
  rw [Finset.sum_add_distrib, sum_tail_zero, zero_add, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.smul_sum, sum_contract_zero,smul_zero]

def sumFunctional (n : ℕ) : ModuleCat.of ℤ (Fcoch n) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom
  { toFun f := ∑ x, f x
    map_add' f g := Finset.sum_add_distrib
    map_smul' r f := by simp [Finset.smul_sum] }

theorem sumFunctional_modOne (n : ℕ) : sumFunctional n (modOne n) = 1 := by
  change ∑ x : Fin n → C2, ((if x = allT n then 1 else 0 : ℤ) : ZMod 2) = 1
  rw [Finset.sum_eq_single (allT n)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

def detect (n : ℕ) : groupCohomology modTwo n ⟶ ModuleCat.of ℤ (ZMod 2) := by
  let S := (groupCohomology.inhomogeneousCochains modTwo).sc n
  apply S.descHomology (S.iCycles ≫ sumFunctional n)
  rw [← Category.assoc, ShortComplex.toCycles_i]
  cases n with
  | zero =>
    change (groupCohomology.inhomogeneousCochains modTwo).d ((ComplexShape.up ℕ).prev 0) 0 ≫ sumFunctional 0 = 0
    rw [CochainComplex.prev_nat_zero]
    rw [HomologicalComplex.shape _ _ _ (by decide)]
    exact Limits.zero_comp
  | succ n =>
    change (groupCohomology.inhomogeneousCochains modTwo).d ((ComplexShape.up ℕ).prev (n+1)) (n+1) ≫ sumFunctional (n+1) = 0
    rw [CochainComplex.prev_nat_succ]
    rw [groupCohomology.inhomogeneousCochains.d_def]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact delta_sum_zero n f

theorem detect_π (n : ℕ) : π modTwo n ≫ detect n = iCocycles modTwo n ≫ sumFunctional n :=
  ShortComplex.π_descHomology _ _ _

def modOneClass (n : ℕ) (hn : Even n) : groupCohomology modTwo n :=
  π modTwo n (cocyclesMk (modOne n) (by simpa using modOne_closed n hn))

theorem modOneClass_detect (n : ℕ) (hn : Even n) : detect n (modOneClass n hn) = 1 := by
  have hw := congrArg (fun f => f (cocyclesMk (modOne n) (by simpa using modOne_closed n hn))) (detect_π n)
  change detect n (modOneClass n hn) = sumFunctional n (iCocycles modTwo n
    (cocyclesMk (modOne n) (by simpa using modOne_closed n hn))) at hw
  rw [iCocycles_mk] at hw
  exact hw.trans (sumFunctional_modOne n)

theorem modOneClass_ne_zero (n : ℕ) (hn : Even n) : modOneClass n hn ≠ 0 := by
  intro hh
  have h := modOneClass_detect n hn
  rw [hh,map_zero] at h
  exact (by decide : (0 : ZMod 2) ≠ 1) h

def liftedMinusClass (n : ℕ) (hn : Even n) : groupCohomology sign (n+1) :=
  π sign (n+1) (cocyclesMkOfCompEqD coefficientSequence_shortExact (lift_preimage n hn))

/-- The real connecting map sends the mod-two normalized lift to the
negative unit in the next (odd) degree. -/
theorem connecting_lift (n : ℕ) (hn : Even n) :
    connecting n (modOneClass n hn) = liftedMinusClass n hn :=
  δ_apply coefficientSequence_shortExact rfl (modOne n) (modOne_closed n hn)
    (liftOne n) (lift_cochain n) (liftMinusOne (n+1)) (lift_preimage n hn)

theorem liftedMinusClass_ne_zero (n : ℕ) (hn : Even n) : liftedMinusClass n hn ≠ 0 := by
  intro hh
  rw [← connecting_lift n hn] at hh
  haveI : Mono (connecting n) := connecting_mono n hn
  have hi := (ModuleCat.mono_iff_injective (connecting n)).mp inferInstance
  apply modOneClass_ne_zero n hn
  apply hi
  rw [hh]
  exact ((connecting n).hom.map_zero).symm

theorem modOne_coordinate (n : ℕ) (hn : Even n) :
    (modTwoCoordinate n).hom (modOneClass n hn) = (1 : ZMod 2) := by
  have hh : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  apply hh
  intro hz
  have hi := (ModuleCat.mono_iff_injective (modTwoCoordinate n).hom).mp inferInstance
  apply modOneClass_ne_zero n hn
  apply hi
  rw [hz]
  exact ((modTwoCoordinate n).hom.hom.map_zero).symm

theorem liftedMinus_coordinate (n : ℕ) (hn : Even n) :
    (cohom_odd (n+1) (hn.add_odd (by decide : Odd 1))).hom (liftedMinusClass n hn) = (1 : ZMod 2) := by
  let e := cohom_odd (n+1) (hn.add_odd (by decide : Odd 1))
  have hh : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  apply hh
  intro hz
  have hi := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  apply liftedMinusClass_ne_zero n hn
  apply hi
  change e.hom (liftedMinusClass n hn)=e.hom 0
  rw [show e.hom (liftedMinusClass n hn)=0 from hz]
  exact (e.hom.hom.map_zero).symm

end
end MathLibrary.HomologicalAlgebra.SignModTwoConnecting
