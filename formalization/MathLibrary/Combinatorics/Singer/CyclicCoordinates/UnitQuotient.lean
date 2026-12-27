import MathLibrary.Combinatorics.Singer.ProjectiveCount.KernelDirections
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace MathLibrary.Combinatorics.Singer

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Two extension units have the same quotient class exactly when their vectors
differ by a base-field unit scalar. -/
theorem unit_quotient_eq_iff_smul (x y : Lˣ) :
    QuotientGroup.mk' (base_scalar_units K L) x = QuotientGroup.mk' (base_scalar_units K L) y ↔
      ∃ u : Kˣ, (u : K) • (y : L) = (x : L) := by
  constructor
  · intro h
    obtain ⟨z, hz, heq⟩ := (QuotientGroup.mk'_eq_mk' (base_scalar_units K L)).mp h.symm
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, ?_⟩
    have hv := congrArg Units.val heq
    change (y : L) * (z : L) = (x : L) at hv
    rw [← hu] at hv
    change (y : L) * algebraMap K L (u : K) = (x : L) at hv
    rwa [Algebra.smul_def, mul_comm]
  · rintro ⟨u, hu⟩
    apply Eq.symm
    apply (QuotientGroup.mk'_eq_mk' (base_scalar_units K L)).mpr
    refine ⟨Units.map (algebraMap K L).toMonoidHom u, ⟨u, rfl⟩, Units.ext ?_⟩
    change (y : L) * algebraMap K L (u : K) = (x : L)
    rw [mul_comm, ← Algebra.smul_def]
    exact hu

/-- All one-dimensional subspaces of the extension correspond to the actual
multiplicative quotient by the image of the base-field units. -/
noncomputable def one_dimensional_subspaces_equiv_unit_quotient :
    {U : Submodule K L // Module.finrank K U = 1} ≃ Lˣ ⧸ base_scalar_units K L := by
  let coset (p : Projectivization K L) : Lˣ ⧸ base_scalar_units K L :=
    QuotientGroup.mk' (base_scalar_units K L) (Units.mk0 p.rep p.rep_nonzero)
  have coset_eq (x y : Lˣ) :
      QuotientGroup.mk' (base_scalar_units K L) x = QuotientGroup.mk' (base_scalar_units K L) y ↔
        Projectivization.mk K (x : L) x.ne_zero = Projectivization.mk K (y : L) y.ne_zero :=
    (unit_quotient_eq_iff_smul K L x y).trans
      (Projectivization.mk_eq_mk_iff K (x : L) (y : L) x.ne_zero y.ne_zero).symm
  refine (Projectivization.equivSubmodule K L).symm.trans (Equiv.ofBijective coset ⟨?_, ?_⟩)
  · intro p q hpq
    calc
      p = Projectivization.mk K p.rep p.rep_nonzero := p.mk_rep.symm
      _ = Projectivization.mk K q.rep q.rep_nonzero :=
        (coset_eq (Units.mk0 p.rep p.rep_nonzero) (Units.mk0 q.rep q.rep_nonzero)).mp hpq
      _ = q := q.mk_rep
  · intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (base_scalar_units K L) c
    let p := Projectivization.mk K (x : L) x.ne_zero
    refine ⟨p, (coset_eq (Units.mk0 p.rep p.rep_nonzero) x).mpr p.mk_rep⟩

/-- The base-field unit image has exactly as many elements as the base-field units. -/
theorem base_scalar_units_card :
    Nat.card (base_scalar_units K L) = Nat.card K - 1 := by
  let e : Kˣ ≃ base_scalar_units K L :=
    Equiv.ofInjective _ (Units.map_injective (algebraMap K L).injective)
  rw [← Nat.card_congr e, Nat.card_units]

/-- In a cubic extension of a finite field of size `q`, Lagrange's formula
computes the quotient order as `(q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1`. -/
theorem unit_quotient_card [Finite K] [FiniteDimensional K L]
    (hdegree : Module.finrank K L = 3) :
    Nat.card (Lˣ ⧸ base_scalar_units K L) = (Nat.card K ^ 3 - 1) / (Nat.card K - 1) ∧
      Nat.card (Lˣ ⧸ base_scalar_units K L) = Nat.card K ^ 2 + Nat.card K + 1 := by
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hL : Nat.card L = q ^ 3 := by rw [Module.natCard_eq_pow_finrank (K := K), hdegree]
  have hprod : q ^ 3 - 1 = Nat.card (Lˣ ⧸ base_scalar_units K L) * (q - 1) := by
    simpa only [Nat.card_units, hL, base_scalar_units_card] using
      (Subgroup.card_eq_card_quotient_mul_card_subgroup (base_scalar_units K L))
  have hsum : (∑ i ∈ Finset.range 3, q ^ i) = q ^ 2 + q + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, pow_zero, zero_add]
    ac_rfl
  have hgeom : (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 := by
    rw [← hsum]
    exact geom_sum_mul_of_one_le hq.le 3
  constructor
  · change Nat.card (Lˣ ⧸ base_scalar_units K L) = (q ^ 3 - 1) / (q - 1)
    rw [hprod, Nat.mul_div_cancel _ hpos]
  · exact Nat.mul_right_cancel hpos (hprod.symm.trans hgeom.symm)

/-- The image of a chosen generator of the extension's units generates the quotient. -/
theorem unit_quotient_generated (γ : Lˣ) (hγ : ∀ u, u ∈ Subgroup.zpowers γ) :
    ∀ c, c ∈ Subgroup.zpowers (QuotientGroup.mk' (base_scalar_units K L) γ) := by
  intro c
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (base_scalar_units K L) c
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hγ u)
  exact Subgroup.mem_zpowers_iff.mpr
    ⟨i, (map_zpow (QuotientGroup.mk' (base_scalar_units K L)) γ i).symm⟩

/-- The cyclic coordinates use the quotient image of the given generator. The
multiplicative type tag equips the residue classes with addition as their group operation. -/
noncomputable def unit_quotient_coordinates [Finite K] [FiniteDimensional K L]
    (hdegree : Module.finrank K L = 3) (γ : Lˣ) (hγ : ∀ u, u ∈ Subgroup.zpowers γ) :
    Multiplicative (ZMod (Nat.card K ^ 2 + Nat.card K + 1)) ≃*
      Lˣ ⧸ base_scalar_units K L :=
  zmodMulEquivOfGenerator (unit_quotient_generated K L γ hγ) (unit_quotient_card K L hdegree).2

/-- An integer label denotes the quotient class of the corresponding integer power
of the chosen extension-field generator. -/
theorem unit_quotient_coordinates_intCast [Finite K] [FiniteDimensional K L]
    (hdegree : Module.finrank K L = 3) (γ : Lˣ) (hγ : ∀ u, u ∈ Subgroup.zpowers γ) (i : ℤ) :
    unit_quotient_coordinates K L hdegree γ hγ (Multiplicative.ofAdd (i : ZMod _)) =
      QuotientGroup.mk' (base_scalar_units K L) (γ ^ i) := by
  rw [unit_quotient_coordinates, zmodMulEquivOfGenerator_apply_ofAdd_intCast, map_zpow]

/-- Multiplying by the image of the generator increases the residue label by one. -/
theorem unit_quotient_coordinates_add_one [Finite K] [FiniteDimensional K L]
    (hdegree : Module.finrank K L = 3) (γ : Lˣ) (hγ : ∀ u, u ∈ Subgroup.zpowers γ)
    (i : ZMod (Nat.card K ^ 2 + Nat.card K + 1)) :
    unit_quotient_coordinates K L hdegree γ hγ (Multiplicative.ofAdd (i + 1)) =
      QuotientGroup.mk' (base_scalar_units K L) γ *
        unit_quotient_coordinates K L hdegree γ hγ (Multiplicative.ofAdd i) := by
  have hone : unit_quotient_coordinates K L hdegree γ hγ (Multiplicative.ofAdd 1) =
      QuotientGroup.mk' (base_scalar_units K L) γ := by
    simpa only [Int.cast_one, zpow_one] using unit_quotient_coordinates_intCast K L hdegree γ hγ 1
  rw [add_comm i 1, ofAdd_add, map_mul, hone]

end MathLibrary.Combinatorics.Singer
