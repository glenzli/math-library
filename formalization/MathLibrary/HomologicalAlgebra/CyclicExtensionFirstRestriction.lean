import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.CyclicExtensionFirstRestriction

open CategoryTheory groupCohomology Subgroup
variable (p : ℕ) [Fact p.Prime]

abbrev k := ZMod p
abbrev E := Multiplicative (ZMod (p^3))
abbrev Q := Multiplicative (ZMod p)
def t : E p := Multiplicative.ofAdd 1
abbrev N := zpowers ((t p)^p)

omit [Fact p.Prime] in
theorem p_dvd_cube : p ∣ p^3 := by exact ⟨p^2, by ring⟩

omit [Fact p.Prime] in
theorem order_t : orderOf (t p) = p^3 := ZMod.addOrderOf_one _

theorem card_N : Nat.card (N p) = p^2 := by
  rw [Nat.card_zpowers, orderOf_pow_of_dvd (Fact.out : p.Prime).ne_zero
    (by rw [order_t]; exact p_dvd_cube p), order_t]
  rw [show p^3 = p^2*p by ring, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]

omit [Fact p.Prime] in
theorem t_pow_mem : (t p)^p ∈ N p := mem_zpowers _

def nGenerator : N p := ⟨(t p)^p, t_pow_mem p⟩

omit [Fact p.Prime] in
theorem nGenerator_generates (x : N p) : x ∈ zpowers (nGenerator p) := by
  rcases mem_zpowers_iff.mp x.property with ⟨z,hz⟩
  exact mem_zpowers_iff.mpr ⟨z, Subtype.ext hz⟩

noncomputable def kernelCyclicIso : Multiplicative (ZMod (p^2)) ≃* N p :=
  zmodMulEquivOfGenerator (nGenerator_generates p) (card_N p)

/-- Genuine quotient reduction modulo p. -/
def reduction : E p →* Q p :=
  (ZMod.castHom (p_dvd_cube p) (ZMod p)).toAddMonoidHom.toMultiplicative

theorem reduction_surj : Function.Surjective (reduction p) :=
  ZMod.castHom_surjective (p_dvd_cube p)

theorem reduction_t : reduction p (t p) = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (ZMod.castHom (p_dvd_cube p) (ZMod p) 1) = _
  rw [map_one]

theorem subgroup_le_ker : N p ≤ (reduction p).ker := by
  rw [zpowers_le, MonoidHom.mem_ker, map_pow, reduction_t]
  change Multiplicative.ofAdd (p • (1 : ZMod p)) = Multiplicative.ofAdd 0
  simp

theorem card_ker : Nat.card (reduction p).ker = p^2 := by
  have hi : (reduction p).ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (reduction_surj p)]
    rw [Nat.card_congr (Subgroup.topEquiv).toEquiv]
    change Nat.card (ZMod p) = p
    exact Nat.card_eq_fintype_card.trans (ZMod.card p)
  have h := (reduction p).ker.card_mul_index
  rw [hi] at h
  have hG : Nat.card (E p) = p^3 := by
    letI : NeZero (p^3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    change Nat.card (ZMod (p^3)) = p^3
    exact Nat.card_eq_fintype_card.trans (ZMod.card _)
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    (h.trans (hG.trans (by ring)))

theorem kernel_eq : (reduction p).ker = N p := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (subgroup_le_ker p)
  rw [card_N, card_ker]

noncomputable def quotientCyclicIso : E p ⧸ (reduction p).ker ≃* Q p :=
  QuotientGroup.quotientKerEquivOfSurjective (reduction p) (reduction_surj p)

variable {G H : Type} [Group G] [Group H]
abbrev coeff (G : Type) [Group G] := Rep.trivial (k p) G (k p)

/-- The true group cohomology map induced by a group homomorphism. -/
noncomputable def pullH1 (f : H →* G) : H1 (coeff p G) ⟶ H1 (coeff p H) :=
  groupCohomology.map f (𝟙 (coeff p H)) 1

theorem pull_cocycle (f : H →* G) (u : cocycles₁ (coeff p G)) (h : H) :
    mapCocycles₁ f (𝟙 (coeff p H)) u h = u (f h) := rfl

theorem cyclic_restriction_cocycle_zero (u : cocycles₁ (coeff p (E p))) (x : N p) :
    u (x : E p) = 0 := by
  let φ : Additive (E p) →+ k p := (cocycles₁IsoOfIsTrivial (coeff p (E p))).hom u
  rcases mem_zpowers_iff.mp x.property with ⟨z,hz⟩
  change φ (Additive.ofMul (x : E p)) = 0
  rw [← hz]
  change φ (z • (p • Additive.ofMul (t p))) = 0
  rw [map_zsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zsmul_zero]

/-- Restriction for the nonsplit cyclic extension is the zero morphism on actual H¹. -/
theorem nonsplit_restriction_zero : pullH1 p (N p).subtype = 0 := by
  ext x
  induction x using H1_induction_on with
  | h u =>
    rw [pullH1, H1π_comp_map_apply]
    have h : mapCocycles₁ (N p).subtype (𝟙 (coeff p (N p))) u = 0 := by
      ext g
      rw [pull_cocycle]
      exact cyclic_restriction_cocycle_zero p u g
    rw [h, map_zero]
    rfl

abbrev SplitE := N p × Q p

def splitInclusion : N p →* SplitE p where
  toFun x := (x,1)
  map_one' := rfl
  map_mul' _ _ := by simp

def splitProjection : SplitE p →* N p := MonoidHom.fst _ _

def splitQuotient : SplitE p →* Q p := MonoidHom.snd _ _

theorem splitQuotient_surj : Function.Surjective (splitQuotient p) :=
  fun x => ⟨(1,x),rfl⟩

theorem split_kernel_eq : (splitQuotient p).ker = (splitInclusion p).range := by
  ext x
  constructor
  · intro h
    change x.2 = 1 at h
    exact ⟨x.1, Prod.ext rfl h.symm⟩
  · rintro ⟨x,rfl⟩
    rfl

theorem split_left_inv (x : N p) : splitProjection p (splitInclusion p x) = x := rfl

/-- On genuine H¹, extending by projection is a right inverse to restriction. -/
theorem split_restriction_right_inverse (x : H1 (coeff p (N p))) :
    pullH1 p (splitInclusion p) (pullH1 p (splitProjection p) x) = x := by
  induction x using H1_induction_on with
  | h u =>
    simp only [pullH1, H1π_comp_map_apply]
    congr 1

theorem split_restriction_surj : Function.Surjective (pullH1 p (splitInclusion p)) := by
  intro x
  exact ⟨pullH1 p (splitProjection p) x, split_restriction_right_inverse p x⟩

section Coordinates
open CategoryTheory.Limits Rep.FiniteCyclicGroup

variable {C : Type} [CommGroup C] [Fintype C]

omit [Fintype C] in
theorem trivial_difference_zero (g : C) :
    (coeff p C).applyAsHom g - 𝟙 _ = 0 := by
  have h : (coeff p C).applyAsHom g = 𝟙 _ := by ext; rfl
  rw [h, sub_self]

theorem trivial_norm_zero (hp : p ∣ Fintype.card C) :
    (coeff p C).norm = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change (Representation.norm (Representation.trivial (k p) C (k p))) x = 0
  rw [Representation.norm, LinearMap.sum_apply]
  simp only [Representation.trivial_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_mul]

noncomputable def zeroCohomologyCoordinate (S : ShortComplex (ModuleCat (k p)))
    (hf : S.f = 0) (hg : S.g = 0) : S.homology ≅ S.X₂ :=
  S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

/-- The standard true periodic cyclic resolution over Fp, with its two arrows
vanishing when p divides the group order. -/
noncomputable def cyclicH1Coordinate (hp : p ∣ Fintype.card C) (g : C)
    (hg : ∀ x, x ∈ zpowers g) : H1 (coeff p C) ≅ ModuleCat.of (k p) (k p) := by
  refine groupCohomologyIsoOdd _ g hg 1 (by decide) ≪≫ zeroCohomologyCoordinate p _ ?_ ?_
  · exact ModuleCat.hom_ext (congrArg (fun f : coeff p C ⟶ coeff p C => f.hom.toLinearMap)
      (trivial_difference_zero p g))
  · exact ModuleCat.hom_ext (congrArg (fun f : coeff p C ⟶ coeff p C => f.hom.toLinearMap)
      (trivial_norm_zero p hp))

noncomputable def cyclicH2Coordinate (hp : p ∣ Fintype.card C) (g : C)
    (hg : ∀ x, x ∈ zpowers g) : H2 (coeff p C) ≅ ModuleCat.of (k p) (k p) := by
  refine groupCohomologyIsoEven _ g hg 2 (by decide) ≪≫ zeroCohomologyCoordinate p _ ?_ ?_
  · exact ModuleCat.hom_ext (congrArg (fun f : coeff p C ⟶ coeff p C => f.hom.toLinearMap)
      (trivial_norm_zero p hp))
  · exact ModuleCat.hom_ext (congrArg (fun f : coeff p C ⟶ coeff p C => f.hom.toLinearMap)
      (trivial_difference_zero p g))

end Coordinates

def qGen : Q p := Multiplicative.ofAdd 1

theorem qGen_generates (x : Q p) : x ∈ zpowers (qGen p) := by
  rcases ZMod.intCast_surjective x.toAdd with ⟨z,hz⟩
  refine ⟨z, ?_⟩
  change Multiplicative.ofAdd (z • (1 : ZMod p)) = x
  rw [zsmul_one, hz]
  rfl

noncomputable def H1NCoord : H1 (coeff p (N p)) ≅ ModuleCat.of (k p) (k p) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (N p) := Fintype.ofFinite _
  refine cyclicH1Coordinate p ?_ (nGenerator p) (nGenerator_generates p)
  rw [← Nat.card_eq_fintype_card, card_N]
  exact ⟨p, by ring⟩

noncomputable def H2QCoord : H2 (coeff p (Q p)) ≅ ModuleCat.of (k p) (k p) := by
  refine cyclicH2Coordinate p ?_ (qGen p) (qGen_generates p)
  rw [← Nat.card_eq_fintype_card]
  change p ∣ Nat.card (ZMod p)
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem H1N_finrank : Module.finrank (k p) (H1 (coeff p (N p))) = 1 := by
  rw [(H1NCoord p).toLinearEquiv.finrank_eq]
  exact Module.finrank_self _

theorem H2Q_finrank : Module.finrank (k p) (H2 (coeff p (Q p))) = 1 := by
  rw [(H2QCoord p).toLinearEquiv.finrank_eq]
  exact Module.finrank_self _

/-- Consequence of actual restriction calculation for ANY exact next map.
No construction of LHS is presupposed or claimed here. -/
theorem nonsplit_exact_next_bijective
    (d : H1 (coeff p (N p)) →ₗ[k p] H2 (coeff p (Q p)))
    (hexact : (pullH1 p (N p).subtype).hom.range = d.ker) : Function.Bijective d := by
  have h : d.ker = ⊥ := by rw [← hexact, nonsplit_restriction_zero]; simp
  have hi := LinearMap.ker_eq_bot.mp h
  letI : FiniteDimensional (k p) (H1 (coeff p (N p))) :=
    (H1NCoord p).toLinearEquiv.symm.finiteDimensional
  letI : FiniteDimensional (k p) (H2 (coeff p (Q p))) :=
    (H2QCoord p).toLinearEquiv.symm.finiteDimensional
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((H1N_finrank p).trans (H2Q_finrank p).symm)).mp hi⟩

theorem split_exact_next_zero
    (d : H1 (coeff p (N p)) →ₗ[k p] H2 (coeff p (Q p)))
    (hexact : (pullH1 p (splitInclusion p)).hom.range = d.ker) : d = 0 := by
  have h : d.ker = ⊤ := by
    rw [← hexact, LinearMap.range_eq_top]
    exact split_restriction_surj p
  exact LinearMap.ker_eq_top.mp h

end MathLibrary.HomologicalAlgebra.CyclicExtensionFirstRestriction
