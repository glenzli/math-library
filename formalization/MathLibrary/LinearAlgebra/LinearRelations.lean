import Mathlib.LinearAlgebra.Dual.Lemmas

namespace MathLibrary.LinearAlgebra.LinearRelations

variable {K X Y Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-- Math Workspace anchor: h-438e60191ca307b6
Composition using a shared intermediate vector. -/
def compose (R : Submodule K (X × Y)) (S : Submodule K (Y × Z)) :
    Submodule K (X × Z) where
  carrier := {p | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}
  zero_mem' := ⟨0, R.zero_mem, S.zero_mem⟩
  add_mem' := by
    rintro p q ⟨y, hyR, hyS⟩ ⟨y', hy'R, hy'S⟩
    exact ⟨y + y', R.add_mem hyR hy'R, S.add_mem hyS hy'S⟩
  smul_mem' := by
    rintro a p ⟨y, hyR, hyS⟩
    exact ⟨a • y, R.smul_mem a hyR, S.smul_mem a hyS⟩

/-- Math Workspace anchor: h-438e60191ca307b6
Algebraic duality reverses a relation and equates the two evaluations on related pairs. -/
def dual (R : Submodule K (X × Y)) : Submodule K (Module.Dual K Y × Module.Dual K X) where
  carrier := {p | ∀ r ∈ R, p.2 r.1 = p.1 r.2}
  zero_mem' := by
    intro r _
    simp
  add_mem' := by
    intro p q hp hq r hr
    change p.2 r.1 + q.2 r.1 = p.1 r.2 + q.1 r.2
    rw [hp r hr, hq r hr]
  smul_mem' := by
    intro a p hp r hr
    change a • p.2 r.1 = a • p.1 r.2
    rw [hp r hr]

/-- Math Workspace anchor: h-438e60191ca307b6
Algebraic duality reverses composition of linear relations over a field. -/
theorem dual_compose (R : Submodule K (X × Y)) (S : Submodule K (Y × Z)) :
    dual (compose R S) = compose (dual S) (dual R) := by
  apply Submodule.ext
  rintro ⟨ζ, ξ⟩
  change (∀ p ∈ compose R S, ξ p.1 = ζ p.2) ↔
    ∃ η : Module.Dual K Y, (∀ s ∈ S, η s.1 = ζ s.2) ∧ (∀ r ∈ R, ξ r.1 = η r.2)
  constructor
  · intro h
    let rIn : R →ₗ[K] X := (LinearMap.fst K X Y).comp R.subtype
    let rOut : R →ₗ[K] Y := (LinearMap.snd K X Y).comp R.subtype
    let sIn : S →ₗ[K] Y := (LinearMap.fst K Y Z).comp S.subtype
    let sOut : S →ₗ[K] Z := (LinearMap.snd K Y Z).comp S.subtype
    let f : R × S →ₗ[K] Y :=
      rOut.comp (LinearMap.fst K R S) - sIn.comp (LinearMap.snd K R S)
    let ℓ : Module.Dual K (R × S) :=
      (ξ.comp rIn).comp (LinearMap.fst K R S) - (ζ.comp sOut).comp (LinearMap.snd K R S)
    have hzero : ℓ ∈ (LinearMap.ker f).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator (W := LinearMap.ker f) ℓ).2 ?_
      rintro ⟨r, s⟩ hp
      have hp' := LinearMap.mem_ker.mp hp
      change (r : X × Y).2 - (s : Y × Z).1 = 0 at hp'
      have hy := sub_eq_zero.mp hp'
      change ξ (r : X × Y).1 - ζ (s : Y × Z).2 = 0
      have hmem : ((r : X × Y).1, (s : Y × Z).2) ∈ compose R S := by
        refine ⟨(r : X × Y).2, r.property, ?_⟩
        rw [hy]
        exact s.property
      exact sub_eq_zero.mpr (h _ hmem)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker f] at hzero
    obtain ⟨η, hη⟩ := LinearMap.mem_range.mp hzero
    refine ⟨η, ?_, ?_⟩
    · intro p hp
      have hs := DFunLike.congr_fun hη ((0 : R), (⟨p, hp⟩ : S))
      change η (0 - p.1) = ξ 0 - ζ p.2 at hs
      simpa only [zero_sub, map_zero, map_neg, neg_inj] using hs
    · intro p hp
      have hr := DFunLike.congr_fun hη ((⟨p, hp⟩ : R), (0 : S))
      change η (p.2 - 0) = ξ p.1 - ζ 0 at hr
      simpa only [sub_zero, map_zero] using hr.symm
  · rintro ⟨η, hS, hR⟩ p ⟨y, hpR, hpS⟩
    exact (hR (p.1, y) hpR).trans (hS (y, p.2) hpS)

end MathLibrary.LinearAlgebra.LinearRelations
