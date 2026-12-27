import Mathlib.LinearAlgebra.Goursat

namespace MathLibrary.LinearAlgebra.LinearRelations

variable {K X Y : Type*} [Ring K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Math Workspace anchor: h-0ccbe73bef9dd508
Pull back the graph of the quotient equivalence and include it in the ambient product. -/
def from_quotient_equiv (D : Submodule K X) (I : Submodule K Y)
    (A : Submodule K D) (B : Submodule K I) (e : (D ⧸ A) ≃ₗ[K] I ⧸ B) :
    Submodule K (X × Y) :=
  (e.graph.comap (A.mkQ.prodMap B.mkQ)).map (D.subtype.prodMap I.subtype)

/-- Math Workspace anchor: h-0ccbe73bef9dd508
A pair belongs to the reconstructed relation precisely when both coordinates lie in the
given submodules and their quotient classes correspond. -/
theorem mem_from_quotient_equiv (D : Submodule K X) (I : Submodule K Y)
    (A : Submodule K D) (B : Submodule K I) (e : (D ⧸ A) ≃ₗ[K] I ⧸ B)
    {x : X} {y : Y} :
    (x, y) ∈ from_quotient_equiv D I A B e ↔
      ∃ (hx : x ∈ D) (hy : y ∈ I), e (A.mkQ ⟨x, hx⟩) = B.mkQ ⟨y, hy⟩ := by
  rw [from_quotient_equiv, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, h, hp⟩
    change ((u : X), (v : Y)) = (x, y) at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    change B.mkQ v = e (A.mkQ u) at h
    exact ⟨u.prop, v.prop, h.symm⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
    exact h.symm

/-- Math Workspace anchor: h-0ccbe73bef9dd508
The reconstructed relation has the specified two projection images and the specified
two axis kernels, viewed in the ambient modules. -/
theorem from_quotient_equiv_invariants (D : Submodule K X) (I : Submodule K Y)
    (A : Submodule K D) (B : Submodule K I) (e : (D ⧸ A) ≃ₗ[K] I ⧸ B) :
    let L := from_quotient_equiv D I A B e
    L.map (LinearMap.fst K X Y) = D ∧ L.map (LinearMap.snd K X Y) = I ∧
      L.goursatFst = A.map D.subtype ∧ L.goursatSnd = B.map I.subtype := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨u, v⟩, hv, hp⟩
      change u = x at hp
      subst x
      exact ((mem_from_quotient_equiv D I A B e).mp hv).choose
    · intro hx
      obtain ⟨v, hv⟩ := B.mkQ_surjective (e (A.mkQ ⟨x, hx⟩))
      exact ⟨(x, v), (mem_from_quotient_equiv D I A B e).mpr ⟨hx, v.prop, hv.symm⟩, rfl⟩
  · ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨u, v⟩, hv, hp⟩
      change v = y at hp
      subst y
      obtain ⟨_, hv, _⟩ := (mem_from_quotient_equiv D I A B e).mp hv
      exact hv
    · intro hy
      obtain ⟨u, hu⟩ := A.mkQ_surjective (e.symm (B.mkQ ⟨y, hy⟩))
      have hu' : e (A.mkQ u) = B.mkQ ⟨y, hy⟩ := by rw [hu, e.apply_symm_apply]
      exact ⟨(u, y), (mem_from_quotient_equiv D I A B e).mpr ⟨u.prop, hy, hu'⟩, rfl⟩
  · ext x
    rw [← Submodule.mem_toAddSubgroup, Submodule.goursatFst_toAddSubgroup,
      AddSubgroup.mem_goursatFst, Submodule.mem_toAddSubgroup, Submodule.mem_map]
    constructor
    · intro hx
      obtain ⟨hxD, h0, h⟩ := (mem_from_quotient_equiv D I A B e).mp hx
      have hZero : (⟨0, h0⟩ : I) = 0 := Subtype.ext rfl
      have hAx : A.mkQ ⟨x, hxD⟩ = 0 := e.map_eq_zero_iff.mp
        (by simpa only [hZero, map_zero] using h)
      exact ⟨⟨x, hxD⟩, (Submodule.Quotient.mk_eq_zero A).mp hAx, rfl⟩
    · rintro ⟨u, hu, hx⟩
      change (u : X) = x at hx
      subst x
      refine (mem_from_quotient_equiv D I A B e).mpr ⟨u.prop, I.zero_mem, ?_⟩
      change e (A.mkQ u) = B.mkQ 0
      rw [show A.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero A).mpr hu, map_zero, map_zero]
  · ext y
    rw [← Submodule.mem_toAddSubgroup, Submodule.goursatSnd_toAddSubgroup,
      AddSubgroup.mem_goursatSnd, Submodule.mem_toAddSubgroup, Submodule.mem_map]
    constructor
    · intro hy
      obtain ⟨h0, hyI, h⟩ := (mem_from_quotient_equiv D I A B e).mp hy
      have hZero : (⟨0, h0⟩ : D) = 0 := Subtype.ext rfl
      have hBy : B.mkQ ⟨y, hyI⟩ = 0 := by simpa only [hZero, map_zero] using h.symm
      exact ⟨⟨y, hyI⟩, (Submodule.Quotient.mk_eq_zero B).mp hBy, rfl⟩
    · rintro ⟨v, hv, hy⟩
      change (v : Y) = y at hy
      subst y
      refine (mem_from_quotient_equiv D I A B e).mpr ⟨D.zero_mem, v.prop, ?_⟩
      change e (A.mkQ 0) = B.mkQ v
      rw [show B.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hv, map_zero, map_zero]

/-- Math Workspace anchor: h-0ccbe73bef9dd508
With the four submodules fixed, a relation determines the quotient equivalence used to construct it. -/
theorem from_quotient_equiv_injective (D : Submodule K X) (I : Submodule K Y)
    (A : Submodule K D) (B : Submodule K I) :
    Function.Injective (from_quotient_equiv D I A B) := by
  intro e f hEq
  apply LinearEquiv.ext
  intro q
  obtain ⟨x, rfl⟩ := A.mkQ_surjective q
  obtain ⟨y, hy⟩ := B.mkQ_surjective (e (A.mkQ x))
  have h : ((x : X), (y : Y)) ∈ from_quotient_equiv D I A B e :=
    (mem_from_quotient_equiv D I A B e).mpr ⟨x.prop, y.prop, hy.symm⟩
  rw [hEq] at h
  obtain ⟨_, _, hf⟩ := (mem_from_quotient_equiv D I A B f).mp h
  exact hy.symm.trans hf.symm


end MathLibrary.LinearAlgebra.LinearRelations
