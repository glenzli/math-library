import MathLibrary.UniversalAlgebra.CubeCongruenceGluing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Field.ZMod

namespace MathLibrary.UniversalAlgebra.PlaneSeparatingCongruences

open FirstOrder CubeCongruenceGluing
attribute [local instance] fieldModuleStructure languageQuotientStructure algebraProductStructure

universe u v
variable (K : Type u) [Field K]

local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations (fieldModuleLanguage K) M)

/-- Math Workspace anchor: h-ef60189ebf8dd967 zeroSubspace. -/
def zeroSubspace {M : Type v} [AddCommGroup M] [Module K M] (C : Con(M)) :
    Submodule K M where
  carrier := {x | C.val.r x 0}
  zero_mem' := C.val.refl' 0
  add_mem' := by
    intro x y hx hy
    have h := C.property.compatible 2
      (Language.Structure.funMap (L:=fieldModuleLanguage K) (FieldModuleSymbol.add))
      ⟨FieldModuleSymbol.add,rfl⟩ ![x,y] ![0,0] (by
        intro i
        fin_cases i
        · exact hx
        · exact hy)
    change C.val.r (x+y) (0+0) at h
    simpa using h
  smul_mem' := by
    intro r x hx
    have h := C.property.compatible 1
      (Language.Structure.funMap (L:=fieldModuleLanguage K) (FieldModuleSymbol.smul r))
      ⟨FieldModuleSymbol.smul r,rfl⟩ ![x] ![0] (by
        intro i
        fin_cases i
        exact hx)
    change C.val.r (r • x) (r • 0) at h
    simpa using h

/-- Math Workspace anchor: h-ef60189ebf8dd967 module_congruence_add. -/
theorem module_congruence_add {M : Type v} [AddCommGroup M] [Module K M] (C : Con(M))
    {x y u v : M} (h1 : C.val.r x y) (h2 : C.val.r u v) :
    C.val.r (x+u) (y+v) :=
  C.property.compatible 2
      (Language.Structure.funMap (L:=fieldModuleLanguage K) (FieldModuleSymbol.add))
      ⟨FieldModuleSymbol.add,rfl⟩ ![x,u] ![y,v] (by
        intro i
        fin_cases i
        · exact h1
        · exact h2)

/-- Math Workspace anchor: h-ef60189ebf8dd967 module_congruence_neg_from_scalar. -/
theorem module_congruence_neg_from_scalar {M : Type v} [AddCommGroup M] [Module K M]
    (C : Con(M)) {x y : M} (h : C.val.r x y) : C.val.r (-x) (-y) := by
  have h' := C.property.compatible 1
      (Language.Structure.funMap (L:=fieldModuleLanguage K) (FieldModuleSymbol.smul (-1)))
      ⟨FieldModuleSymbol.smul (-1),rfl⟩ ![x] ![y] (by
        intro i
        fin_cases i
        exact h)
  change C.val.r ((-1:K) • x) ((-1:K) • y) at h'
  simpa using h'

/-- Math Workspace anchor: h-ef60189ebf8dd967 module_congruence_difference. -/
theorem module_congruence_difference {M : Type v} [AddCommGroup M] [Module K M]
    (C : Con(M)) (x y : M) : C.val.r x y ↔ x-y ∈ zeroSubspace K C := by
  change C.val.r x y ↔ C.val.r (x-y) 0
  constructor
  · intro h
    simpa [sub_eq_add_neg] using module_congruence_add K C h (C.val.refl' (-y))
  · intro h
    simpa using module_congruence_add K C h (C.val.refl' y)

/-- Math Workspace anchor: h-ef60189ebf8dd967 module_congruence_iff_add_smul. -/
theorem module_congruence_iff_add_smul {M : Type v} [AddCommGroup M] [Module K M] (r : Setoid M) :
    IsLanguageCongruence (fieldModuleLanguage K) r ↔
      (∀ x y a b : M, r.r x y → r.r a b → r.r (x+a) (y+b)) ∧
      (∀ (c : K) (x y : M), r.r x y → r.r (c • x) (c • y)) := by
  constructor
  · intro h
    refine ⟨fun _ _ _ _ h1 h2 => module_congruence_add K ⟨r,h⟩ h1 h2,?_⟩
    intro c x y hxy
    exact h.compatible 1
      (Language.Structure.funMap (L:=fieldModuleLanguage K) (FieldModuleSymbol.smul c))
      ⟨FieldModuleSymbol.smul c,rfl⟩ ![x] ![y] (by
        intro i
        fin_cases i
        exact hxy)
  · rintro ⟨ha,hs⟩
    refine ⟨r.iseqv,?_⟩
    rintro n f ⟨g,rfl⟩ a b h
    cases g with
    | zero => exact r.refl' 0
    | add => exact ha _ _ _ _ (h 0) (h 1)
    | neg => simpa using hs (-1:K) _ _ (h 0)
    | smul c => exact hs c _ _ (h 0)

/-- Math Workspace anchor: h-ef60189ebf8dd967 subspaceCongruence. -/
def subspaceCongruence {M : Type v} [AddCommGroup M] [Module K M] (N : Submodule K M) :
    Con(M) := languageHomKernel (linearFieldHom K N.mkQ)

/-- Math Workspace anchor: h-ef60189ebf8dd967 subspace_congruence_rel. -/
theorem subspace_congruence_rel {M : Type v} [AddCommGroup M] [Module K M]
    (N : Submodule K M) (x y : M) : (subspaceCongruence K N).val.r x y ↔ x-y ∈ N := by
  change N.mkQ x = N.mkQ y ↔ x-y ∈ N
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]

/-- Math Workspace anchor: h-ef60189ebf8dd967 moduleCongruenceSubspaceIso. -/
def moduleCongruenceSubspaceIso {M : Type v} [AddCommGroup M] [Module K M] :
    (Con(M)) ≃o Submodule K M where
  toFun := zeroSubspace K
  invFun := subspaceCongruence K
  left_inv C := by
    apply Subtype.ext
    ext x y
    exact (subspace_congruence_rel K _ x y).trans (module_congruence_difference K C x y).symm
  right_inv N := by
    ext x
    change (subspaceCongruence K N).val.r x 0 ↔ _
    rw [subspace_congruence_rel,sub_zero]
  map_rel_iff' := by
    intro C D
    constructor
    · intro h
      apply (AlgebraCongruence.le_iff _).2
      intro x y hxy
      exact (module_congruence_difference K D x y).2 (h ((module_congruence_difference K C x y).1 hxy))
    · intro h x hx
      exact (AlgebraCongruence.le_iff _).1 h x 0 hx

/-- Math Workspace anchor: h-ef60189ebf8dd967 Plane. -/
abbrev Plane := K × K

/-- Math Workspace anchor: h-ef60189ebf8dd967 eOne. -/
def eOne : Plane K := (1,0)

/-- Math Workspace anchor: h-ef60189ebf8dd967 slopeMap. -/
def slopeMap (t : K) : Plane K →ₗ[K] K :=
  LinearMap.fst K K K - t • LinearMap.snd K K K

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_map_apply. -/
theorem slope_map_apply (t : K) (x : Plane K) : slopeMap K t x = x.1-t*x.2 := rfl

/-- Math Workspace anchor: h-ef60189ebf8dd967 slopeLine. -/
def slopeLine (t : K) : Submodule K (Plane K) := Submodule.span K {(t,1)}

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_line_iff. -/
theorem slope_line_iff (t : K) (x : Plane K) :
    x ∈ slopeLine K t ↔ x.1 = t*x.2 := by
  rw [slopeLine,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    change r*t = x.1 at h1
    change r*1 = x.2 at h2
    rw [mul_one] at h2
    rw [← h1,← h2,mul_comm]
  · intro h
    refine ⟨x.2,Prod.ext ?_ ?_⟩
    · change x.2*t = x.1
      rw [mul_comm,h]
    · change x.2*1 = x.2
      simp

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_line_excludes_eOne. -/
theorem slope_line_excludes_eOne (t : K) : eOne K ∉ slopeLine K t := by
  rw [slope_line_iff]
  simp [eOne]

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_line_inclusion_iff. -/
theorem slope_line_inclusion_iff (s t : K) : slopeLine K s ≤ slopeLine K t ↔ s=t := by
  constructor
  · intro h
    have hmem : (s,1) ∈ slopeLine K s := Submodule.mem_span_singleton_self _
    have h' := (slope_line_iff K t (s,1)).1 (h hmem)
    simpa using h'
  · rintro rfl
    exact le_rfl

/-- Math Workspace anchor: h-ef60189ebf8dd967 separating_subspace_subset_slope. -/
theorem separating_subspace_subset_slope (N : Submodule K (Plane K)) (hN : eOne K ∉ N) :
    ∃ t : K, N ≤ slopeLine K t := by
  classical
  by_cases hbot : N = ⊥
  · exact ⟨0,hbot ▸ bot_le⟩
  obtain ⟨v,hv,hvne⟩ : ∃ v : Plane K, v ∈ N ∧ v ≠ 0 := by
    by_contra! hn
    exact hbot (le_antisymm (fun x hx => (Submodule.mem_bot K).2 (hn x hx)) bot_le)
  have hor (x : Plane K) (hx : x ∈ N) (h2 : x.2=0) : x = 0 := by
    by_contra hne
    have h1 : x.1 ≠ 0 := by
      intro h1
      exact hne (Prod.ext h1 h2)
    have hh := N.smul_mem x.1⁻¹ hx
    have he : x.1⁻¹ • x = eOne K := by
      apply Prod.ext
      · change x.1⁻¹*x.1=1
        exact inv_mul_cancel₀ h1
      · change x.1⁻¹*x.2=0
        rw [h2,mul_zero]
    exact hN (he ▸ hh)
  have hv2 : v.2 ≠ 0 := fun h => hvne (hor v hv h)
  let t := v.1 / v.2
  have hl : (t,1) ∈ N := by
    have he : v.2⁻¹ • v = (t,1) := by
      apply Prod.ext
      · change v.2⁻¹*v.1 = v.1/v.2
        rw [div_eq_mul_inv,mul_comm]
      · change v.2⁻¹*v.2=1
        exact inv_mul_cancel₀ hv2
    exact he ▸ N.smul_mem v.2⁻¹ hv
  refine ⟨t,?_⟩
  intro x hx
  have hdiff := N.sub_mem hx (N.smul_mem x.2 hl)
  have hzero : x - x.2 • (t,1) = 0 := hor _ hdiff (by change x.2-x.2*1=0; simp)
  have hcoord := congrArg Prod.fst hzero
  change x.1-x.2*t = 0 at hcoord
  exact (slope_line_iff K t x).2 (by rw [mul_comm]; exact sub_eq_zero.1 hcoord)

/-- Math Workspace anchor: h-ef60189ebf8dd967 slopeCongruence. -/
def slopeCongruence (t : K) : Con(Plane K) :=
  languageHomKernel (linearFieldHom K (slopeMap K t))

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_congruence_rel. -/
theorem slope_congruence_rel (t : K) (x y : Plane K) :
    (slopeCongruence K t).val.r x y ↔ slopeMap K t x = slopeMap K t y := Iff.rfl

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_congruence_zero_class. -/
theorem slope_congruence_zero_class (t : K) : zeroSubspace K (slopeCongruence K t) = slopeLine K t := by
  ext x
  change (slopeCongruence K t).val.r x 0 ↔ _
  rw [slope_congruence_rel,map_zero,slope_map_apply,slope_line_iff,sub_eq_zero]

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_congruence_maximal_separating. -/
theorem slope_congruence_maximal_separating (t : K) :
    MaximalSeparatingCongruence (L:=fieldModuleLanguage K) 0 (eOne K) (slopeCongruence K t) := by
  constructor
  · intro hr
    have hh : eOne K ∈ zeroSubspace K (slopeCongruence K t) :=
      (slopeCongruence K t).val.symm' hr
    rw [slope_congruence_zero_class] at hh
    exact slope_line_excludes_eOne K t hh
  · intro D hD
    by_contra hn
    have hN : eOne K ∉ zeroSubspace K D := fun hx => hn (D.val.symm' hx)
    obtain ⟨s,hs⟩ := separating_subspace_subset_slope K _ hN
    have hle : slopeLine K t ≤ zeroSubspace K D := by
      rw [← slope_congruence_zero_class]
      exact (moduleCongruenceSubspaceIso K).monotone hD.le
    have hst := (slope_line_inclusion_iff K t s).1 (hle.trans hs)
    subst s
    rw [← slope_congruence_zero_class] at hs
    exact hD.not_ge ((moduleCongruenceSubspaceIso K).le_iff_le.1 hs)

/-- Math Workspace anchor: h-ef60189ebf8dd967 maximal_separating_congruence_iff_slope. -/
theorem maximal_separating_congruence_iff_slope (C : Con(Plane K)) :
    MaximalSeparatingCongruence (L:=fieldModuleLanguage K) 0 (eOne K) C ↔
      ∃ t : K, C = slopeCongruence K t := by
  constructor
  · intro hC
    have hN : eOne K ∉ zeroSubspace K C := fun hx => hC.1 (C.val.symm' hx)
    obtain ⟨t,ht⟩ := separating_subspace_subset_slope K _ hN
    rw [← slope_congruence_zero_class] at ht
    have hle : C ≤ slopeCongruence K t := (moduleCongruenceSubspaceIso K).le_iff_le.1 ht
    refine ⟨t,le_antisymm hle ?_⟩
    by_contra hn
    exact (slope_congruence_maximal_separating K t).1 (hC.2 _ (lt_of_le_not_ge hle hn))
  · rintro ⟨t,rfl⟩
    exact slope_congruence_maximal_separating K t

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_congruence_distinct. -/
theorem slope_congruence_distinct {s t : K} (h : s ≠ t) :
    slopeCongruence K s ≠ slopeCongruence K t := by
  intro he
  have hh := congrArg (zeroSubspace K) he
  rw [slope_congruence_zero_class,slope_congruence_zero_class] at hh
  exact h ((slope_line_inclusion_iff K s t).1 hh.le)

/-- Math Workspace anchor: h-ef60189ebf8dd967 distinct_slope_congruence_meet_bot. -/
theorem distinct_slope_congruence_meet_bot {s t : K} (h : s ≠ t) :
    slopeCongruence K s ⊓ slopeCongruence K t = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y hxy
  have h1 := (slope_congruence_rel K s x y).1
    ((AlgebraCongruence.le_iff _).1 inf_le_left x y hxy)
  have h2 := (slope_congruence_rel K t x y).1
    ((AlgebraCongruence.le_iff _).1 inf_le_right x y hxy)
  rw [slope_map_apply,slope_map_apply] at h1 h2
  have hh : (s-t)*(x.2-y.2)=0 := by linear_combination -h1+h2
  have hxy2 : x.2=y.2 := sub_eq_zero.1 ((mul_eq_zero.1 hh).resolve_left (sub_ne_zero.2 h))
  rw [hxy2] at h1
  exact (AlgebraCongruence.bot_rel_iff _ x y).2 (Prod.ext (sub_left_inj.1 h1) hxy2)

/-- Math Workspace anchor: h-ef60189ebf8dd967 distinct_slope_lines_inf_bot. -/
theorem distinct_slope_lines_inf_bot {s t : K} (h : s ≠ t) :
    slopeLine K s ⊓ slopeLine K t = ⊥ := by
  rw [← slope_congruence_zero_class,← slope_congruence_zero_class]
  change moduleCongruenceSubspaceIso K (slopeCongruence K s) ⊓
    moduleCongruenceSubspaceIso K (slopeCongruence K t) = ⊥
  rw [← map_inf,distinct_slope_congruence_meet_bot K h,map_bot]

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_map_surjective. -/
theorem slope_map_surjective (t : K) : Function.Surjective (slopeMap K t) := by
  intro a
  refine ⟨(a,0),?_⟩
  rw [slope_map_apply]
  simp

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_pair_readout_surjective. -/
theorem slope_pair_readout_surjective {s t : K} (h : s ≠ t) :
    ∀ a b : K, ∃ x : Plane K, slopeMap K s x=a ∧ slopeMap K t x=b := by
  intro a b
  let y := (b-a)/(s-t)
  refine ⟨(a+s*y,y),?_,?_⟩
  · rw [slope_map_apply]
    ring
  · rw [slope_map_apply]
    change a+s*((b-a)/(s-t))-t*((b-a)/(s-t))=b
    field_simp [sub_ne_zero.2 h]
    ring

/-- Math Workspace anchor: h-ef60189ebf8dd967 slopePairQuotientHom. -/
noncomputable def slopePairQuotientHom (s t : K) :
    Plane K →[fieldModuleLanguage K] (Quotient (slopeCongruence K s).val × Quotient (slopeCongruence K t).val) where
  toFun x := (Quotient.mk _ x,Quotient.mk _ x)
  map_fun' f x := Prod.ext
    ((languageQuotientProjection (module_language_algebraic K) (slopeCongruence K s).property).map_fun' f x)
    ((languageQuotientProjection (module_language_algebraic K) (slopeCongruence K t).property).map_fun' f x)
  map_rel' r _ := Empty.elim r

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_pair_quotient_bijective. -/
theorem slope_pair_quotient_bijective {s t : K} (h : s ≠ t) :
    Function.Bijective (slopePairQuotientHom K s t) := by
  constructor
  · intro x y hxy
    have h1 := Quotient.exact (congrArg Prod.fst hxy)
    have h2 := Quotient.exact (congrArg Prod.snd hxy)
    have hr : (slopeCongruence K s ⊓ slopeCongruence K t).val.r x y := by
      rw [congruence_inf_val]
      exact ⟨h1,h2⟩
    rw [distinct_slope_congruence_meet_bot K h, AlgebraCongruence.bot_rel_iff] at hr
    exact hr
  · rintro ⟨q,r⟩
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective r
    obtain ⟨x,hx,hy⟩ := slope_pair_readout_surjective K h (slopeMap K s a) (slopeMap K t b)
    exact ⟨x,Prod.ext (Quotient.sound ((slope_congruence_rel K s _ _).2 hx))
      (Quotient.sound ((slope_congruence_rel K t _ _).2 hy))⟩

/-- Math Workspace anchor: h-ef60189ebf8dd967 slopePairQuotientEquiv. -/
noncomputable def slopePairQuotientEquiv {s t : K} (h : s ≠ t) :
    Plane K ≃[fieldModuleLanguage K]
      (Quotient (slopeCongruence K s).val × Quotient (slopeCongruence K t).val) :=
  algebraHomEquivOfBijective (module_language_algebraic K) (slopePairQuotientHom K s t)
    (slope_pair_quotient_bijective K h)

/-- Math Workspace anchor: h-ef60189ebf8dd967 slope_pair_quotient_equiv_apply. -/
theorem slope_pair_quotient_equiv_apply {s t : K} (h : s ≠ t) (x : Plane K) :
    slopePairQuotientEquiv K h x = (Quotient.mk _ x,Quotient.mk _ x) := rfl

/-- Math Workspace anchor: h-ef60189ebf8dd967 distinct_maximal_separating_quotient_equiv. -/
theorem distinct_maximal_separating_quotient_equiv {C D : Con(Plane K)}
    (hC : MaximalSeparatingCongruence (L:=fieldModuleLanguage K) 0 (eOne K) C)
    (hD : MaximalSeparatingCongruence (L:=fieldModuleLanguage K) 0 (eOne K) D)
    (hne : C ≠ D) :
    ∃ e : Plane K ≃[fieldModuleLanguage K] (Quotient C.val × Quotient D.val),
      ∀ x, e x = (Quotient.mk _ x, Quotient.mk _ x) := by
  obtain ⟨s,rfl⟩ := (maximal_separating_congruence_iff_slope K C).1 hC
  obtain ⟨t,rfl⟩ := (maximal_separating_congruence_iff_slope K D).1 hD
  have h : s ≠ t := fun he => hne (congrArg (slopeCongruence K) he)
  exact ⟨slopePairQuotientEquiv K h,slope_pair_quotient_equiv_apply K h⟩

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Math Workspace anchor: h-ef60189ebf8dd967 ternary_plane_maximal_separating. -/
theorem ternary_plane_maximal_separating (C : AlgebraCongruence
    (interpretedFinitaryOperations (fieldModuleLanguage (ZMod 3)) (Plane (ZMod 3)))) :
    MaximalSeparatingCongruence (L:=fieldModuleLanguage (ZMod 3)) 0 (eOne (ZMod 3)) C ↔
      C = slopeCongruence (ZMod 3) 0 ∨ C = slopeCongruence (ZMod 3) 1 ∨ C = slopeCongruence (ZMod 3) 2 := by
  rw [maximal_separating_congruence_iff_slope]
  constructor
  · rintro ⟨t,rfl⟩
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

/-- Math Workspace anchor: h-ef60189ebf8dd967 ternary_maximal_separating_zero_classes. -/
theorem ternary_maximal_separating_zero_classes (C : AlgebraCongruence
    (interpretedFinitaryOperations (fieldModuleLanguage (ZMod 3)) (Plane (ZMod 3)))) :
    MaximalSeparatingCongruence (L:=fieldModuleLanguage (ZMod 3)) 0 (eOne (ZMod 3)) C ↔
      zeroSubspace (ZMod 3) C = slopeLine (ZMod 3) 0 ∨
      zeroSubspace (ZMod 3) C = slopeLine (ZMod 3) 1 ∨
      zeroSubspace (ZMod 3) C = slopeLine (ZMod 3) 2 := by
  rw [ternary_plane_maximal_separating]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact Or.inl (slope_congruence_zero_class _ _)
    · exact Or.inr (Or.inl (slope_congruence_zero_class _ _))
    · exact Or.inr (Or.inr (slope_congruence_zero_class _ _))
  · intro h
    have H (t : ZMod 3) (he : zeroSubspace (ZMod 3) C = slopeLine (ZMod 3) t) :
        C = slopeCongruence (ZMod 3) t :=
      (moduleCongruenceSubspaceIso (ZMod 3)).injective (he.trans (slope_congruence_zero_class _ _).symm)
    rcases h with h|h|h
    · exact Or.inl (H _ h)
    · exact Or.inr (Or.inl (H _ h))
    · exact Or.inr (Or.inr (H _ h))

/-- Math Workspace anchor: h-ef60189ebf8dd967 ternary_slope_quotient_card. -/
theorem ternary_slope_quotient_card (t : ZMod 3) :
    Nat.card (Quotient (slopeCongruence (ZMod 3) t).val) = 3 := by
  have e := Setoid.quotientKerEquivOfSurjective (slopeMap (ZMod 3) t)
    (slope_map_surjective (ZMod 3) t)
  exact (Nat.card_congr e).trans (Nat.card_zmod 3)

/-- Math Workspace anchor: h-ef60189ebf8dd967 ternary_plane_card. -/
theorem ternary_plane_card : Nat.card (Plane (ZMod 3)) = 9 := by
  change Nat.card (ZMod 3 × ZMod 3) = 9
  rw [Nat.card_prod,Nat.card_zmod]

/-- Math Workspace anchor: h-ef60189ebf8dd967 ternary_slope_quotient_product_card. -/
theorem ternary_slope_quotient_product_card (s t : ZMod 3) :
    Nat.card (Quotient (slopeCongruence (ZMod 3) s).val × Quotient (slopeCongruence (ZMod 3) t).val) = 9 := by
  rw [Nat.card_prod,ternary_slope_quotient_card,ternary_slope_quotient_card]

end MathLibrary.UniversalAlgebra.PlaneSeparatingCongruences
