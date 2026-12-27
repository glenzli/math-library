import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Classification of fixed-action abelian group extensions

Multiplicative notation for the abelian kernel is used throughout (so multiplication
in the kernel is the addition in Chapter 16). Mathlib supplies the group extension
structure and its equivalences, and the actual derived group cohomology object H²
with its cocycle quotient. This file relates them via normalized factor sets.
-/

set_option autoImplicit false

open groupCohomology

namespace MathLibrary.HomologicalAlgebra.GroupExtensionH2

variable {N G : Type} [CommGroup N] [Group G] [MulDistribMulAction G N]

/-- A factor set satisfying the cocycle identity and vanishing at the identity
(in multiplicative notation, taking value one). -/
structure NormalCocycle (G N : Type) [Group G] [CommGroup N] [MulDistribMulAction G N] where
  val : G × G → N
  cocycle : IsMulCocycle₂ val
  left_one : ∀ g, val (1, g) = 1
  right_one : ∀ g, val (g, 1) = 1

abbrev coeff (G N : Type) [Group G] [CommGroup N] [MulDistribMulAction G N] :=
  Rep.ofMulDistribMulAction G N

def coboundary (a : G → N) (gh : G × G) : N :=
  gh.1 • a gh.2 / a (gh.1 * gh.2) * a gh.1

private theorem coboundary_cocycle (a : G → N) :
    IsMulCocycle₂ (coboundary a) := by
  intro g h j
  simp only [coboundary, smul_mul', smul_div', mul_smul, mul_assoc]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private theorem quotient_cocycle {c d : G × G → N}
    (hc : IsMulCocycle₂ c) (hd : IsMulCocycle₂ d) :
    IsMulCocycle₂ (fun gh => c gh / d gh) := by
  intro g h j
  simp only [smul_div']
  rw [div_mul_div_comm, div_mul_div_comm, hc, hd]

/-- Remove the coboundary of the constant cochain with value c(1,1). -/
def normalize (c : G × G → N) (hc : IsMulCocycle₂ c) : NormalCocycle G N where
  val := fun gh => c gh / coboundary (fun _ => c (1, 1)) gh
  cocycle := quotient_cocycle hc (coboundary_cocycle _)
  left_one g := by
    rw [map_one_fst_of_isMulCocycle₂ hc g]
    simp [coboundary]
  right_one g := by
    rw [map_one_snd_of_isMulCocycle₂ hc g]
    simp [coboundary]

/-- A normalized coboundary must already arise from a normalized one-cochain. -/
theorem coboundary_cochain_normalized (c d : NormalCocycle G N) (a : G → N)
    (h : ∀ g h, coboundary a (g, h) = c.val (g, h) / d.val (g, h)) :
    a 1 = 1 := by
  simpa [coboundary, c.left_one, d.left_one] using h 1 1

/-- Actual H² class of an arbitrary factor set. -/
noncomputable def cohomologyClass (c : G × G → N) (hc : IsMulCocycle₂ c) :
    H2 (coeff G N) := H2π _ (cocyclesOfIsMulCocycle₂ hc)

theorem cohomologyClass_eq_iff (c d : G × G → N) (hc : IsMulCocycle₂ c)
    (hd : IsMulCocycle₂ d) :
    cohomologyClass c hc = cohomologyClass d hd ↔
      ∃ a : G → N, ∀ g h, coboundary a (g, h) = c (g, h) / d (g, h) := by
  rw [cohomologyClass, cohomologyClass, H2π_eq_iff]
  constructor
  · intro h
    have h' := isMulCoboundary₂_of_mem_coboundaries₂ _ h
    obtain ⟨a, ha⟩ := h'
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact (coboundariesOfIsMulCoboundary₂
      (f := fun gh => c gh / d gh) ⟨a, ha⟩).2

theorem normalization_preserves_class (c : G × G → N) (hc : IsMulCocycle₂ c) :
    cohomologyClass c hc = cohomologyClass (normalize c hc).val (normalize c hc).cocycle := by
  rw [cohomologyClass_eq_iff]
  refine ⟨fun _ => c (1,1), fun g h => ?_⟩
  change coboundary (fun _ => c (1,1)) (g,h) =
    c (g,h) / (c (g,h) / coboundary (fun _ => c (1,1)) (g,h))
  simp [div_eq_mul_inv, mul_comm]

/-- Every class in Mathlib's actual H² has a normalized representative. -/
theorem normalized_representatives (z : H2 (coeff G N)) :
    ∃ c : NormalCocycle G N, cohomologyClass c.val c.cocycle = z := by
  induction z using H2_induction_on with
  | h x =>
    let c : G × G → N := Additive.toMul ∘ x
    have hc : IsMulCocycle₂ c := isMulCocycle₂_of_mem_cocycles₂ _ x.2
    refine ⟨normalize c hc, (normalization_preserves_class c hc).symm.trans ?_⟩
    congr

/-- The coordinate set for the twisted multiplication of Chapter 16. -/
structure Twisted (c : NormalCocycle G N) where
  kernel : N
  base : G

namespace Twisted

variable {c : NormalCocycle G N}

@[ext] theorem ext' {x y : Twisted c} (hm : x.kernel = y.kernel) (hg : x.base = y.base) :
    x = y := by cases x; cases y; congr

instance : Mul (Twisted c) :=
  ⟨fun x y => ⟨x.kernel * x.base • y.kernel * c.val (x.base,y.base), x.base * y.base⟩⟩
instance : One (Twisted c) := ⟨⟨1,1⟩⟩
instance : Inv (Twisted c) := ⟨fun x =>
  ⟨(x.base⁻¹ • x.kernel)⁻¹ * (c.val (x.base⁻¹,x.base))⁻¹, x.base⁻¹⟩⟩

@[simp] theorem kernel_mul (x y : Twisted c) :
    (x*y).kernel = x.kernel * x.base • y.kernel * c.val (x.base,y.base) := rfl
@[simp] theorem base_mul (x y : Twisted c) : (x*y).base = x.base*y.base := rfl
@[simp] theorem kernel_one : (1 : Twisted c).kernel = 1 := rfl
@[simp] theorem base_one : (1 : Twisted c).base = 1 := rfl
@[simp] theorem kernel_inv (x : Twisted c) :
    x⁻¹.kernel = (x.base⁻¹ • x.kernel)⁻¹ * (c.val (x.base⁻¹,x.base))⁻¹ := rfl
@[simp] theorem base_inv (x : Twisted c) : x⁻¹.base = x.base⁻¹ := rfl

instance : Group (Twisted c) where
  mul_assoc x y z := by
    ext
    · simp only [kernel_mul, base_mul, smul_mul', mul_smul]
      have hi := c.cocycle x.base y.base z.base
      calc
        _ = (x.kernel * x.base • y.kernel * (x.base • y.base • z.kernel)) *
              (c.val (x.base*y.base,z.base) * c.val (x.base,y.base)) := by ac_rfl
        _ = _ := by rw [hi]; ac_rfl
    · simp [mul_assoc]
  one_mul x := by ext <;> simp [c.left_one]
  mul_one x := by ext <;> simp [c.right_one]
  inv_mul_cancel x := by ext <;> simp [mul_assoc]

/-- The inverse coordinate agrees with the other expression in (16.4). -/
theorem inverse_kernel_formula (x : Twisted c) :
    x⁻¹.kernel = (x.base⁻¹ • (x.kernel * c.val (x.base,x.base⁻¹)))⁻¹ := by
  have h := c.cocycle x.base⁻¹ x.base x.base⁻¹
  simp only [inv_mul_cancel, mul_inv_cancel, c.left_one, c.right_one, one_mul, mul_one] at h
  rw [kernel_inv, h, smul_mul', mul_inv_rev, mul_comm]

/-- Canonical kernel homomorphism and quotient homomorphism. -/
def inclusion (c : NormalCocycle G N) : N →* Twisted c where
  toFun m := ⟨m,1⟩
  map_one' := rfl
  map_mul' m n := by ext <;> simp [c.left_one]

def projection (c : NormalCocycle G N) : Twisted c →* G where
  toFun := Twisted.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual exact sequence from the normalized cocycle. -/
def extension (c : NormalCocycle G N) : GroupExtension N (Twisted c) G where
  inl := inclusion c
  rightHom := projection c
  inl_injective := fun _ _ h => congrArg Twisted.kernel h
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨m,rfl⟩
      rfl
    · intro hx
      refine ⟨x.kernel, ?_⟩
      exact Twisted.ext' rfl hx.symm
  rightHom_surjective := fun g => ⟨⟨1,g⟩,rfl⟩

/-- Canonical normalized section (not asserted to be a homomorphism). -/
def sectionOf (c : NormalCocycle G N) : (extension c).Section :=
  ⟨fun g => ⟨1,g⟩, fun _ => rfl⟩

theorem extension_action (c : NormalCocycle G N) (x : Twisted c) (n : N) :
    x * (extension c).inl n = (extension c).inl (x.base • n) * x := by
  ext
  · change x.kernel * x.base • n * c.val (x.base,1) =
        (x.base • n) * (1 : G) • x.kernel * c.val (1,x.base)
    simp [c.left_one, c.right_one, mul_comm]
  · change x.base * 1 = 1 * x.base
    simp

theorem section_factors (c : NormalCocycle G N) (g h : G) :
    sectionOf c g * sectionOf c h = (extension c).inl (c.val (g,h)) * sectionOf c (g*h) := by
  ext
  · change 1 * g • (1:N) * c.val (g,h) =
       c.val (g,h) * (1:G) • (1:N) * c.val (1,g*h)
    simp [c.left_one]
  · change g*h = 1*(g*h)
    simp

end Twisted


/-- Commuting an element of the kernel across a lift is precisely the fixed
conjugation action of the quotient group. -/
def FixedAction {E : Type} [Group E] (S : GroupExtension N E G) : Prop :=
  ∀ (e : E) (n : N), e * S.inl n = S.inl (S.rightHom e • n) * e

/-- The commuting-lift condition is equivalent to the precise conjugation
identity appearing in Chapter 16. -/
theorem fixedAction_iff_conjugation {E : Type} [Group E] (S : GroupExtension N E G) :
    FixedAction S ↔ ∀ (e : E) (n : N),
      e * S.inl n * e⁻¹ = S.inl (S.rightHom e • n) := by
  constructor
  · intro h e n
    rw [h e n, mul_inv_cancel_right]
  · intro h e n
    exact (mul_inv_eq_iff_eq_mul.mp (h e n))

/-- Twisted extensions induce exactly the prescribed action. -/
theorem twisted_fixed_action (c : NormalCocycle G N) : FixedAction (Twisted.extension c) :=
  Twisted.extension_action c

section FactorOfExtension

variable {E : Type} [Group E] (S : GroupExtension N E G)

/-- The lift of one can always be chosen to be one. -/
noncomputable def normalizedSection : S.Section := by
  classical
  exact ⟨fun g => if g = 1 then 1 else S.surjInvRightHom g, fun g => by
    by_cases h : g = 1
    · simp [h]
    · simp [h, GroupExtension.Section.rightHom_section]⟩

omit [MulDistribMulAction G N] in
theorem normalizedSection_one : normalizedSection S 1 = 1 := by
  classical
  change (if (1 : G) = 1 then (1 : E) else _) = 1
  simp

omit [MulDistribMulAction G N] in
private theorem factor_exists (s : S.Section) (g h : G) :
    ∃ n : N, s g * s h = S.inl n * s (g*h) := by
  obtain ⟨n, hn⟩ := s.mul_mul_mul_inv_mem_range_inl g h
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

/-- The unique difference of the product of lifts from the lift of their product. -/
noncomputable def factor (s : S.Section) (gh : G × G) : N :=
  (factor_exists S s gh.1 gh.2).choose

omit [MulDistribMulAction G N] in
theorem factor_spec (s : S.Section) (g h : G) :
    s g * s h = S.inl (factor S s (g,h)) * s (g*h) :=
  (factor_exists S s g h).choose_spec

omit [MulDistribMulAction G N] in
theorem factor_unique (s : S.Section) (g h : G) (n : N)
    (hn : s g * s h = S.inl n * s (g*h)) : factor S s (g,h) = n :=
  S.inl_injective (mul_right_cancel ((factor_spec S s g h).symm.trans hn))

private theorem factor_cocycle (HS : FixedAction S) (s : S.Section) :
    IsMulCocycle₂ (factor S s) := by
  intro g h j
  apply S.inl_injective
  apply mul_right_cancel (b := s (g*(h*j)))
  simp only [map_mul, mul_assoc]
  have hmove := HS (s g) (factor S s (h,j))
  rw [s.rightHom_section] at hmove
  calc
    S.inl (factor S s (g*h,j)) * (S.inl (factor S s (g,h)) * s (g*(h*j))) =
        S.inl (factor S s (g,h)) * (S.inl (factor S s (g*h,j)) * s (g*(h*j))) := by
      simp only [← mul_assoc, ← map_mul]
      rw [mul_comm (factor S s (g*h,j))]
    _ = (s g * s h) * s j := by
      rw [← mul_assoc g h j, ← factor_spec S s (g*h) j, ← mul_assoc, ← factor_spec S s g h]
    _ = s g * (s h * s j) := mul_assoc _ _ _
    _ = S.inl (g • factor S s (h,j)) *
          (S.inl (factor S s (g,h*j)) * s (g*(h*j))) := by
      rw [factor_spec S s h j, ← mul_assoc, hmove, mul_assoc, factor_spec S s g (h*j)]

/-- A normalized section gives a normalized cocycle. -/
noncomputable def factorCocycle (HS : FixedAction S) (s : S.Section) (hs : s 1 = 1) :
    NormalCocycle G N where
  val := factor S s
  cocycle := factor_cocycle S HS s
  left_one g := factor_unique S s 1 g 1 (by simp [hs])
  right_one g := factor_unique S s g 1 1 (by simp [hs])

/-- Recover an arbitrary extension from its factor set, by the exact
homomorphism (m,g) ↦ i(m)s(g). Mathlib proves a homomorphism commuting
with both ends of short exact group sequences is an equivalence. -/
noncomputable def recoverExtension (HS : FixedAction S) (s : S.Section) (hs : s 1 = 1) :
    (Twisted.extension (factorCocycle S HS s hs)).Equiv S := by
  let c := factorCocycle S HS s hs
  let f : Twisted c →* E :=
    { toFun := fun x => S.inl x.kernel * s x.base
      map_one' := by change S.inl 1 * s 1 = 1; simp [hs]
      map_mul' := by
        intro x y
        have hmove := HS (s x.base) y.kernel
        rw [s.rightHom_section] at hmove
        change S.inl (x.kernel * x.base • y.kernel * factor S s (x.base,y.base)) *
          s (x.base*y.base) = (S.inl x.kernel * s x.base) * (S.inl y.kernel * s y.base)
        simp only [map_mul, mul_assoc]
        rw [← factor_spec S s x.base y.base, ← mul_assoc (S.inl (x.base • y.kernel)),
          ← hmove, mul_assoc] }
  apply GroupExtension.Equiv.ofMonoidHom f
  · ext n
    change S.inl n * s 1 = S.inl n
    simp [hs]
  · ext x
    change S.rightHom (S.inl x.kernel * s x.base) = x.base
    simp [s.rightHom_section]

end FactorOfExtension

section TwistedComparison

variable (c d : NormalCocycle G N)

/-- A difference by the coboundary of a normalized cochain gives an
equivalence through the exact coordinate change from Chapter 16. -/
noncomputable def equivalentOfCoboundary (a : G → N) (ha : a 1 = 1)
    (hd : ∀ g h, coboundary a (g,h) = c.val (g,h) / d.val (g,h)) :
    (Twisted.extension c).Equiv (Twisted.extension d) := by
  let f : Twisted c →* Twisted d :=
    { toFun := fun x => ⟨x.kernel * a x.base, x.base⟩
      map_one' := by ext <;> simp [ha]
      map_mul' := by
        intro x y
        ext
        · change (x.kernel * x.base • y.kernel * c.val (x.base,y.base)) * a (x.base*y.base) =
            x.kernel * a x.base * (x.base • (y.kernel * a y.base)) * d.val (x.base,y.base)
          have heq := hd x.base y.base
          simp only [coboundary] at heq
          have heq' : c.val (x.base,y.base) =
              (x.base • a y.base / a (x.base*y.base) * a x.base) * d.val (x.base,y.base) := by
            rw [heq, div_mul_cancel]
          rw [heq', smul_mul']
          rw [div_eq_mul_inv]
          calc
            _ = (a (x.base*y.base))⁻¹ * a (x.base*y.base) *
                (x.kernel * a x.base * (x.base • y.kernel * x.base • a y.base) *
                  d.val (x.base,y.base)) := by ac_rfl
            _ = _ := by simp [mul_assoc]
        · rfl }
  apply GroupExtension.Equiv.ofMonoidHom f
  · apply MonoidHom.ext
    intro n
    exact Twisted.ext' (by change n * a 1 = n; simp [ha]) rfl
  · rfl

theorem coboundaryOfEquivalent (e : (Twisted.extension c).Equiv (Twisted.extension d)) :
    ∃ a : G → N, ∀ g h, coboundary a (g,h) = c.val (g,h) / d.val (g,h) := by
  let a : G → N := fun g => (e (Twisted.sectionOf c g)).kernel
  have hbase (g : G) : (e (Twisted.sectionOf c g)).base = g :=
    e.rightHom_map (Twisted.sectionOf c g)
  refine ⟨a, fun g h => ?_⟩
  have heq := congrArg (fun x : Twisted d => x.kernel)
    (congrArg e (Twisted.section_factors c g h))
  simp only [map_mul, Twisted.kernel_mul, hbase, e.map_inl] at heq
  change a g * g • a h * d.val (g,h) =
    c.val (g,h) * (1 : G) • a (g*h) * d.val (1,g*h) at heq
  simp only [one_smul, d.left_one, mul_one] at heq
  unfold coboundary
  change g • a h / a (g*h) * a g = c.val (g,h) / d.val (g,h)
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  simpa [mul_assoc, mul_comm, mul_left_comm] using heq

/-- Twisted groups are equivalent as extensions, not just abstractly as
groups, if and only if their actual H² classes agree. -/
theorem twisted_equiv_iff :
    Nonempty ((Twisted.extension c).Equiv (Twisted.extension d)) ↔
      cohomologyClass c.val c.cocycle = cohomologyClass d.val d.cocycle := by
  rw [cohomologyClass_eq_iff]
  constructor
  · rintro ⟨e⟩
    exact coboundaryOfEquivalent c d e
  · rintro ⟨a,ha⟩
    exact ⟨equivalentOfCoboundary c d a (coboundary_cochain_normalized c d a ha) ha⟩

end TwistedComparison


/-- The zero (multiplicatively one) normalized cocycle. -/
def zeroCocycle : NormalCocycle G N :=
  ⟨fun _ => 1, by intro g h j; simp, fun _ => rfl, fun _ => rfl⟩

theorem zeroCocycle_class :
    cohomologyClass (zeroCocycle (G := G) (N := N)).val zeroCocycle.cocycle = 0 := by
  change H2π _ (cocyclesOfIsMulCocycle₂ zeroCocycle.cocycle) = 0
  have heq : cocyclesOfIsMulCocycle₂ (zeroCocycle (G := G) (N := N)).cocycle = 0 := by
    ext g h
    rfl
  rw [heq, map_zero]

/-- The chosen normalized section gives this actual cohomology invariant. -/
noncomputable def extensionClass {E : Type} [Group E] (S : GroupExtension N E G)
    (HS : FixedAction S) : H2 (coeff G N) :=
  cohomologyClass (factorCocycle S HS (normalizedSection S) (normalizedSection_one S)).val
    (factorCocycle S HS (normalizedSection S) (normalizedSection_one S)).cocycle

theorem extensionClass_eq_iff {E E' : Type} [Group E] [Group E']
    (S : GroupExtension N E G) (S' : GroupExtension N E' G)
    (HS : FixedAction S) (HS' : FixedAction S') :
    extensionClass S HS = extensionClass S' HS' ↔ Nonempty (S.Equiv S') := by
  let s := normalizedSection S
  let s' := normalizedSection S'
  let c := factorCocycle S HS s (normalizedSection_one S)
  let d := factorCocycle S' HS' s' (normalizedSection_one S')
  let e := recoverExtension S HS s (normalizedSection_one S)
  let e' := recoverExtension S' HS' s' (normalizedSection_one S')
  change cohomologyClass c.val c.cocycle = cohomologyClass d.val d.cocycle ↔ _
  rw [← twisted_equiv_iff c d]
  constructor
  · rintro ⟨h⟩
    exact ⟨(e.symm.trans h).trans e'⟩
  · rintro ⟨h⟩
    exact ⟨(e.trans h).trans e'.symm⟩

/-- The cohomology invariant does not depend on which normalized section
was chosen, for any actual extension. -/
theorem section_independence {E : Type} [Group E] (S : GroupExtension N E G)
    (HS : FixedAction S) (s : S.Section) (hs : s 1 = 1) :
    extensionClass S HS =
      cohomologyClass (factorCocycle S HS s hs).val (factorCocycle S HS s hs).cocycle := by
  let c := factorCocycle S HS (normalizedSection S) (normalizedSection_one S)
  let d := factorCocycle S HS s hs
  change cohomologyClass c.val c.cocycle = cohomologyClass d.val d.cocycle
  rw [← twisted_equiv_iff c d]
  exact ⟨(recoverExtension S HS (normalizedSection S) (normalizedSection_one S)).trans
    (recoverExtension S HS s hs).symm⟩

/-- The canonical extension realizes exactly its defining cocycle's class. -/
theorem extensionClass_twisted (c : NormalCocycle G N) :
    extensionClass (Twisted.extension c) (twisted_fixed_action c) =
      cohomologyClass c.val c.cocycle := by
  let S := Twisted.extension c
  let HS := twisted_fixed_action c
  let d := factorCocycle S HS (normalizedSection S) (normalizedSection_one S)
  change cohomologyClass d.val d.cocycle = cohomologyClass c.val c.cocycle
  rw [← twisted_equiv_iff d c]
  exact ⟨recoverExtension S HS (normalizedSection S) (normalizedSection_one S)⟩

/-- Zero cocycle gives an actual splitting. -/
def zeroTwistedSplitting : (Twisted.extension (zeroCocycle (G := G) (N := N))).Splitting where
  toFun := fun g => ⟨1,g⟩
  map_one' := rfl
  map_mul' g h := by
    apply Twisted.ext'
    · change (1 : N) = 1 * g • (1 : N) * 1
      simp
    · rfl
  rightInverse_rightHom _ := rfl

/-- The zero class is exactly the split-extension class. -/
theorem extensionClass_zero_iff_split {E : Type} [Group E] (S : GroupExtension N E G)
    (HS : FixedAction S) : extensionClass S HS = 0 ↔ Nonempty S.Splitting := by
  constructor
  · intro h
    let S₀ := Twisted.extension (zeroCocycle (G := G) (N := N))
    have h₀ : extensionClass S₀ (twisted_fixed_action zeroCocycle) = 0 :=
      (extensionClass_twisted zeroCocycle).trans zeroCocycle_class
    obtain ⟨e⟩ := (extensionClass_eq_iff S₀ S (twisted_fixed_action zeroCocycle) HS).1
      (h₀.trans h.symm)
    refine ⟨{
      toMonoidHom := e.toMulEquiv.toMonoidHom.comp zeroTwistedSplitting.toMonoidHom
      rightInverse_rightHom := ?_ }⟩
    intro g
    exact e.rightHom_map (zeroTwistedSplitting g)
  · rintro ⟨s⟩
    let t := s.toSection
    have ht : t 1 = 1 := s.toMonoidHom.map_one
    rw [section_independence S HS t ht]
    let d := factorCocycle S HS t ht
    have hf : d.val = zeroCocycle.val := by
      funext gh
      rcases gh with ⟨g,h⟩
      change factor S t (g,h) = 1
      apply factor_unique S t g h 1
      change s g * s h = S.inl 1 * s (g*h)
      rw [map_one, one_mul, map_mul]
    calc
      cohomologyClass d.val d.cocycle =
          cohomologyClass zeroCocycle.val (zeroCocycle (G := G) (N := N)).cocycle := by congr
      _ = 0 := zeroCocycle_class

/-- The split extension has the actual semidirect-product description, with
exactly the originally prescribed action, not just some unspecified action. -/
theorem extensionClass_zero_iff_semidirect {E : Type} [Group E] (S : GroupExtension N E G)
    (HS : FixedAction S) :
    extensionClass S HS = 0 ↔ ∃ s : S.Splitting,
      (∀ g n, s.conjAct g n = g • n) ∧
      Nonempty ((SemidirectProduct.toGroupExtension s.conjAct).Equiv S) := by
  rw [extensionClass_zero_iff_split S HS]
  constructor
  · rintro ⟨s⟩
    refine ⟨s, fun g n => ?_, ⟨s.semidirectProductToGroupExtensionEquiv⟩⟩
    apply S.inl_injective
    change S.inl (S.conjAct (s g) n) = S.inl (g • n)
    rw [S.inl_conjAct_comm, (fixedAction_iff_conjugation S).1 HS, s.rightHom_splitting]
  · rintro ⟨s,_,_⟩
    exact ⟨s⟩

/-- Bundle a middle group and the fixed-action short exact sequence.
The underlying group types lie in Type, matching Mathlib's action-to-representation
conversion. -/
structure ExtensionData (G N : Type) [Group G] [CommGroup N] [MulDistribMulAction G N] where
  carrier : Type
  group : Group carrier
  extension : @GroupExtension N carrier G _ group _
  fixed : @FixedAction N G _ _ _ carrier group extension

attribute [instance] ExtensionData.group

/-- Equivalence of extensions preserves the prescribed kernel and quotient,
not merely the isomorphism type of the middle group. -/
instance : Setoid (ExtensionData G N) where
  r x y := Nonempty (x.extension.Equiv y.extension)
  iseqv :=
    ⟨fun x => ⟨GroupExtension.Equiv.refl x.extension⟩,
      fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The equivalence classes of actual fixed-action short exact group sequences. -/
abbrev ExtensionClasses (G N : Type) [Group G] [CommGroup N] [MulDistribMulAction G N] :=
  Quotient (inferInstance : Setoid (ExtensionData G N))

/-- The actual cocycle H² class descends to the quotient of extensions. -/
noncomputable def classify : ExtensionClasses G N → H2 (coeff G N) :=
  Quotient.lift (fun x => extensionClass x.extension x.fixed) (fun x y h =>
    (extensionClass_eq_iff x.extension y.extension x.fixed y.fixed).2 h)

/-- Surjectivity is realized by the explicit multiplication, and injectivity
is equivalence of actual group extensions. -/
theorem classify_bijective : Function.Bijective (classify (G := G) (N := N)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound ((extensionClass_eq_iff x.extension y.extension x.fixed y.fixed).1 h)
  · intro z
    obtain ⟨c,hc⟩ := normalized_representatives z
    let S : ExtensionData G N :=
      ⟨Twisted c, inferInstance, Twisted.extension c, twisted_fixed_action c⟩
    exact ⟨Quotient.mk _ S, (extensionClass_twisted c).trans hc⟩

/-- Chapter 16.2: H² is in bijection with the fixed-action extension classes. -/
noncomputable def classificationEquiv : ExtensionClasses G N ≃ H2 (coeff G N) :=
  Equiv.ofBijective classify classify_bijective

end MathLibrary.HomologicalAlgebra.GroupExtensionH2
