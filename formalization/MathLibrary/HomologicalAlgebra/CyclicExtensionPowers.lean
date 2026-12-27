import MathLibrary.HomologicalAlgebra.GroupExtensionH2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Reading cyclic group extension classes from a lift's power

This module compares the actual H² class supplied by the previous group-extension
classification to the invariant/norm quotient. It uses the cyclic group with
elements ZMod n in multiplicative notation, and multiplicative notation also
for the abelian coefficient group.
-/

set_option autoImplicit false

open MathLibrary.HomologicalAlgebra.GroupExtensionH2
open scoped BigOperators

namespace MathLibrary.HomologicalAlgebra.CyclicExtensionPowers

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

def generator (n : ℕ) : Cyclic n := Multiplicative.ofAdd 1

def exponent {n : ℕ} (g : Cyclic n) : ℕ := g.toAdd.val

variable {n : ℕ} [NeZero n] {N : Type} [CommGroup N] [MulDistribMulAction (Cyclic n) N]

private theorem npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

omit [NeZero n] in
@[simp] theorem exponent_one : exponent (1 : Cyclic n) = 0 := ZMod.val_zero

theorem exponent_lt (g : Cyclic n) : exponent g < n := ZMod.val_lt _

omit [NeZero n] in
theorem generator_pow (j : ℕ) :
    (generator n ^ j).toAdd = (j : ZMod n) := by
  change j • (1 : ZMod n) = _
  simp

omit [NeZero n] in
@[simp] theorem generator_pow_n : generator n ^ n = 1 := by
  change ((generator n ^ n).toAdd : ZMod n) = 0
  rw [generator_pow, ZMod.natCast_self]

@[simp] theorem generator_pow_exponent (g : Cyclic n) : generator n ^ exponent g = g := by
  change (generator n ^ exponent g).toAdd = g.toAdd
  rw [generator_pow]
  exact ZMod.natCast_zmod_val _

omit [NeZero n] in
@[simp] theorem exponent_generator_pow (j : ℕ) :
    exponent (generator n ^ j) = j % n := by
  unfold exponent
  rw [generator_pow, ZMod.val_natCast]

theorem exponent_mul (g h : Cyclic n) :
    exponent (g*h) = (exponent g + exponent h) % n :=
  ZMod.val_add _ _

/-- Coefficients fixed by the whole cyclic group. -/
def invariants (n : ℕ) (N : Type) [CommGroup N] [MulDistribMulAction (Cyclic n) N] :
    Subgroup N where
  carrier := {a | ∀ g : Cyclic n, g • a = a}
  one_mem' := fun g => smul_one g
  mul_mem' := fun ha hb g => by rw [smul_mul', ha g, hb g]
  inv_mem' := fun ha g => by rw [smul_inv', ha g]

/-- Invariance under the generator suffices for every group element. -/
theorem generator_fixed_iff (a : N) :
    a ∈ invariants n N ↔ generator n • a = a := by
  constructor
  · intro h
    exact h (generator n)
  · intro h g
    have hp (j : ℕ) : generator n ^ j • a = a := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_smul, ih, h]
    rw [← generator_pow_exponent g]
    exact hp _

/-- Norm, in multiplicative notation for the coefficient group. -/
def normProduct (b : N) (m : ℕ) : N :=
  ∏ i ∈ Finset.range m, generator n ^ i • b

private theorem norm_fixed (b : N) : normProduct (n := n) b n ∈ invariants n N := by
  rw [generator_fixed_iff]
  unfold normProduct
  rw [Finset.smul_prod']
  have hpow (i : ℕ) : generator n • (generator n ^ i • b) =
      generator n ^ (i+1) • b := by rw [pow_succ', mul_smul]
  simp only [hpow]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hn : generator n ^ (m+1) = 1 :=
    (congrArg (fun j => generator n ^ j) hm).symm.trans generator_pow_n
  have hr : Finset.range n = Finset.range (m+1) := congrArg Finset.range hm
  rw [hr]
  calc
    _ = (∏ i ∈ Finset.range m, generator n ^ (i+1) • b) *
        (generator n ^ (m+1) • b) := Finset.prod_range_succ _ _
    _ = (∏ i ∈ Finset.range m, generator n ^ (i+1) • b) * b := by rw [hn, one_smul]
    _ = _ := by rw [Finset.prod_range_succ', pow_zero, one_smul]

/-- The norm map to the fixed subgroup, with multiplicativity proved
coordinatewise and invariance from the cyclic rotation. -/
def normHom : N →* invariants n N where
  toFun b := ⟨normProduct (n := n) b n, norm_fixed b⟩
  map_one' := Subtype.ext (by simp [normProduct])
  map_mul' b c := Subtype.ext (by
    change normProduct (n := n) (b*c) n = normProduct (n := n) b n * normProduct (n := n) c n
    simp only [normProduct, smul_mul', Finset.prod_mul_distrib])

private theorem div_add_decompose (x y : ℕ) :
    (x+y)/n = x/n + y/n + ((x%n+y%n)/n) := by
  have h : x+y = (x%n+y%n) + n*(x/n+y/n) := by
    rw [Nat.mul_add]
    have hx := Nat.mod_add_div x n
    have hy := Nat.mod_add_div y n
    omega
  calc
    _ = ((x%n+y%n) + n*(x/n+y/n))/n := congrArg (· / n) h
    _ = _ := by rw [Nat.add_mul_div_left _ _ npos]; omega

private theorem carry_associative (x y z : ℕ) (hx : x < n) (_hy : y < n) (hz : z < n) :
    (x+y)/n + ((x+y)%n+z)/n = (y+z)/n + (x+(y+z)%n)/n := by
  have h₁ := div_add_decompose (n := n) (x+y) z
  have h₂ := div_add_decompose (n := n) x (y+z)
  rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz, Nat.add_zero] at h₁
  rw [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.zero_add] at h₂
  rw [Nat.add_assoc] at h₁
  omega

/-- The actual cyclic carry factor set, for every invariant a. -/
def carryCocycle (a : invariants n N) : NormalCocycle (Cyclic n) N where
  val gh := (a : N)^((exponent gh.1+exponent gh.2)/n)
  cocycle g h j := by
    change (a : N)^((exponent (g*h)+exponent j)/n) *
      (a : N)^((exponent g+exponent h)/n) =
        g • (a : N)^((exponent h+exponent j)/n) *
          (a : N)^((exponent g+exponent (h*j))/n)
    rw [smul_pow', a.2 g, exponent_mul, exponent_mul, ← pow_add, ← pow_add]
    congr 1
    rw [Nat.add_comm (((exponent g+exponent h)%n+exponent j)/n)]
    exact carry_associative _ _ _ (exponent_lt g) (exponent_lt h) (exponent_lt j)
  left_one g := by
    simp [Nat.div_eq_of_lt (exponent_lt g)]
  right_one g := by
    simp [Nat.div_eq_of_lt (exponent_lt g)]

/-- The lift of the generator in the carry extension. The 1/n term makes
the formula valid even for the trivial cyclic group n=1. -/
def carryLift (a : invariants n N) : Twisted (carryCocycle a) :=
  ⟨(a : N)^(1/n), generator n⟩

theorem carryLift_base (a : invariants n N) :
    (Twisted.extension (carryCocycle a)).rightHom (carryLift a) = generator n := rfl

/-- Powers in the carry extension encode both the carry count and the
remaining exponent, not just the projection. -/
theorem carryLift_pow (a : invariants n N) (j : ℕ) :
    carryLift a ^ j = (⟨(a : N)^(j/n), generator n ^ j⟩ : Twisted (carryCocycle a)) := by
  induction j with
  | zero =>
    apply Twisted.ext' <;> simp
  | succ j ih =>
    rw [pow_succ, ih]
    apply Twisted.ext'
    · change (a : N)^(j/n) * (generator n ^ j) • (a : N)^(1/n) *
        (a : N)^((exponent (generator n ^ j)+exponent (generator n))/n) = (a : N)^((j+1)/n)
      rw [smul_pow', a.2 (generator n ^ j), ← pow_add, ← pow_add,
        exponent_generator_pow, show exponent (generator n) = 1%n from
          pow_one (generator n) ▸ exponent_generator_pow (n := n) 1]
      exact congrArg ((a : N) ^ ·) (div_add_decompose (n := n) j 1).symm
    · change generator n ^ j * generator n = generator n ^ (j+1)
      rw [pow_succ]

theorem carryLift_power_n (a : invariants n N) :
    carryLift a ^ n = (Twisted.extension (carryCocycle a)).inl a := by
  rw [carryLift_pow, Nat.div_self npos, pow_one, generator_pow_n]
  rfl


section LiftPower

variable {E : Type} [Group E] (S : GroupExtension N E (Cyclic n))

omit [NeZero n] [MulDistribMulAction (Cyclic n) N] in
/-- A generator lift's n-th power lies in the actual extension kernel. -/
theorem lift_power_exists (T : E) (hT : S.rightHom T = generator n) :
    ∃ a : N, T^n = S.inl a := by
  have h : T^n ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hT, generator_pow_n]
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

/-- Its uniquely determined kernel element is invariant. -/
theorem lift_power_invariant (HS : FixedAction S) (T : E) (hT : S.rightHom T = generator n)
    (a : N) (ha : T^n = S.inl a) : a ∈ invariants n N := by
  rw [generator_fixed_iff]
  have h := HS T a
  rw [hT] at h
  apply S.inl_injective
  apply mul_right_cancel (b := T)
  calc
    _ = T * S.inl a := h.symm
    _ = S.inl a * T := by rw [← ha, ← pow_succ', ← pow_succ]

omit [NeZero n] in
/-- Change a lift by a kernel element: actual power identity at every exponent,
so at n the difference in the power invariant is precisely the norm. -/
theorem shifted_lift_pow (HS : FixedAction S) (T : E) (hT : S.rightHom T = generator n)
    (b : N) (j : ℕ) :
    (S.inl b * T)^j = S.inl (normProduct (n := n) b j) * T^j := by
  induction j with
  | zero => simp [normProduct]
  | succ j ih =>
    have hmove := HS (T^j) b
    rw [map_pow, hT] at hmove
    rw [pow_succ, ih, pow_succ]
    simp only [normProduct, Finset.prod_range_succ, map_mul]
    change (S.inl (normProduct (n := n) b j) * T^j) * (S.inl b * T) =
      (S.inl (normProduct (n := n) b j) * S.inl (generator n ^ j • b)) * (T^j*T)
    simp only [mul_assoc]
    rw [← mul_assoc (T^j), hmove, mul_assoc]

theorem changed_lift_invariant (HS : FixedAction S) (T : E) (hT : S.rightHom T = generator n)
    (b a : N) (ha : T^n = S.inl a) :
    (S.inl b * T)^n = S.inl ((normHom (n := n) b : N) * a) := by
  rw [shifted_lift_pow S HS T hT b n, ha, ← map_mul]
  rfl

omit [NeZero n] [MulDistribMulAction (Cyclic n) N] in
/-- Every other generator lift differs by a unique kernel element. -/
theorem lift_difference (T T' : E) (hT : S.rightHom T = generator n)
    (hT' : S.rightHom T' = generator n) :
    ∃! b : N, T' = S.inl b * T := by
  have h : T' * T⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hT, hT', mul_inv_cancel]
  obtain ⟨b,hb⟩ := h
  refine ⟨b, ?_, ?_⟩
  · change T' = S.inl b * T
    rw [hb, inv_mul_cancel_right]
  · intro c hc
    change T' = S.inl c * T at hc
    apply S.inl_injective
    apply mul_right_cancel (b := T)
    rw [← hc, hb, inv_mul_cancel_right]

/-- The section using the unique representative exponent in [0,n). -/
def powerSection (T : E) (hT : S.rightHom T = generator n) : S.Section :=
  ⟨fun g => T^exponent g, fun g => by
    rw [map_pow, hT, generator_pow_exponent]⟩

omit [MulDistribMulAction (Cyclic n) N] in
theorem powerSection_one (T : E) (hT : S.rightHom T = generator n) :
    powerSection S T hT 1 = 1 := by
  change T^exponent (1 : Cyclic n) = 1
  rw [exponent_one, pow_zero]

omit [NeZero n] in
/-- Ordinary Euclidean division of a power, in the actual middle group. -/
theorem lift_power_reduce (T : E) (j : ℕ) :
    T^j = (T^n)^(j/n) * T^(j%n) := by
  rw [← pow_mul, ← pow_add, Nat.add_comm (n*(j/n)), Nat.mod_add_div]

/-- The section defined by any generator lift with invariant a has exactly
the carry cocycle c_a, and not merely some cohomologous representative. -/
theorem powerSection_factor (HS : FixedAction S) (T : E) (hT : S.rightHom T = generator n)
    (a : invariants n N) (ha : T^n = S.inl a) :
    (factorCocycle S HS (powerSection S T hT) (powerSection_one S T hT)).val =
      (carryCocycle a).val := by
  funext gh
  rcases gh with ⟨g,h⟩
  change factor S (powerSection S T hT) (g,h) = (a : N)^((exponent g+exponent h)/n)
  apply factor_unique S (powerSection S T hT)
  change T^exponent g * T^exponent h =
    S.inl ((a : N)^((exponent g+exponent h)/n)) * T^exponent (g*h)
  rw [← pow_add, exponent_mul, map_pow]
  rw [lift_power_reduce (n := n) T (exponent g+exponent h), ha]

/-- Thus the actual H² class of an arbitrary extension is the carry class
of the power of any chosen generator lift. -/
theorem extension_class_from_power (HS : FixedAction S) (T : E)
    (hT : S.rightHom T = generator n) (a : invariants n N) (ha : T^n = S.inl a) :
    extensionClass S HS = cohomologyClass (carryCocycle a).val (carryCocycle a).cocycle := by
  rw [section_independence S HS (powerSection S T hT) (powerSection_one S T hT)]
  congr 1
  exact powerSection_factor S HS T hT a ha

/-- If a lift of the generator has n-th power one, its power section is an actual
group homomorphism, including the trivial-group case. -/
def splitting_of_lift_power_one (T : E) (hT : S.rightHom T = generator n) (hpow : T^n = 1) :
    S.Splitting where
  toFun g := T^exponent g
  map_one' := powerSection_one S T hT
  map_mul' g h := by
    change T^exponent (g*h) = T^exponent g * T^exponent h
    rw [← pow_add, exponent_mul, lift_power_reduce (n := n) T (exponent g+exponent h), hpow,
      one_pow, one_mul]
  rightInverse_rightHom g := by rw [map_pow, hT, generator_pow_exponent]

end LiftPower


open groupCohomology

/-- The actual H² of the cyclic group, written as a multiplicative group to
match the coefficient/extension notation in this module. -/
abbrev Cohomology (n : ℕ) (N : Type) [CommGroup N] [MulDistribMulAction (Cyclic n) N] :=
  Multiplicative (H2 (coeff (Cyclic n) N))

/-- Sending an invariant to its carry class in the actual H². -/
noncomputable def carryHom : invariants n N →* Cohomology n N where
  toFun a := Multiplicative.ofAdd (cohomologyClass (carryCocycle a).val (carryCocycle a).cocycle)
  map_one' := by
    change cohomologyClass (carryCocycle (1 : invariants n N)).val (carryCocycle 1).cocycle = 0
    unfold cohomologyClass
    have h : cocyclesOfIsMulCocycle₂ (carryCocycle (1 : invariants n N)).cocycle = 0 := by
      ext g h
      change (1 : N)^((exponent g+exponent h)/n) = 1
      simp
    rw [h, map_zero]
  map_mul' a b := by
    change cohomologyClass (carryCocycle (a*b)).val (carryCocycle (a*b)).cocycle =
      cohomologyClass (carryCocycle a).val (carryCocycle a).cocycle +
        cohomologyClass (carryCocycle b).val (carryCocycle b).cocycle
    simp only [cohomologyClass, ← map_add]
    congr 1
    ext g h
    change ((a : N)*(b : N))^((exponent g+exponent h)/n) =
      (a : N)^((exponent g+exponent h)/n) * (b : N)^((exponent g+exponent h)/n)
    exact mul_pow _ _ _

/-- Every actual H² class is a carry class: choose a representative actual
extension, a lift of the cyclic generator, and its unique power invariant. -/
theorem carryHom_surjective : Function.Surjective (carryHom (n := n) (N := N)) := by
  intro z
  obtain ⟨c,hc⟩ := normalized_representatives z.toAdd
  let S := Twisted.extension c
  let HS := twisted_fixed_action c
  obtain ⟨T,hT⟩ := S.rightHom_surjective (generator n)
  obtain ⟨a,ha⟩ := lift_power_exists S T hT
  let a' : invariants n N := ⟨a,lift_power_invariant S HS T hT a ha⟩
  refine ⟨a', ?_⟩
  change cohomologyClass (carryCocycle a').val (carryCocycle a').cocycle = z.toAdd
  exact (extension_class_from_power S HS T hT a' ha).symm.trans
    ((extensionClass_twisted c).trans hc)

/-- The norm image is exactly the kernel of the carry class hom:
a lift can be adjusted to have power one if and only if the invariant is a norm. -/
theorem norm_range_eq_carry_ker :
    (normHom (n := n) (N := N)).range = (carryHom (n := n) (N := N)).ker := by
  ext a
  let c := carryCocycle a
  let S := Twisted.extension c
  let HS := twisted_fixed_action c
  let T := carryLift a
  have hT : S.rightHom T = generator n := carryLift_base a
  have hpow : T^n = S.inl a := carryLift_power_n a
  have heq : extensionClass S HS = (carryHom a).toAdd := extensionClass_twisted c
  constructor
  · rintro ⟨b,hb⟩
    have hshift : (S.inl b⁻¹ * T)^n = 1 := by
      rw [changed_lift_invariant S HS T hT b⁻¹ a hpow]
      have h' : ((normHom (n := n) b⁻¹ : invariants n N) : N) * a = 1 := by
        rw [map_inv, hb]
        exact inv_mul_cancel _
      rw [h', map_one]
    have hT' : S.rightHom (S.inl b⁻¹ * T) = generator n := by simp [hT]
    have hsplit : extensionClass S HS = 0 := (extensionClass_zero_iff_split S HS).2
      ⟨splitting_of_lift_power_one S (S.inl b⁻¹ * T) hT' hshift⟩
    rw [MonoidHom.mem_ker]
    change (carryHom a).toAdd = 0
    exact heq.symm.trans hsplit
  · intro h
    have hz : extensionClass S HS = 0 := heq.trans (MonoidHom.mem_ker.1 h)
    obtain ⟨s⟩ := (extensionClass_zero_iff_split S HS).1 hz
    let T' := s (generator n)
    have hT' : S.rightHom T' = generator n := s.rightHom_splitting _
    have hpow' : T'^n = 1 := by
      change (s (generator n))^n = 1
      rw [← map_pow, generator_pow_n, map_one]
    obtain ⟨b,hb,_⟩ := lift_difference S T T' hT hT'
    have h := changed_lift_invariant S HS T hT b a hpow
    rw [← hb, hpow'] at h
    have hinv : ((normHom (n := n) b : invariants n N) : N) * a = 1 :=
      S.inl_injective (h.symm.trans (map_one _).symm)
    have hbn : (normHom (n := n) b : invariants n N) * a = 1 := Subtype.ext hinv
    refine ⟨b⁻¹, ?_⟩
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_right hbn

/-- Invariants modulo the norm subgroup, isomorphic as a group to
Mathlib's actual H² by the explicit carry map. -/
noncomputable def normQuotientEquiv :
    (invariants n N ⧸ (normHom (n := n) (N := N)).range) ≃* Cohomology n N :=
  QuotientGroup.liftEquiv _ carryHom_surjective norm_range_eq_carry_ker

/-- The isomorphism evaluates the quotient class via precisely the carry
cocycle, rather than merely an abstract isomorphism from a periodic resolution. -/
theorem normQuotientEquiv_apply (a : invariants n N) :
    normQuotientEquiv (QuotientGroup.mk a) = carryHom a := rfl

/-- An actual cyclic extension's class is precisely the image of the residual
class of its generator lift's power under the invariant/norm quotient
identification. -/
theorem extension_class_in_norm_quotient {E : Type} [Group E]
    (S : GroupExtension N E (Cyclic n)) (HS : FixedAction S)
    (T : E) (hT : S.rightHom T = generator n) (a : invariants n N) (ha : T^n = S.inl a) :
    normQuotientEquiv (QuotientGroup.mk a) = Multiplicative.ofAdd (extensionClass S HS) := by
  rw [normQuotientEquiv_apply]
  exact (extension_class_from_power S HS T hT a ha).symm


/-- The difference of two power invariants is a norm exactly when the
actual cohomology classes of the corresponding carry extensions are equal. -/
theorem carry_classes_eq_iff_norm (a b : invariants n N) :
    carryHom a = carryHom b ↔ ∃ d : N, normHom d = a * b⁻¹ := by
  change carryHom a = carryHom b ↔ a * b⁻¹ ∈ (normHom (n := n)).range
  rw [norm_range_eq_carry_ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

/-- Two actual cyclic extensions are equivalent, preserving both ends, iff
their respective power invariants differ by a norm. -/
theorem equivalent_iff_power_diff_norm {E E' : Type} [Group E] [Group E']
    (S : GroupExtension N E (Cyclic n)) (HS : FixedAction S)
    (S' : GroupExtension N E' (Cyclic n)) (HS' : FixedAction S')
    (T : E) (hT : S.rightHom T = generator n) (a : invariants n N) (ha : T^n = S.inl a)
    (T' : E') (hT' : S'.rightHom T' = generator n) (b : invariants n N) (hb : T'^n = S'.inl b) :
    Nonempty (S.Equiv S') ↔ ∃ d : N, normHom d = a * b⁻¹ := by
  rw [← extensionClass_eq_iff S S' HS HS', extension_class_from_power S HS T hT a ha,
    extension_class_from_power S' HS' T' hT' b hb]
  exact carry_classes_eq_iff_norm a b

/-- The residual class is independent of which generator lift was chosen. -/
theorem residual_class_independent {E : Type} [Group E]
    (S : GroupExtension N E (Cyclic n)) (HS : FixedAction S)
    (T T' : E) (hT : S.rightHom T = generator n) (hT' : S.rightHom T' = generator n)
    (a b : invariants n N) (ha : T^n = S.inl a) (hb : T'^n = S.inl b) :
    (QuotientGroup.mk a : invariants n N ⧸ (normHom (n := n)).range) =
      QuotientGroup.mk b := by
  apply normQuotientEquiv.injective
  rw [extension_class_in_norm_quotient S HS T hT a ha,
    extension_class_in_norm_quotient S HS T' hT' b hb]

end MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
