import MathLibrary.Combinatorics.Singer.TraceKernel
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Projectivization.Cardinality

namespace MathLibrary.Combinatorics.Singer

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The base-field units as a subgroup of the extension-field units. -/
def base_scalar_units : Subgroup Lˣ :=
  (Units.map (algebraMap K L).toMonoidHom).range

/-- The nonzero vectors of the actual trace kernel. -/
abbrev NonzeroTraceKernel := {x : (Algebra.trace K L).ker // x ≠ 0}

/-- The coset of a nonzero trace-zero vector in the Singer quotient. -/
def trace_kernel_coset (x : NonzeroTraceKernel K L) : Lˣ ⧸ base_scalar_units K L :=
  QuotientGroup.mk' (base_scalar_units K L)
    (Units.mk0 x.val.val (fun h ↦ x.property (Subtype.ext h)))

/-- The support obtained by taking the classes of all nonzero trace-zero vectors. -/
def trace_kernel_support : Set (Lˣ ⧸ base_scalar_units K L) :=
  Set.range (trace_kernel_coset K L)

/-- Equality of the actual multiplicative classes is exactly scalar equivalence
by a unit of the base field. -/
theorem trace_kernel_coset_eq_iff (x y : NonzeroTraceKernel K L) :
    trace_kernel_coset K L x = trace_kernel_coset K L y ↔ ∃ u : Kˣ, u • y.val = x.val := by
  constructor
  · intro h
    obtain ⟨z, hz, heq⟩ := (QuotientGroup.mk'_eq_mk' (base_scalar_units K L)).mp h.symm
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, Subtype.ext ?_⟩
    have hv := congrArg Units.val heq
    change y.val.val * (z : L) = x.val.val at hv
    rw [← hu] at hv
    change y.val.val * algebraMap K L (u : K) = x.val.val at hv
    change (u : K) • y.val.val = x.val.val
    rw [Algebra.smul_def, mul_comm]
    exact hv
  · rintro ⟨u, hu⟩
    apply Eq.symm
    apply (QuotientGroup.mk'_eq_mk' (base_scalar_units K L)).mpr
    refine ⟨Units.map (algebraMap K L).toMonoidHom u, ⟨u, rfl⟩, Units.ext ?_⟩
    have hv : (u : K) • y.val.val = x.val.val := congrArg Subtype.val hu
    rw [Algebra.smul_def] at hv
    change y.val.val * algebraMap K L (u : K) = x.val.val
    rw [mul_comm]
    exact hv

/-- The projective points of the trace kernel are exactly the support classes
in the multiplicative quotient. -/
noncomputable def projective_equiv_trace_kernel_support :
    Projectivization K (Algebra.trace K L).ker ≃ trace_kernel_support K L := by
  let point (p : Projectivization K (Algebra.trace K L).ker) :
      trace_kernel_support K L :=
    ⟨trace_kernel_coset K L ⟨p.rep, p.rep_nonzero⟩, ⟨⟨p.rep, p.rep_nonzero⟩, rfl⟩⟩
  have eq_classes (x y : NonzeroTraceKernel K L) :
      trace_kernel_coset K L x = trace_kernel_coset K L y ↔
        Projectivization.mk K x.val x.property = Projectivization.mk K y.val y.property :=
    (trace_kernel_coset_eq_iff K L x y).trans
      (Projectivization.mk_eq_mk_iff K x.val y.val x.property y.property).symm
  apply Equiv.ofBijective point
  constructor
  · intro p q h
    calc
      p = Projectivization.mk K p.rep p.rep_nonzero := p.mk_rep.symm
      _ = Projectivization.mk K q.rep q.rep_nonzero :=
        (eq_classes _ _).mp (congrArg Subtype.val h)
      _ = q := q.mk_rep
  · rintro ⟨_, x, rfl⟩
    let p := Projectivization.mk K x.val x.property
    refine ⟨p, Subtype.ext ?_⟩
    exact (eq_classes ⟨p.rep, p.rep_nonzero⟩ x).mpr p.mk_rep

/-- Each actual support class has one nonzero kernel representative per base-field unit. -/
theorem trace_kernel_support_fiber_card (c : trace_kernel_support K L) :
    Nat.card {x : NonzeroTraceKernel K L // trace_kernel_coset K L x = c.val} =
      Nat.card K - 1 := by
  obtain ⟨x, hx⟩ := c.property
  let scaled (u : Kˣ) : NonzeroTraceKernel K L :=
    ⟨(u : K) • x.val, smul_ne_zero u.ne_zero x.property⟩
  let to_fiber (u : Kˣ) :
      {y : NonzeroTraceKernel K L // trace_kernel_coset K L y = c.val} :=
    ⟨scaled u, ((trace_kernel_coset_eq_iff K L (scaled u) x).mpr ⟨u, rfl⟩).trans hx⟩
  have hbij : Function.Bijective to_fiber := by
    constructor
    · intro a b h
      have hv : (a : K) • x.val = (b : K) • x.val :=
        congrArg (fun y : {z : NonzeroTraceKernel K L // trace_kernel_coset K L z = c.val}
          ↦ y.val.val) h
      exact Units.ext (smul_left_injective K x.property hv)
    · intro y
      obtain ⟨u, hu⟩ := (trace_kernel_coset_eq_iff K L y.val x).mp (y.property.trans hx.symm)
      exact ⟨u, Subtype.ext (Subtype.ext hu)⟩
  rw [← Nat.card_congr (Equiv.ofBijective to_fiber hbij), Nat.card_units]

/-- In a cubic extension of a finite field, the actual trace-zero support has
`(q ^ 2 - 1) / (q - 1) = q + 1` classes, where `q = Nat.card K`. -/
theorem trace_kernel_support_card [Finite K] [FiniteDimensional K L]
    (hdegree : Module.finrank K L = 3) :
    Nat.card (trace_kernel_support K L) = (Nat.card K ^ 2 - 1) / (Nat.card K - 1) ∧
      Nat.card (trace_kernel_support K L) = Nat.card K + 1 := by
  have hdim := trace_kernel_finrank K L hdegree
  have hkernel : Nat.card (Algebra.trace K L).ker = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hdim]
  rw [← Nat.card_congr (projective_equiv_trace_kernel_support K L)]
  exact ⟨by rw [Projectivization.card'' K, hkernel],
    Projectivization.card_of_finrank_two K _ hdim⟩

end MathLibrary.Combinatorics.Singer
