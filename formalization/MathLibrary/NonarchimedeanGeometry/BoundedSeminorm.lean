import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Linarith

/-!
# Bounded multiplicative seminorms

The pointwise topology and the norm bounds for the spectrum of a normed algebra.
The contractivity proof does not require completeness.
-/

namespace MathLibrary.NonarchimedeanGeometry

universe u v

variable {K : Type u} {A : Type v}

/-- A valued point, with the real-valued nonarchimedean seminorm and boundedness
that define the Berkovich spectrum in the textbook. -/
structure BerkovichPoint (K : Type u) (A : Type v) [NormedField K] [SeminormedCommRing A]
    [Algebra K A] where
  seminorm : MulRingSeminorm A
  isNonarchimedean : IsNonarchimedean (seminorm : A → ℝ)
  extends_norm : ∀ c : K, seminorm (algebraMap K A c) = ‖c‖
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ f : A, seminorm f ≤ C * ‖f‖

namespace BerkovichPoint

variable [NormedField K] [SeminormedCommRing A] [Algebra K A]

instance : CoeFun (BerkovichPoint K A) (fun _ => A → ℝ) :=
  ⟨fun x f => x.seminorm f⟩

/-- The topology induced by the family of all evaluation coordinates. -/
instance : TopologicalSpace (BerkovichPoint K A) :=
  TopologicalSpace.induced (fun (x : BerkovichPoint K A) (f : A) => x f) inferInstance

theorem continuous_apply (f : A) : Continuous (fun x : BerkovichPoint K A => x f) :=
  (_root_.continuous_apply f).comp continuous_induced_dom

variable [NormOneClass A]

/-- Math Workspace anchor: h-0062ddaf67cae575 — a bounded spectral point is contractive. -/
theorem apply_le_norm (x : BerkovichPoint K A) (f : A) : x f ≤ ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := x.bounded
  change x.seminorm f ≤ ‖f‖
  by_cases hzero : ‖f‖ = 0
  · simpa [hzero] using hbound f
  have hf : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  by_contra h
  have hf' : ‖f‖ < x.seminorm f := lt_of_not_ge h
  have hratio : 1 < x.seminorm f / ‖f‖ := (lt_div_iff₀ hf).2 (by simpa using hf')
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hratio
  have hpow : x.seminorm f ^ n ≤ C * ‖f‖ ^ n := calc
    x.seminorm f ^ n = x.seminorm (f ^ n) := (map_pow x.seminorm f n).symm
    _ ≤ C * ‖f ^ n‖ := hbound _
    _ ≤ C * ‖f‖ ^ n := mul_le_mul_of_nonneg_left (norm_pow_le _ _) hC.le
  rw [div_pow] at hn
  exact (not_lt_of_ge hpow) ((lt_div_iff₀ (pow_pos hf n)).1 hn)

/-- Math Workspace anchor: h-0062ddaf67cae575 — the adjacent real difference estimate. -/
theorem abs_sub_apply_le_norm_sub (x : BerkovichPoint K A) (f g : A) :
    |x f - x g| ≤ ‖f - g‖ := by
  change |x.seminorm f - x.seminorm g| ≤ ‖f - g‖
  have h1 : x.seminorm f ≤ x.seminorm (f - g) + x.seminorm g := by
    simpa only [sub_add_cancel] using map_add_le_add x.seminorm (f - g) g
  have h2 : x.seminorm g ≤ x.seminorm (f - g) + x.seminorm f := by
    have bound := map_add_le_add x.seminorm (g - f) f
    rw [sub_add_cancel, ← neg_sub f g, map_neg_eq_map] at bound
    exact bound
  have hbound := x.apply_le_norm (f - g)
  change x.seminorm (f - g) ≤ ‖f - g‖ at hbound
  apply abs_le.mpr
  constructor <;> linarith

end BerkovichPoint

end MathLibrary.NonarchimedeanGeometry

