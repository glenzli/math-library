import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Correctors for a finite fast chain -/

namespace MathLibrary.AsymptoticModelReduction

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Stationary weights for rates `a` from state zero to state one and `b` back. -/
def twoStateWeights (a b : R) : R × R := (b / (a + b), a / (a + b))

/-- The stationary average of the two scalar drive coordinates. -/
def twoStateMean (a b f₀ f₁ : R) : R :=
  (twoStateWeights a b).1 * f₀ + (twoStateWeights a b).2 * f₁

/-- The signed jump of the corrector for the convention `Qh = f - mean`. -/
def twoStateJump (a b f₀ f₁ : R) : R := (f₀ - f₁) / (a + b)

/-- The two coordinates of the mean-zero corrector. -/
def twoStateCorrector (a b f₀ f₁ : R) : R × R :=
  (-(twoStateWeights a b).2 * twoStateJump a b f₀ f₁,
    (twoStateWeights a b).1 * twoStateJump a b f₀ f₁)

theorem two_state_stationary {a b : R} (ha : 0 < a) (hb : 0 < b) :
    0 < (twoStateWeights a b).1 ∧ 0 < (twoStateWeights a b).2 ∧
    ∀ p : R × R, (p.1 + p.2 = 1 ∧ a * p.1 = b * p.2) ↔ p = twoStateWeights a b := by
  have hs : 0 < a + b := add_pos ha hb
  have hs' : a + b ≠ 0 := hs.ne'
  refine ⟨div_pos hb hs, div_pos ha hs, ?_⟩
  intro p
  constructor
  · rintro ⟨hsum, hbalance⟩
    apply Prod.ext
    · change p.1 = b / (a + b)
      apply (eq_div_iff hs').mpr
      linear_combination hbalance + b * hsum
    · change p.2 = a / (a + b)
      apply (eq_div_iff hs').mpr
      linear_combination a * hsum - hbalance
  · rintro rfl
    unfold twoStateWeights
    constructor
    · field_simp
      ring
    · field_simp

theorem two_state_corrector_jump {a b : R} (ha : 0 < a) (hb : 0 < b) (f₀ f₁ : R) :
    (twoStateCorrector a b f₀ f₁).2 - (twoStateCorrector a b f₀ f₁).1 =
      twoStateJump a b f₀ f₁ := by
  have hs : a + b ≠ 0 := (add_pos ha hb).ne'
  unfold twoStateCorrector twoStateWeights twoStateJump
  field_simp
  ring

/-- The Poisson equation uses both generator rows and the stationary normalization. -/
def IsTwoStateCorrector (a b f₀ f₁ h₀ h₁ : R) : Prop :=
  a * (h₁ - h₀) = f₀ - twoStateMean a b f₀ f₁ ∧
  b * (h₀ - h₁) = f₁ - twoStateMean a b f₀ f₁ ∧
  (twoStateWeights a b).1 * h₀ + (twoStateWeights a b).2 * h₁ = 0

/-- Math Workspace anchor: h-5e0d2962d513cc32

The formula is the unique normalized solution of the two generator rows. -/
theorem two_state_corrector_iff {a b : R} (ha : 0 < a) (hb : 0 < b)
    (f₀ f₁ h₀ h₁ : R) :
    IsTwoStateCorrector a b f₀ f₁ h₀ h₁ ↔ (h₀, h₁) = twoStateCorrector a b f₀ f₁ := by
  have hs : a + b ≠ 0 := (add_pos ha hb).ne'
  have hrow : f₀ - twoStateMean a b f₀ f₁ = a * twoStateJump a b f₀ f₁ := by
    unfold twoStateMean twoStateJump twoStateWeights
    field_simp
    ring
  have hrow' : f₁ - twoStateMean a b f₀ f₁ = -b * twoStateJump a b f₀ f₁ := by
    unfold twoStateMean twoStateJump twoStateWeights
    field_simp
    ring
  have hweight := ((two_state_stationary ha hb).2.2 _).mpr rfl |>.1
  constructor
  · rintro ⟨h₀eq, _, hnorm⟩
    rw [hrow, mul_eq_mul_left_iff] at h₀eq
    have hjump := h₀eq.resolve_right ha.ne'
    have hconst : h₀ = -(twoStateWeights a b).2 * twoStateJump a b f₀ f₁ := by
      linear_combination hnorm - (twoStateWeights a b).2 * hjump - h₀ * hweight
    apply Prod.ext
    · exact hconst
    · change h₁ = (twoStateWeights a b).1 * twoStateJump a b f₀ f₁
      linear_combination hjump + hconst - twoStateJump a b f₀ f₁ * hweight
  · intro heq
    have h₀val := congrArg Prod.fst heq
    have h₁val := congrArg Prod.snd heq
    have hjump : h₁ - h₀ = twoStateJump a b f₀ f₁ := by
      change h₀ = _ at h₀val
      change h₁ = _ at h₁val
      rw [h₀val, h₁val]
      exact two_state_corrector_jump ha hb f₀ f₁
    have hnorm : (twoStateWeights a b).1 * h₀ + (twoStateWeights a b).2 * h₁ = 0 := by
      change h₀ = _ at h₀val
      change h₁ = _ at h₁val
      rw [h₀val, h₁val]
      unfold twoStateCorrector
      ring
    refine ⟨by rw [hjump, hrow], ?_, hnorm⟩
    rw [hrow']
    linear_combination -b * hjump

/-- Math Workspace anchor: h-1bca10816341137c

The coordinate formulas apply to all vector drives and give a unique pair
of mean-zero corrector vectors. -/
theorem two_state_vector_corrector {ι : Type*} {a b : R} (ha : 0 < a) (hb : 0 < b)
    (f₀ f₁ : ι → R) :
    ∃! h : (ι → R) × (ι → R),
      (∀ k, IsTwoStateCorrector a b (f₀ k) (f₁ k) (h.1 k) (h.2 k)) ∧
      ∀ k, h.2 k - h.1 k = twoStateJump a b (f₀ k) (f₁ k) := by
  let p (k : ι) := twoStateCorrector a b (f₀ k) (f₁ k)
  refine ⟨(fun k => (p k).1, fun k => (p k).2), ⟨?_, ?_⟩, ?_⟩
  · intro k
    exact (two_state_corrector_iff ha hb (f₀ k) (f₁ k) _ _).mpr rfl
  · exact fun k => two_state_corrector_jump ha hb (f₀ k) (f₁ k)
  · intro h hh
    have hp (k : ι) := (two_state_corrector_iff ha hb (f₀ k) (f₁ k) _ _).mp (hh.1 k)
    exact Prod.ext (funext fun k => congrArg Prod.fst (hp k))
      (funext fun k => congrArg Prod.snd (hp k))

end MathLibrary.AsymptoticModelReduction
