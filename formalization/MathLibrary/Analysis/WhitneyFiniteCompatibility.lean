import MathLibrary.Analysis.WhitneyExtension
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Separation.Basic

/-!
# Finite Whitney data

The minimum spacing is attained by a pair of distinct data points. It
forces the small-scale remainder to vanish and controls the global
remainder modulus even when the data ordinates remain far apart.
-/

namespace MathLibrary.Analysis.Whitney

open Set Filter
open scoped ENNReal Topology

noncomputable section

/-- Supremum of the absolute values of the data on the finite set. -/
def whitneyDataSupNorm (E : Set ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun x => |f x|) '' E)

/-- The supremum of the remainder modulus over all positive scales. -/
def whitneyAllScalesSupremum (E : Set ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  sSup (whitneyRemainderModulus E f g '' Ioi 0)

variable {E : Set ℝ} {f g : ℝ → ℝ} {d δ x y : ℝ}

/-- A nontrivial finite set has a positive, attained minimum distance
between distinct points. -/
theorem exists_finite_min_spacing (hE : E.Finite) (hN : E.Nontrivial) :
    ∃ d : ℝ, 0 < d ∧
      (∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ |y - x| = d) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x| := by
  let P : Set (ℝ × ℝ) := {p | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2}
  have hP : P.Finite := (hE.prod hE).subset (fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := hN
  obtain ⟨⟨u, v⟩, hp, hMin⟩ := Set.exists_min_image P (fun p => |p.2 - p.1|) hP
    ⟨(x, y), ⟨hx, hy, hxy⟩⟩
  exact ⟨|v - u|, abs_pos.mpr (sub_ne_zero.mpr hp.2.2.symm),
    ⟨u, hp.1, v, hp.2.1, hp.2.2, rfl⟩,
    fun x hx y hy hxy => hMin (x, y) ⟨hx, hy, hxy⟩⟩

/-- Below the spacing no distinct pair contributes to the actual modulus. -/
theorem whitney_modulus_eq_zero_below_spacing
    (hSep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x|) (hδ : δ < d) :
    whitneyRemainderModulus E f g δ = 0 := by
  refine whitney_modulus_eq_zero_of_no_pairs fun x hx y hy hxy => ?_
  exact hδ.trans_le (hSep x hx y hy (sub_ne_zero.mp (abs_pos.mp hxy)).symm)

theorem tendsto_whitneyRemainderModulus_of_finite (hE : E.Finite) (hN : E.Nontrivial) :
    Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd, _, hSep⟩ := exists_finite_min_spacing hE hN
  refine tendsto_whitneyRemainderModulus_iff.mpr fun _ _ => ⟨d / 2, half_pos hd, ?_⟩
  intro x hx y hy hxy hSmall
  have hDist := hSep x hx y hy (sub_ne_zero.mp (abs_pos.mp hxy)).symm
  exact ((half_lt_self hd).not_ge (hDist.trans hSmall)).elim

theorem abs_le_whitneyDataSupNorm_of_finite (hE : E.Finite) (hx : x ∈ E) :
    |f x| ≤ whitneyDataSupNorm E f :=
  le_csSup (hE.image (fun x => |f x|)).bddAbove (mem_image_of_mem _ hx)

private theorem whitneyDataSupNorm_nonneg (hE : E.Finite) (hN : E.Nonempty) :
    0 ≤ whitneyDataSupNorm E f := by
  obtain ⟨x, hx⟩ := hN
  exact (abs_nonneg (f x)).trans (abs_le_whitneyDataSupNorm_of_finite hE hx)

/-- The sharp data-dependent bound for each eligible divided remainder. -/
theorem whitneyRemainderQuotient_le_of_finite_spacing (hE : E.Finite) (hd : 0 < d)
    (hx : x ∈ E) (hy : y ∈ E) (hxy : d ≤ |y - x|) :
    whitneyRemainderQuotient f g x y ≤ 2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g := by
  let F := whitneyDataSupNorm E f
  let G := whitneyDataSupNorm E g
  have hPos := hd.trans_le hxy
  have hF : 0 ≤ F := whitneyDataSupNorm_nonneg hE ⟨x, hx⟩
  have hDelta : |f y - f x| ≤ 2 * F := by
    have hxF : |f x| ≤ F := abs_le_whitneyDataSupNorm_of_finite hE hx
    have hyF : |f y| ≤ F := abs_le_whitneyDataSupNorm_of_finite hE hy
    calc
      _ ≤ |f y| + |f x| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f y) (-f x)
      _ ≤ _ := by linarith
  have hNum : |f y - f x - g x * (y - x)| ≤ 2 * F + |y - x| * G := by
    calc
      _ ≤ |f y - f x| + |g x * (y - x)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f y - f x) (-(g x * (y - x)))
      _ ≤ _ := by
        rw [abs_mul (g x), mul_comm |g x|]
        exact add_le_add hDelta
          (mul_le_mul_of_nonneg_left (abs_le_whitneyDataSupNorm_of_finite hE hx) hPos.le)
  calc
    _ ≤ (2 * F + |y - x| * G) / |y - x| := div_le_div_of_nonneg_right hNum hPos.le
    _ = 2 * F / |y - x| + G := by field_simp [hPos.ne']
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (show 0 ≤ 2 * F by positivity) hd hxy) le_rfl

theorem whitneyRemainderModulus_le_of_finite_spacing (hE : E.Finite) (hN : E.Nonempty) (hd : 0 < d)
    (hSep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x|) :
    whitneyRemainderModulus E f g δ ≤
      ENNReal.ofReal (2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g) := by
  have hF : 0 ≤ whitneyDataSupNorm E f := whitneyDataSupNorm_nonneg hE hN
  have hG : 0 ≤ whitneyDataSupNorm E g := whitneyDataSupNorm_nonneg hE hN
  refine (whitney_modulus_le_ofReal_iff (by positivity)).mpr fun x hx y hy hxy _ => ?_
  exact whitneyRemainderQuotient_le_of_finite_spacing hE hd hx hy
    (hSep x hx y hy (sub_ne_zero.mp (abs_pos.mp hxy)).symm)

/-- Both the extended supremum and its finite real value have the same global bound. -/
theorem whitneyAllScalesSupremum_le_of_finite_spacing (hE : E.Finite) (hN : E.Nonempty) (hd : 0 < d)
    (hSep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x|) :
    whitneyAllScalesSupremum E f g ≤
        ENNReal.ofReal (2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g) ∧
      (whitneyAllScalesSupremum E f g).toReal ≤
        2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g := by
  have hF : 0 ≤ whitneyDataSupNorm E f := whitneyDataSupNorm_nonneg hE hN
  have hG : 0 ≤ whitneyDataSupNorm E g := whitneyDataSupNorm_nonneg hE hN
  have hB : whitneyAllScalesSupremum E f g ≤
      ENNReal.ofReal (2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g) := by
    refine sSup_le ?_
    rintro _ ⟨δ, _, rfl⟩
    exact whitneyRemainderModulus_le_of_finite_spacing hE hN hd hSep
  exact ⟨hB, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq
    (ENNReal.toReal_ofReal (by positivity))⟩

/-- Arbitrary finite data meet the Whitney condition and hence have a
global C¹ extension, with the stated whole-scale remainder bound. -/
theorem finite_whitney_extension_and_bound (hE : E.Finite) (hN : E.Nontrivial) (f g : ℝ → ℝ) :
    ∃ d : ℝ, 0 < d ∧
      (∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ |y - x| = d) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x|) ∧
      (∀ δ < d, whitneyRemainderModulus E f g δ = 0) ∧
      (whitneyAllScalesSupremum E f g).toReal ≤ 2 * whitneyDataSupNorm E f / d + whitneyDataSupNorm E g ∧
      ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ EqOn F f E ∧ EqOn (deriv F) g E := by
  obtain ⟨d, hd, hAt, hSep⟩ := exists_finite_min_spacing hE hN
  refine ⟨d, hd, hAt, hSep, fun _ hδ => whitney_modulus_eq_zero_below_spacing hSep hδ,
    (whitneyAllScalesSupremum_le_of_finite_spacing hE hN.nonempty hd hSep).2, ?_⟩
  exact exists_c1_extension_of_whitney_compatibility hE.isCompact hN.nonempty f g
    (hE.continuousOn f) (hE.continuousOn g) (tendsto_whitneyRemainderModulus_of_finite hE hN)

private theorem whitneyDataSupNorm_eq_const_of_abs_eq {c : ℝ}
    (hN : E.Nonempty) (h : ∀ x ∈ E, |f x| = c) : whitneyDataSupNorm E f = c := by
  have hImage : (fun x => |f x|) '' E = {c} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h x hx
    · intro hy
      obtain ⟨x, hx⟩ := hN
      exact ⟨x, hx, (h x hx).trans hy.symm⟩
  rw [whitneyDataSupNorm, hImage, csSup_singleton]

/-- Two points with opposite data values and zero slopes attain the
(2/d) bound at every scale containing the pair. -/
theorem whitney_two_point_spacing_sharp (hd : 0 < d) :
    let E : Set ℝ := {0, d}
    let f : ℝ → ℝ := fun x => if x = 0 then -1 else 1
    let g : ℝ → ℝ := fun _ => 0
    whitneyDataSupNorm E f = 1 ∧ whitneyDataSupNorm E g = 0 ∧
      (∀ δ ≥ d, whitneyRemainderModulus E f g δ = ENNReal.ofReal (2 / d)) ∧
      (whitneyAllScalesSupremum E f g).toReal = 2 / d := by
  dsimp only
  let E : Set ℝ := {0, d}
  let f : ℝ → ℝ := fun x => if x = 0 then -1 else 1
  let g : ℝ → ℝ := fun _ => 0
  change whitneyDataSupNorm E f = 1 ∧ whitneyDataSupNorm E g = 0 ∧
      (∀ δ ≥ d, whitneyRemainderModulus E f g δ = ENNReal.ofReal (2 / d)) ∧
      (whitneyAllScalesSupremum E f g).toReal = 2 / d
  have hE : E.Finite := (finite_singleton d).insert 0
  have h₀ : 0 ∈ E := by simp [E]
  have hD : d ∈ E := by simp [E]
  have hN : E.Nonempty := ⟨0, h₀⟩
  have hSep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |y - x| := by
    intro x hx y hy hxy
    simp only [E, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · simp [abs_of_pos hd]
    · simp [abs_of_pos hd]
    · exact (hxy rfl).elim
  have hF : whitneyDataSupNorm E f = 1 := by
    apply whitneyDataSupNorm_eq_const_of_abs_eq hN
    intro x _
    dsimp only [f]
    split_ifs <;> norm_num
  have hG : whitneyDataSupNorm E g = 0 :=
    whitneyDataSupNorm_eq_const_of_abs_eq hN (fun _ _ => abs_zero)
  have hRatio : whitneyRemainderQuotient f g 0 d = 2 / d := by
    norm_num [whitneyRemainderQuotient, f, g, hd.ne', abs_of_pos hd]
  have hPos : 0 < |d - (0 : ℝ)| := by simpa [abs_of_pos hd] using hd
  have hAt (δ : ℝ) (hδ : d ≤ δ) :
      ENNReal.ofReal (2 / d) ≤ whitneyRemainderModulus E f g δ := by
    have h := whitney_remainder_le_modulus (f := f) (g := g) h₀ hD hPos
      (by simpa [abs_of_pos hd] using hδ)
    rwa [hRatio] at h
  refine ⟨hF, hG, ?_, ?_⟩
  · intro δ hδ
    refine le_antisymm ?_ (hAt δ hδ)
    simpa only [hF, hG, mul_one, add_zero] using
      whitneyRemainderModulus_le_of_finite_spacing (f := f) (g := g) (δ := δ) hE hN hd hSep
  · have hSup : whitneyAllScalesSupremum E f g = ENNReal.ofReal (2 / d) := by
      refine le_antisymm ?_ ((hAt d le_rfl).trans (le_sSup (mem_image_of_mem _ hd)))
      simpa only [hF, hG, mul_one, add_zero] using
        (whitneyAllScalesSupremum_le_of_finite_spacing (f := f) (g := g) hE hN hd hSep).1
    rw [hSup, ENNReal.toReal_ofReal (by positivity)]

end

end MathLibrary.Analysis.Whitney
