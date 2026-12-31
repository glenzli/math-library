import MathLibrary.AffineProjectiveGeometry.ProjectiveExtensions

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveLineEquations ProjectiveAffineChart ProjectiveExtensions

noncomputable section

private theorem directionRep_ne_zero {d : Plane} (hd : d ≠ 0) : ((d.1, d.2, 0) : Space3) ≠ 0 := by
  intro h
  exact hd (Prod.ext (congrArg (fun w : Space3 => w.1) h) (congrArg (fun w : Space3 => w.2.1) h))

/-- The projective point at infinity represented by a nonzero affine direction. -/
def directionPoint {d : Plane} (hd : d ≠ 0) : Point :=
  Projectivization.mk ℝ (d.1, d.2, 0) (directionRep_ne_zero hd)

/-- Every direction point is on the line at infinity. -/
theorem directionPoint_on_infinityLine {d : Plane} (hd : d ≠ 0) : OnLine (directionPoint hd) infinityLine :=
  (mk_on_infinityLine_iff (directionRep_ne_zero hd)).mpr rfl

/-- Two directions give the same point at infinity exactly when their direction subspaces agree. -/
theorem directionPoint_eq_iff {d e : Plane} (hd : d ≠ 0) (he : e ≠ 0) :
    directionPoint hd = directionPoint he ↔ (ℝ ∙ d) = (ℝ ∙ e) := by
  unfold directionPoint
  rw [Projectivization.mk_eq_mk_iff, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    have heq : k • e = d := Prod.ext (congrArg (fun w : Space3 => w.1) hk)
      (congrArg (fun w : Space3 => w.2.1) hk)
    exact ⟨k⁻¹, by rw [← heq, inv_smul_smul]⟩
  · rintro ⟨k, hk⟩
    have heq : k⁻¹ • e = d := by rw [← hk, inv_smul_smul]
    refine ⟨k⁻¹, Prod.ext (congrArg (fun w : Plane => w.1) heq) ?_⟩
    exact Prod.ext (congrArg (fun w : Plane => w.2) heq) (by simp)

private theorem rotated_ne_zero {a b : ℝ} (hab : ((a, b) : Plane) ≠ 0) : ((-b, a) : Plane) ≠ 0 := by
  intro h
  have hb := congrArg Prod.fst h
  change -b = 0 at hb
  exact hab (Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp hb))

/-- The actual meet of two distinct lines is incident with both. -/
theorem meet_on_both {L M : Line} (hLM : L ≠ M) : OnLine (meet L M hLM) L ∧ OnLine (meet L M hLM) M := by
  simp only [OnLine, meet_submodule]
  exact ⟨inf_le_left, inf_le_right⟩

/-- A line with coefficients `(a,b,c)` meets the line at infinity at `[-b:a:0]`. -/
theorem equationLine_meet_infinity {a : Space3} (ha : a ≠ 0) (hL : equationLine a ha ≠ infinityLine) :
    meet (equationLine a ha) infinityLine hL =
      directionPoint (rotated_ne_zero ((equationLine_ne_infinity_iff ha).mp hL)) := by
  apply (unique_meet hL).unique (meet_on_both hL)
  refine ⟨?_, directionPoint_on_infinityLine _⟩
  rw [directionPoint, on_equationLine_iff]
  simp only [normalForm_apply, mul_zero, add_zero]
  ring

/-- The point at infinity of an affine line is represented by its direction. -/
theorem directionPoint_on_extensionThrough (p : Plane) {d : Plane} (hd : d ≠ 0) :
    OnLine (directionPoint hd) (extensionThrough p hd) := by
  rw [directionPoint, extensionThrough_equation]
  simp only [mul_zero, add_zero]
  ring

/-- Distinct affine lines have distinct projective extensions. -/
theorem extensionThrough_ne_of_affine_ne {p q d e : Plane} (hd : d ≠ 0) (he : e ≠ 0)
    (h : AffineSubspace.mk' p (ℝ ∙ d) ≠ AffineSubspace.mk' q (ℝ ∙ e)) :
    extensionThrough p hd ≠ extensionThrough q he := by
  intro heq
  apply h
  ext v
  rw [← extensionThrough_trace p hd v, ← extensionThrough_trace q he v, heq]

/-- Math Workspace anchor: h-79b94a2eb94dbdb1. Distinct extensions meet at infinity exactly for equal directions. -/
theorem extensions_meet_at_infinity_iff {p q d e : Plane} (hd : d ≠ 0) (he : e ≠ 0)
    (hL : extensionThrough p hd ≠ extensionThrough q he) :
    OnLine (meet (extensionThrough p hd) (extensionThrough q he) hL) infinityLine ↔
      (ℝ ∙ d) = (ℝ ∙ e) := by
  have hmeet := meet_on_both hL
  constructor
  · intro h
    have hd_eq := (unique_meet (extensionThrough_ne_infinity p hd)).unique
      ⟨hmeet.1, h⟩ ⟨directionPoint_on_extensionThrough p hd, directionPoint_on_infinityLine hd⟩
    have he_eq := (unique_meet (extensionThrough_ne_infinity q he)).unique
      ⟨hmeet.2, h⟩ ⟨directionPoint_on_extensionThrough q he, directionPoint_on_infinityLine he⟩
    exact (directionPoint_eq_iff hd he).mp (hd_eq.symm.trans he_eq)
  · intro h
    have hde := (directionPoint_eq_iff hd he).mpr h
    have hr := (unique_meet hL).unique hmeet
      ⟨directionPoint_on_extensionThrough p hd, hde ▸ directionPoint_on_extensionThrough q he⟩
    rw [hr]
    exact directionPoint_on_infinityLine hd

/-- For different directions the meet corresponds to the unique common affine point. -/
theorem extensions_meet_affine {p q d e : Plane} (hd : d ≠ 0) (he : e ≠ 0)
    (hL : extensionThrough p hd ≠ extensionThrough q he) (hdir : (ℝ ∙ d) ≠ (ℝ ∙ e)) :
    ∃ x : Plane,
      (∀ y : Plane, y ∈ AffineSubspace.mk' p (ℝ ∙ d) ∧ y ∈ AffineSubspace.mk' q (ℝ ∙ e) ↔ y = x) ∧
      chartPoint x.1 x.2 = meet (extensionThrough p hd) (extensionThrough q he) hL := by
  let r := meet (extensionThrough p hd) (extensionThrough q he) hL
  have hr : r ∈ affineChart := by
    by_contra h
    exact hdir ((extensions_meet_at_infinity_iff hd he hL).mp ((on_infinityLine_iff r).mpr h))
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, ?_, hx⟩
  intro y
  rw [← extensionThrough_trace p hd y, ← extensionThrough_trace q he y]
  constructor
  · intro hy
    have hxy := (unique_meet hL).unique hy (meet_on_both hL)
    obtain ⟨h₁, h₂⟩ := chartPoint_eq_iff.mp (hxy.trans hx.symm)
    exact Prod.ext h₁ h₂
  · rintro rfl
    change chartPoint y.1 y.2 = r at hx
    rw [hx]
    exact meet_on_both hL

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity
