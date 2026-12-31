import MathLibrary.AffineProjectiveGeometry.AffineCombinationFibers
import MathLibrary.AffineProjectiveGeometry.ProjectiveAffineChart

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveExtensions

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveLineEquations ProjectiveAffineChart

noncomputable section

/-- Substituting `z = 1` gives the equation for the affine part of a projective line. -/
theorem chartPoint_on_equationLine_iff {a : Space3} (ha : a ≠ 0) (q : Plane) :
    OnLine (chartPoint q.1 q.2) (equationLine a ha) ↔ a.1 * q.1 + a.2.1 * q.2 + a.2.2 = 0 := by
  rw [chartPoint, on_equationLine_iff]
  simp [chartVector]

/-- A projective equation gives the line at infinity exactly when both affine coefficients vanish. -/
theorem equationLine_ne_infinity_iff {a : Space3} (ha : a ≠ 0) :
    equationLine a ha ≠ infinityLine ↔ (a.1, a.2.1) ≠ (0 : Plane) := by
  unfold infinityLine
  rw [ne_eq, equationLine_eq_iff ha]
  constructor
  · intro hn h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hz : a.2.2 ≠ 0 := by
      intro hz
      exact ha (Prod.ext h₁ (Prod.ext h₂ hz))
    refine hn ⟨a.2.2, hz, ?_⟩
    apply Prod.ext
    · simpa [smul_eq_mul] using h₁
    · apply Prod.ext
      · simpa [smul_eq_mul] using h₂
      · simp [smul_eq_mul]
  · rintro h ⟨k, _, rfl⟩
    apply h
    ext <;> simp [smul_eq_mul]

/-- The solutions of a nonzero homogeneous equation in two variables form the stated direction. -/
theorem mem_rotatedSpan_iff {a b : ℝ} (hab : (a, b) ≠ (0 : Plane)) (w : Plane) :
    w ∈ ℝ ∙ ((-b, a) : Plane) ↔ a * w.1 + b * w.2 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    change a * (k * (-b)) + b * (k * a) = 0
    ring
  · intro hw
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := fun h => hab (Prod.ext rfl h)
      have hw₂ : w.2 = 0 := (mul_eq_zero.mp (by simpa using hw)).resolve_left hb
      refine ⟨-w.1 / b, Prod.ext ?_ ?_⟩
      · change (-w.1 / b) * (-b) = w.1
        field_simp
      · simp [smul_eq_mul, hw₂]
    · refine ⟨w.2 / a, Prod.ext ?_ ?_⟩
      · change (w.2 / a) * (-b) = w.1
        rw [div_mul_eq_mul_div, div_eq_iff ha]
        linarith
      · change (w.2 / a) * a = w.2
        exact div_mul_cancel₀ _ ha

private theorem trace_eq_line_at_base {a : Space3} (ha : a ≠ 0)
    (hab : (a.1, a.2.1) ≠ (0 : Plane)) {p : Plane}
    (hp : a.1 * p.1 + a.2.1 * p.2 + a.2.2 = 0) (q : Plane) :
    OnLine (chartPoint q.1 q.2) (equationLine a ha) ↔
      q ∈ AffineSubspace.mk' p (ℝ ∙ ((-a.2.1, a.1) : Plane)) := by
  rw [chartPoint_on_equationLine_iff ha, AffineSubspace.mem_mk', vsub_eq_sub, mem_rotatedSpan_iff hab]
  change a.1 * q.1 + a.2.1 * q.2 + a.2.2 = 0 ↔
    a.1 * (q.1 - p.1) + a.2.1 * (q.2 - p.2) = 0
  constructor <;> intro h <;> linarith only [hp, h]

/-- Every projective line other than the line at infinity has the stated affine trace and direction. -/
theorem equationLine_trace {a : Space3} (ha : a ≠ 0) (hL : equationLine a ha ≠ infinityLine) :
    ∃ p : Plane, ∀ q : Plane, OnLine (chartPoint q.1 q.2) (equationLine a ha) ↔
      q ∈ AffineSubspace.mk' p (ℝ ∙ ((-a.2.1, a.1) : Plane)) := by
  have hab := (equationLine_ne_infinity_iff ha).mp hL
  have he : ∃ p : Plane, a.1 * p.1 + a.2.1 * p.2 + a.2.2 = 0 := by
    by_cases hx : a.1 = 0
    · have hy : a.2.1 ≠ 0 := fun h => hab (Prod.ext hx h)
      refine ⟨(0, -a.2.2 / a.2.1), ?_⟩
      change a.1 * 0 + a.2.1 * (-a.2.2 / a.2.1) + a.2.2 = 0
      field_simp
      ring
    · refine ⟨(-a.2.2 / a.1, 0), ?_⟩
      change a.1 * (-a.2.2 / a.1) + a.2.1 * 0 + a.2.2 = 0
      field_simp
      ring
  exact he.imp fun p hp => trace_eq_line_at_base ha hab hp

private def extensionCoefficients (p d : Plane) : Space3 :=
  (d.2, -d.1, -d.2 * p.1 + d.1 * p.2)

private theorem extension_coefficients_affine_ne_zero (p : Plane) {d : Plane} (hd : d ≠ 0) :
    ((extensionCoefficients p d).1, (extensionCoefficients p d).2.1) ≠ (0 : Plane) := by
  intro h
  apply hd
  apply Prod.ext
  · have h₁ := congrArg Prod.snd h
    change -d.1 = 0 at h₁
    exact neg_eq_zero.mp h₁
  · exact congrArg Prod.fst h

private theorem extension_coefficients_ne_zero (p : Plane) {d : Plane} (hd : d ≠ 0) :
    extensionCoefficients p d ≠ 0 := fun h =>
  extension_coefficients_affine_ne_zero p hd (congrArg (fun w : Space3 => (w.1, w.2.1)) h)

/-- The projective extension of the affine line through `p` of direction `d`. -/
def extensionThrough (p : Plane) {d : Plane} (hd : d ≠ 0) : Line :=
  equationLine (extensionCoefficients p d) (extension_coefficients_ne_zero p hd)

/-- The extension is given by homogenizing the coordinate equation. -/
theorem extensionThrough_equation (p : Plane) {d : Plane} (hd : d ≠ 0) {w : Space3} (hw : w ≠ 0) :
    OnLine (Projectivization.mk ℝ w hw) (extensionThrough p hd) ↔
      d.2 * w.1 - d.1 * w.2.1 + (-d.2 * p.1 + d.1 * p.2) * w.2.2 = 0 := by
  rw [extensionThrough, on_equationLine_iff]
  simp [extensionCoefficients, sub_eq_add_neg, neg_mul]

/-- The affine points of the extension are exactly the original line. -/
theorem extensionThrough_trace (p : Plane) {d : Plane} (hd : d ≠ 0) (q : Plane) :
    OnLine (chartPoint q.1 q.2) (extensionThrough p hd) ↔ q ∈ AffineSubspace.mk' p (ℝ ∙ d) := by
  have hp : (extensionCoefficients p d).1 * p.1 + (extensionCoefficients p d).2.1 * p.2 +
      (extensionCoefficients p d).2.2 = 0 := by
    change d.2 * p.1 + (-d.1) * p.2 + (-d.2 * p.1 + d.1 * p.2) = 0
    ring
  have h := trace_eq_line_at_base (extension_coefficients_ne_zero p hd)
    (extension_coefficients_affine_ne_zero p hd) hp q
  simpa [extensionThrough, extensionCoefficients, Prod.eta] using h

/-- The projective extension contains an affine point, so it is distinct from the line at infinity. -/
theorem extensionThrough_ne_infinity (p : Plane) {d : Plane} (hd : d ≠ 0) :
    extensionThrough p hd ≠ infinityLine :=
  (equationLine_ne_infinity_iff (extension_coefficients_ne_zero p hd)).mpr
    (extension_coefficients_affine_ne_zero p hd)

private theorem extensionThrough_unique (p : Plane) {d : Plane} (hd : d ≠ 0) (L : Line)
    (hL : ∀ q ∈ AffineSubspace.mk' p (ℝ ∙ d), OnLine (chartPoint q.1 q.2) L) :
    L = extensionThrough p hd := by
  have hne : chartPoint p.1 p.2 ≠ chartPoint (d + p).1 (d + p).2 := by
    intro h
    obtain ⟨h₁, h₂⟩ := chartPoint_eq_iff.mp h
    have hp : p = d + p := Prod.ext h₁ h₂
    exact hd (add_right_cancel (hp.symm.trans (zero_add p).symm))
  have hbase : p ∈ AffineSubspace.mk' p (ℝ ∙ d) := AffineSubspace.self_mem_mk' _ _
  have hnext : d + p ∈ AffineSubspace.mk' p (ℝ ∙ d) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right]
    exact Submodule.mem_span_singleton_self _
  exact (unique_join hne).unique ⟨hL p hbase, hL (d + p) hnext⟩
    ⟨(extensionThrough_trace p hd p).mpr hbase, (extensionThrough_trace p hd (d + p)).mpr hnext⟩

/-- A nonempty affine subspace of direction dimension one has a base point and nonzero direction vector. -/
theorem exists_base_direction {A : AffineSubspace ℝ Plane} (hA : (A : Set Plane).Nonempty)
    (hDim : Module.finrank ℝ A.direction = 1) :
    ∃ (p d : Plane), d ≠ 0 ∧ A = AffineSubspace.mk' p (ℝ ∙ d) := by
  have hAtom := Submodule.isAtom_iff_finrank_eq_one.mpr hDim
  obtain ⟨d, hd, hn⟩ := A.direction.ne_bot_iff.mp hAtom.ne_bot
  have hspan : (ℝ ∙ d) = A.direction := by
    apply Submodule.eq_of_le_of_finrank_le
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hn, hDim]
  obtain ⟨p, hp⟩ := hA
  exact ⟨p, d, hn, by rw [hspan, AffineSubspace.mk'_eq hp]⟩

/-- Math Workspace anchor: h-5fd3c024b79fbe77. Every affine line has one extension with the same affine trace. -/
theorem exists_unique_extension {A : AffineSubspace ℝ Plane} (hA : (A : Set Plane).Nonempty)
    (hDim : Module.finrank ℝ A.direction = 1) :
    ∃! L, ∀ q : Plane, OnLine (chartPoint q.1 q.2) L ↔ q ∈ A := by
  obtain ⟨p, d, hd, rfl⟩ := exists_base_direction hA hDim
  exact ⟨extensionThrough p hd, extensionThrough_trace p hd,
    fun L hL => extensionThrough_unique p hd L (fun q hq => (hL q).mpr hq)⟩

/-- Every affine line is contained in exactly one projective line. -/
theorem exists_unique_extension_of_contains {A : AffineSubspace ℝ Plane} (hA : (A : Set Plane).Nonempty)
    (hDim : Module.finrank ℝ A.direction = 1) :
    ∃! L, ∀ q ∈ A, OnLine (chartPoint q.1 q.2) L := by
  obtain ⟨p, d, hd, rfl⟩ := exists_base_direction hA hDim
  exact ⟨extensionThrough p hd, fun q hq => (extensionThrough_trace p hd q).mpr hq,
    extensionThrough_unique p hd⟩

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveExtensions
