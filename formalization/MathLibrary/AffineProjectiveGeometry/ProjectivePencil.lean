import MathLibrary.AffineProjectiveGeometry.ProjectiveInfinity

namespace MathLibrary.AffineProjectiveGeometry.ProjectivePencil

open AffineLinesAndPlanes (Space3)
open AffineCombinationFibers (Plane)
open ProjectiveIncidence ProjectiveLineEquations ProjectiveAffineChart ProjectiveExtensions ProjectiveInfinity

noncomputable section

private def pencilCoefficients (d : Plane) (scale c : ℝ) : Space3 := (scale * (-d.2), scale * d.1, c)

private theorem pencilCoefficients_injective {d : Plane} (hd : d ≠ 0) :
    Function.Injective (fun p : Plane => pencilCoefficients d p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · by_cases hx : d.1 = 0
    · have hy : d.2 ≠ 0 := fun hy => hd (Prod.ext hx hy)
      have he := congrArg (fun w : Space3 => w.1) h
      exact mul_right_cancel₀ (neg_ne_zero.mpr hy) he
    · have he := congrArg (fun w : Space3 => w.2.1) h
      exact mul_right_cancel₀ hx he
  · exact congrArg (fun w : Space3 => w.2.2) h

private theorem pencilCoefficients_smul (d : Plane) (k scale c : ℝ) :
    pencilCoefficients d (k * scale) (k * c) = k • pencilCoefficients d scale c := by
  ext <;> simp [pencilCoefficients, smul_eq_mul, mul_assoc]

private theorem pencilCoefficients_ne_zero {d : Plane} (hd : d ≠ 0) {scale c : ℝ} (h : (scale, c) ≠ (0 : Plane)) :
    pencilCoefficients d scale c ≠ 0 := by
  intro he
  apply h
  apply pencilCoefficients_injective hd
  simpa [pencilCoefficients] using he

/-- The equation `scale(-d₂x+d₁y)+cz=0` for a nonzero parameter pair. -/
def pencilLine {d : Plane} (hd : d ≠ 0) (scale c : ℝ) (h : (scale, c) ≠ (0 : Plane)) : Line :=
  equationLine (pencilCoefficients d scale c) (pencilCoefficients_ne_zero hd h)

/-- Math Workspace anchor: h-c4c5fd743fea0f5c. The pencil consists of the lines through the given point at infinity. -/
theorem on_directionPoint_iff {d : Plane} (hd : d ≠ 0) (L : Line) :
    OnLine (directionPoint hd) L ↔ ∃ (scale c : ℝ) (h : (scale, c) ≠ (0 : Plane)), pencilLine hd scale c h = L := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := exists_equationLine L
    rw [directionPoint, on_equationLine_iff] at h
    have hw : (a.1, a.2.1) ∈ ℝ ∙ ((-d.2, d.1) : Plane) := (mem_rotatedSpan_iff hd _).mpr (by
      simp only [normalForm_apply, mul_zero, add_zero] at h
      linarith only [h])
    obtain ⟨scale, hScale⟩ := Submodule.mem_span_singleton.mp hw
    have heq : pencilCoefficients d scale a.2.2 = a :=
      Prod.ext (congrArg (fun v : Plane => v.1) hScale)
        (Prod.ext (congrArg (fun v : Plane => v.2) hScale) rfl)
    have hpair : (scale, a.2.2) ≠ (0 : Plane) := by
      intro he
      have hzero := congrArg (fun v : Plane => pencilCoefficients d v.1 v.2) he
      apply ha
      rw [← heq]
      simpa [pencilCoefficients] using hzero
    refine ⟨scale, a.2.2, hpair, Subtype.ext ?_⟩
    change LinearMap.ker (normalForm (pencilCoefficients d scale a.2.2)) = LinearMap.ker (normalForm a)
    rw [heq]
  · rintro ⟨scale, c, h, rfl⟩
    rw [directionPoint, pencilLine, on_equationLine_iff]
    simp only [pencilCoefficients, normalForm_apply, mul_zero, add_zero]
    ring

/-- Two parameter pairs give the same line exactly when they differ by a nonzero common factor. -/
theorem pencilLine_eq_iff {d : Plane} (hd : d ≠ 0) {scale c μ b : ℝ}
    (h : (scale, c) ≠ (0 : Plane)) (h' : (μ, b) ≠ (0 : Plane)) :
    pencilLine hd scale c h = pencilLine hd μ b h' ↔ ∃ k : ℝ, k ≠ 0 ∧ (scale, c) = k • (μ, b) := by
  unfold pencilLine
  rw [equationLine_eq_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [← pencilCoefficients_smul] at he
    exact ⟨k, hk, pencilCoefficients_injective hd he⟩
  · rintro ⟨k, hk, he⟩
    have hScale := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    change scale = k * μ at hScale
    change c = k * b at hc
    exact ⟨k, hk, by rw [hScale, hc, pencilCoefficients_smul]⟩

/-- The member with `scale = 0` is exactly the line at infinity. -/
theorem pencilLine_eq_infinity_iff {d : Plane} (hd : d ≠ 0) {scale c : ℝ} (h : (scale, c) ≠ (0 : Plane)) :
    pencilLine hd scale c h = infinityLine ↔ scale = 0 := by
  constructor
  · intro he
    by_contra hl
    have hcoeff : ((pencilCoefficients d scale c).1, (pencilCoefficients d scale c).2.1) ≠ (0 : Plane) := by
      intro hh
      have hx : scale * (-d.2) = 0 := congrArg Prod.fst hh
      have hy : scale * d.1 = 0 := congrArg Prod.snd hh
      exact hd (Prod.ext ((mul_eq_zero.mp hy).resolve_left hl) (neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hl)))
    exact ((equationLine_ne_infinity_iff (pencilCoefficients_ne_zero hd h)).mpr hcoeff) he
  · rintro rfl
    have hc : c ≠ 0 := fun hc => h (Prod.ext rfl hc)
    unfold pencilLine infinityLine
    apply (equationLine_eq_iff _ _).mpr
    refine ⟨c, hc, ?_⟩
    ext <;> simp [pencilCoefficients, smul_eq_mul]

private theorem normalizedPair_ne_zero (c : ℝ) : ((1, c) : Plane) ≠ 0 := fun h =>
  one_ne_zero (congrArg Prod.fst h)

/-- Every finite part of the pencil has a unique equation normalized to `scale = 1`. -/
theorem pencilLine_normalized_iff {d : Plane} (hd : d ≠ 0) {scale c : ℝ} (hScale : scale ≠ 0)
    (h : (scale, c) ≠ (0 : Plane)) (γ : ℝ) :
    pencilLine hd scale c h = pencilLine hd 1 γ (normalizedPair_ne_zero γ) ↔ γ = c / scale := by
  rw [pencilLine_eq_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    have hx := congrArg Prod.fst he
    change scale = k * 1 at hx
    rw [mul_one] at hx
    have hy := congrArg Prod.snd he
    change c = k * γ at hy
    exact (eq_div_iff hScale).2 (by simpa [← hx, mul_comm] using hy.symm)
  · rintro rfl
    refine ⟨scale, hScale, Prod.ext ?_ ?_⟩
    · change scale = scale * 1
      rw [mul_one]
    · change c = scale * (c / scale)
      field_simp

/-- All pencil members other than the line at infinity have affine direction `ℝd`. -/
theorem pencilLine_affine_trace {d : Plane} (hd : d ≠ 0) {scale c : ℝ}
    (h : (scale, c) ≠ (0 : Plane)) (hScale : scale ≠ 0) :
    ∃ p : Plane, ∀ q : Plane, OnLine (chartPoint q.1 q.2) (pencilLine hd scale c h) ↔
      q ∈ AffineSubspace.mk' p (ℝ ∙ d) := by
  have hne : pencilLine hd scale c h ≠ infinityLine := fun he => hScale ((pencilLine_eq_infinity_iff hd h).mp he)
  obtain ⟨p, hp⟩ := equationLine_trace (pencilCoefficients_ne_zero hd h) hne
  have hspan : (ℝ ∙ ((-(pencilCoefficients d scale c).2.1, (pencilCoefficients d scale c).1) : Plane)) =
      (ℝ ∙ d) := by
    symm
    apply Submodule.span_singleton_eq_span_singleton.mpr
    refine ⟨Units.mk0 (-scale) (neg_ne_zero.mpr hScale), ?_⟩
    ext <;> simp [pencilCoefficients, smul_eq_mul, mul_neg]
  exact ⟨p, fun q => by simpa only [pencilLine, hspan] using hp q⟩

/-- An affine point is on the normalized pencil member precisely for the specified value of `γ`. -/
theorem chartPoint_on_pencilLine_iff {d : Plane} (hd : d ≠ 0) (q : Plane) (γ : ℝ) :
    OnLine (chartPoint q.1 q.2) (pencilLine hd 1 γ (normalizedPair_ne_zero γ)) ↔ γ = d.2 * q.1 - d.1 * q.2 := by
  rw [pencilLine, chartPoint_on_equationLine_iff]
  simp only [pencilCoefficients, one_mul, neg_mul]
  constructor <;> intro h <;> linarith only [h]

/-- Exactly one line through the fixed point at infinity contains any given affine point. -/
theorem exists_unique_pencilLine_through_affine {d : Plane} (hd : d ≠ 0) (q : Plane) :
    ∃! L, OnLine (directionPoint hd) L ∧ OnLine (chartPoint q.1 q.2) L := by
  apply unique_join
  intro h
  have hq : chartPoint q.1 q.2 ∈ affineChart := ⟨q, rfl⟩
  exact (on_infinityLine_iff (directionPoint hd)).mp (directionPoint_on_infinityLine hd) (h.symm ▸ hq)

end

end MathLibrary.AffineProjectiveGeometry.ProjectivePencil
