import MathLibrary.MathematicalRelativity.FLRWRedshiftDrift
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The sign change for the specified matter-plus-constant-vacuum Hubble example. -/

namespace MathLibrary.MathematicalRelativity

/-- The positive Hubble profile prescribed in the FLRW matter-plus-vacuum example.
Math Workspace anchor: h-8f31d5818dacc1d1 -/
noncomputable def flrwMatterVacuumHubble (H₀ Ω z : ℝ) : ℝ :=
  H₀ * Real.sqrt (Ω*(1+z)^3+1-Ω)

/-- The fixed-observer redshift drift for this specified Hubble profile.
Math Workspace anchor: h-8f31d5818dacc1d1 -/
noncomputable def flrwMatterVacuumDrift (H₀ Ω z : ℝ) : ℝ :=
  (1+z)*H₀ - flrwMatterVacuumHubble H₀ Ω z

/-- The positive root of the residual quadratic, moved from X = 1+z to z.
Math Workspace anchor: h-8f31d5818dacc1d1 -/
noncomputable def flrwMatterVacuumTransition (Ω : ℝ) : ℝ :=
  (1-Ω+Real.sqrt ((1-Ω)^2+4*Ω*(1-Ω)))/(2*Ω)-1

/-- For the specified Hubble law with the textbook parameter interval, the drift is positive
before the unique positive transition, zero there, and negative afterwards.
Math Workspace anchor: h-8f31d5818dacc1d1 -/
theorem flrw_matter_vacuum_drift_transition {H₀ Ω z : ℝ}
    (hH : 0 < H₀) (hΩ : 0 < Ω) (hBound : Ω < 2/3) (hz : 0 < z) :
    let turn := flrwMatterVacuumTransition Ω
    let G := flrwMatterVacuumDrift H₀ Ω z
    0 < turn ∧ (0 < G ↔ z < turn) ∧ (G = 0 ↔ z = turn) ∧ (G < 0 ↔ turn < z) := by
  let B : ℝ := 1-Ω
  let S : ℝ := Real.sqrt (B^2+4*Ω*B)
  let R : ℝ := (B+S)/(2*Ω)
  let L : ℝ := (B-S)/(2*Ω)
  let X : ℝ := 1+z
  let A : ℝ := Real.sqrt (Ω*X^3+1-Ω)
  let G : ℝ := flrwMatterVacuumDrift H₀ Ω z
  have hB : 0 < B := by dsimp [B]; linarith
  have hS2 : S^2 = B^2+4*Ω*B := Real.sq_sqrt (by positivity)
  have hSgt : B < S := (Real.lt_sqrt hB.le).mpr (by nlinarith [mul_pos hΩ hB])
  have hL : L < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hSgt) (by positivity)
  have hX : 1 < X := by dsimp [X]; linarith
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hRad : 0 < Ω*X^3+1-Ω := by
    change 0 < Ω*X^3+1-Ω
    linarith [mul_pos hΩ (pow_pos hXpos 3), hB]
  have hA : 0 < A := Real.sqrt_pos.mpr hRad
  have hA2 : A^2 = Ω*X^3+1-Ω := Real.sq_sqrt hRad.le
  have hSum : R+L = B/Ω := by
    dsimp [R,L]
    field_simp [hΩ.ne']
    ring
  have hProd : Ω*(R*L) = -B := by
    calc
      Ω*(R*L) = (B^2-S^2)/(4*Ω) := by
        dsimp [R,L]
        field_simp [hΩ.ne']
        ring
      _ = -B := by
        rw [hS2]
        field_simp [hΩ.ne']
        ring
  have hFactor (x : ℝ) : Ω*x^2+(Ω-1)*x+(Ω-1) = Ω*(x-R)*(x-L) := by
    calc
      Ω*x^2+(Ω-1)*x+(Ω-1) = Ω*x^2-Ω*(R+L)*x+Ω*(R*L) := by
        rw [hSum, hProd]
        dsimp [B]
        field_simp [hΩ.ne']
        ring
      _ = _ := by ring
  have hR : 1 < R := by
    apply lt_of_not_ge
    intro hLe
    have hRight : 0 ≤ Ω*(1-R)*(1-L) :=
      mul_nonneg (mul_nonneg hΩ.le (sub_nonneg.mpr hLe)) (by linarith)
    rw [← hFactor] at hRight
    nlinarith
  have hG : G = X*H₀-H₀*A := rfl
  have hId : G*(X+A) = H₀*(X^2-(Ω*X^3+1-Ω)) := by
    rw [hG, ← hA2]
    ring
  have hCubic : X^2-(Ω*X^3+1-Ω) = -(X-1)*(Ω*X^2+(Ω-1)*X+(Ω-1)) := by ring
  rw [hCubic, hFactor] at hId
  let P : ℝ := H₀*(X-1)*Ω*(X-L)/(X+A)
  have hDen : 0 < X+A := add_pos hXpos hA
  have hP : 0 < P :=
    div_pos (mul_pos (mul_pos (mul_pos hH (sub_pos.mpr hX)) hΩ)
      (sub_pos.mpr (hL.trans hXpos))) hDen
  have hSign : G = P*(R-X) := by
    calc
      G = H₀*(-(X-1)*(Ω*(X-R)*(X-L)))/(X+A) := (eq_div_iff hDen.ne').mpr hId
      _ = _ := by dsimp [P]; ring
  change 0 < R-1 ∧ (0 < G ↔ z < R-1) ∧ (G = 0 ↔ z = R-1) ∧ (G < 0 ↔ R-1 < z)
  rw [hSign]
  change 0 < R-1 ∧ (0 < P*(R-(1+z)) ↔ z < R-1) ∧
    (P*(R-(1+z)) = 0 ↔ z = R-1) ∧ (P*(R-(1+z)) < 0 ↔ R-1 < z)
  refine ⟨sub_pos.mpr hR, ?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hP]
    constructor <;> intro h <;> linarith
  · rw [mul_eq_zero, or_iff_right hP.ne']
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have hNeg : R-(1+z) < 0 := lt_of_not_ge (fun hge => h.not_ge (mul_nonneg hP.le hge))
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hP (by linarith)

/-- Coincident emission and receiving epochs give zero drift in the prescribed model.
Math Workspace anchor: h-e99f522a871e94ff -/
theorem flrw_matter_vacuum_drift_at_zero (H₀ Ω : ℝ) : flrwMatterVacuumDrift H₀ Ω 0 = 0 := by
  unfold flrwMatterVacuumDrift flrwMatterVacuumHubble
  rw [show Ω*(1+0)^3+1-Ω = 1 by ring, Real.sqrt_one]
  ring

/-- At Ω = 1/3 the nonzero transition is exactly √3, with the same sign on each side.
Math Workspace anchor: h-e99f522a871e94ff -/
theorem flrw_matter_one_third_drift_transition {H₀ z : ℝ} (hH : 0 < H₀) (hz : 0 < z) :
    let G := flrwMatterVacuumDrift H₀ (1/3) z
    (0 < G ↔ z < Real.sqrt 3) ∧ (G = 0 ↔ z = Real.sqrt 3) ∧
      (G < 0 ↔ Real.sqrt 3 < z) := by
  have hT : flrwMatterVacuumTransition (1/3) = Real.sqrt 3 := by
    have hS : Real.sqrt (4/3 : ℝ) = (2/3)*Real.sqrt 3 := by
      rw [show (4/3 : ℝ) = (2/3 : ℝ)^2*3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    unfold flrwMatterVacuumTransition
    rw [show (1-(1/3 : ℝ))^2+4*(1/3)*(1-1/3) = 4/3 by norm_num, hS]
    ring
  have h := flrw_matter_vacuum_drift_transition (Ω := 1/3) hH (by norm_num) (by norm_num) hz
  change 0 < flrwMatterVacuumTransition (1/3) ∧
    (0 < flrwMatterVacuumDrift H₀ (1/3) z ↔ z < flrwMatterVacuumTransition (1/3)) ∧
    (flrwMatterVacuumDrift H₀ (1/3) z = 0 ↔ z = flrwMatterVacuumTransition (1/3)) ∧
    (flrwMatterVacuumDrift H₀ (1/3) z < 0 ↔ flrwMatterVacuumTransition (1/3) < z) at h
  rw [hT] at h
  exact h.2

end MathLibrary.MathematicalRelativity
