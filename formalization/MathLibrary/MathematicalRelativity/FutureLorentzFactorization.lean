import MathLibrary.MathematicalRelativity.SpatialBoostReadouts

/-! # Factoring a future Lorentz transformation into a boost and an orthogonal action -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit time vector, with vanishing spatial coordinate.
Math Workspace anchor: h-8651eae587894a31 -/
def unitTimeAxis (E : Type*) [Zero E] : ℝ × E := (1, 0)

/-- The spacetime lift of a spatial orthogonal transformation acts identically on time.
Math Workspace anchor: h-8651eae587894a31 -/
def orthogonalSpatialLift (R : E ≃ₗᵢ[ℝ] E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
  LinearMap.prodMap LinearMap.id R.toLinearEquiv.toLinearMap

/-- The bilinear preservation hypothesis is imposed on an arbitrary linear map.
Math Workspace anchor: h-8651eae587894a31 -/
def PreservesSpacetimePairing (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) : Prop :=
  ∀ u v, spacetimePairing (L u) (L v) = spacetimePairing u v

private theorem pairing_unitTime (w : ℝ × E) : spacetimePairing w (unitTimeAxis E) = w.1 := by
  simp [spacetimePairing, unitTimeAxis]

private theorem unitTime_square : spacetimeSquare (unitTimeAxis E) = 1 := by
  simp [spacetimeSquare_eq, unitTimeAxis]

private theorem preserving_pairing_injective {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)}
    (hL : PreservesSpacetimePairing L) : Function.Injective L := by
  intro u v huv
  have hzero : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hpair (w : ℝ × E) : spacetimePairing (u - v) w = 0 := by
    rw [← hL, hzero]
    simp [spacetimePairing]
  have ht : (u - v).1 = 0 := by simpa only [pairing_unitTime] using hpair (unitTimeAxis E)
  have hx : ‖(u - v).2‖ ^ 2 = 0 := by
    simpa [spacetimePairing, real_inner_self_eq_norm_sq] using hpair (0, (u - v).2)
  exact sub_eq_zero.mp (Prod.ext ht (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)))

/-- Nondegeneracy makes any finite-dimensional linear pairing-preserver bijective.
Math Workspace anchor: h-8651eae587894a31 -/
theorem spacetime_pairing_preserver_bijective [FiniteDimensional ℝ E]
    {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hL : PreservesSpacetimePairing L) : Function.Bijective L :=
  ⟨preserving_pairing_injective hL, LinearMap.injective_iff_surjective.mp (preserving_pairing_injective hL)⟩

omit [InnerProductSpace ℝ E] in
private theorem velocity_norm_factor_pos {β : E} (hβ : ‖β‖ < 1) : 0 < velocityFactor ‖β‖ := by
  unfold velocityFactor
  have hsq : (‖β‖ : ℝ) ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (norm_nonneg β) zero_le_one).2 hβ
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Acting on the unit time vector with the inverse-velocity boost recovers the velocity
as spatial displacement divided by time.
Math Workspace anchor: h-8651eae587894a31 -/
theorem pureSpatialBoost_negative_unitTime (β : E) :
    pureSpatialBoost (-β) (unitTimeAxis E) = (velocityFactor ‖β‖, velocityFactor ‖β‖ • β) := by
  have action (α : E) : pureSpatialBoost α (unitTimeAxis E) =
      (velocityFactor ‖α‖, (-velocityFactor ‖α‖) • α) := by
    by_cases hα : α = 0
    · simp [hα, pureSpatialBoost_zero, unitTimeAxis, velocityFactor]
    let b := ‖α‖
    let e := b⁻¹ • α
    let W := pureSpatialBoost α (unitTimeAxis E)
    have haxis : b • e = α := by
      change b • (b⁻¹ • α) = α
      rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hα).ne', one_smul]
    obtain ⟨hT, hx, hperp⟩ := pureSpatialBoost_components hα (unitTimeAxis E)
    have ht : W.1 = velocityFactor b := by simpa [W, b, unitTimeAxis] using hT
    have hPar : inner ℝ e W.2 = (-velocityFactor b) * b := by
      rw [neg_mul]
      simpa [W, b, e, unitTimeAxis, mul_neg] using hx
    have hPerp : W.2 - inner ℝ e W.2 • e = 0 := by simpa [W, b, e, unitTimeAxis] using hperp
    apply Prod.ext ht
    change W.2 = (-velocityFactor b) • α
    rw [hPar, ← smul_smul, haxis] at hPerp
    exact sub_eq_zero.mp hPerp
  simpa only [norm_neg, smul_neg, neg_smul, neg_neg] using action (-β)

private theorem future_unit_boost_normalizes {u : ℝ × E} (ht : 0 < u.1) (hq : spacetimeSquare u = 1) :
    let β := u.1⁻¹ • u.2
    ‖β‖ < 1 ∧ pureSpatialBoost β u = unitTimeAxis E := by
  intro β
  have htimelike : ‖u.2‖ < |u.1| := by
    rw [spacetimeSquare_eq] at hq
    rw [abs_of_pos ht]
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).1 (by linarith)
  obtain ⟨hb, hx⟩ := timelike_spatialBoost_at_rest htimelike
  have huCone : u ∈ futureCausalCone E := by
    change ‖u.2‖ ≤ u.1
    simpa only [abs_of_pos ht] using htimelike.le
  have hUcone : pureSpatialBoost β u ∈ futureCausalCone E := by
    rw [← pureSpatialBoost_future_cone hb]
    exact ⟨u, huCone, rfl⟩
  have hTimePos : 0 ≤ (pureSpatialBoost β u).1 := (norm_nonneg _).trans hUcone
  have hOut : spacetimeSquare (pureSpatialBoost β u) = 1 :=
    (pureSpatialBoost_preserves_square hb u).trans hq
  rw [spacetimeSquare_eq, hx, norm_zero] at hOut
  refine ⟨hb, Prod.ext ?_ hx⟩
  exact (sq_eq_sq₀ hTimePos zero_le_one).1 (by linarith)

private theorem fixing_axis_is_orthogonal_lift [FiniteDimensional ℝ E]
    {M : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hM : PreservesSpacetimePairing M)
    (hAxis : M (unitTimeAxis E) = unitTimeAxis E) :
    ∃ R : E ≃ₗᵢ[ℝ] E, M = orthogonalSpatialLift R := by
  have hTime (x : E) : (M (0, x)).1 = 0 := by
    rw [← pairing_unitTime, ← hAxis, hM, pairing_unitTime]
  let S : E →ₗ[ℝ] E := LinearMap.snd ℝ ℝ E ∘ₗ M ∘ₗ LinearMap.inr ℝ ℝ E
  have hS (x : E) : ‖S x‖ = ‖x‖ := by
    have hq : spacetimeSquare (M (0, x)) = spacetimeSquare (0, x) := hM (0, x) (0, x)
    rw [spacetimeSquare_eq, spacetimeSquare_eq, hTime] at hq
    apply (sq_eq_sq₀ (norm_nonneg (S x)) (norm_nonneg x)).1
    change ‖(M (0, x)).2‖ ^ 2 = ‖x‖ ^ 2
    simpa using hq
  let Siso : E →ₗᵢ[ℝ] E := ⟨S, hS⟩
  let R := LinearIsometryEquiv.ofSurjective Siso (LinearMap.injective_iff_surjective.mp Siso.injective)
  refine ⟨R, LinearMap.ext fun w => ?_⟩
  have hT : M (w.1, 0) = (w.1, 0) := by
    have ht : w.1 • unitTimeAxis E = (w.1, 0) := by simp [unitTimeAxis, Prod.smul_def]
    rw [← ht, map_smul, hAxis]
  have hSpace : M (0, w.2) = (0, R w.2) := Prod.ext (hTime _) rfl
  calc
    M w = M ((w.1, 0) + (0, w.2)) := by simp
    _ = _ := by rw [map_add, hT, hSpace]; simp [orthogonalSpatialLift]

/-- Lifting a spatial orthogonal transformation preserves the Minkowski pairing.
Math Workspace anchor: h-8651eae587894a31 -/
theorem orthogonalSpatialLift_pairing (R : E ≃ₗᵢ[ℝ] E) :
    PreservesSpacetimePairing (orthogonalSpatialLift R) := by
  intro u v
  change u.1 * v.1 - inner ℝ (R u.2) (R v.2) = u.1 * v.1 - inner ℝ u.2 v.2
  rw [LinearIsometryEquiv.inner_map_map]

/-- Lifting a spatial orthogonal transformation maps the full future cone onto itself.
Math Workspace anchor: h-8651eae587894a31 -/
theorem orthogonalSpatialLift_future (R : E ≃ₗᵢ[ℝ] E) :
    orthogonalSpatialLift R '' futureCausalCone E = futureCausalCone E := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    change ‖R w.2‖ ≤ w.1
    rwa [LinearIsometryEquiv.norm_map]
  · intro w hw
    refine ⟨(w.1, R.symm w.2), ?_, ?_⟩
    · change ‖R.symm w.2‖ ≤ w.1
      rwa [LinearIsometryEquiv.norm_map]
    · exact Prod.ext rfl (R.apply_symm_apply w.2)

/-- For a future unit time image, the velocity read from that image and the orthogonal
spatial factor determine the original linear map. Any other factorization has the same
velocity and the same orthogonal factor. The determinants are the actual finite-dimensional ones.
Math Workspace anchor: h-8651eae587894a31 -/
theorem lorentz_spatial_factorization [FiniteDimensional ℝ E]
    {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hL : PreservesSpacetimePairing L)
    (ht : 0 < (L (unitTimeAxis E)).1) :
    let u := L (unitTimeAxis E)
    let β := u.1⁻¹ • u.2
    ∃ R : E ≃ₗᵢ[ℝ] E,
      ‖β‖ < 1 ∧ L = (pureSpatialBoost (-β)).comp (orthogonalSpatialLift R) ∧
      LinearMap.det L = LinearMap.det R.toLinearEquiv.toLinearMap ∧
      ∀ γ : E, ∀ R' : E ≃ₗᵢ[ℝ] E, ‖γ‖ < 1 →
        L = (pureSpatialBoost (-γ)).comp (orthogonalSpatialLift R') → γ = β ∧ R' = R := by
  intro u β
  have hq : spacetimeSquare u = 1 := (hL (unitTimeAxis E) (unitTimeAxis E)).trans unitTime_square
  obtain ⟨hb, hNormalize⟩ := future_unit_boost_normalizes ht hq
  let M := (pureSpatialBoost β).comp L
  have hM : PreservesSpacetimePairing M := by
    intro x y
    exact (pureSpatialBoost_preserves_pairing hb (L x) (L y)).trans (hL x y)
  obtain ⟨R, hMlift⟩ := fixing_axis_is_orthogonal_lift hM hNormalize
  have hLform : L = (pureSpatialBoost (-β)).comp (orthogonalSpatialLift R) := by
    rw [← hMlift]
    apply LinearMap.ext
    intro x
    exact (pureSpatialBoost_inverse hb (L x)).symm
  have hn : ‖-β‖ < 1 := by simpa only [norm_neg]
  have hDet : LinearMap.det L = LinearMap.det R.toLinearEquiv.toLinearMap := by
    rw [hLform, LinearMap.det_comp, pureSpatialBoost_det hn, orthogonalSpatialLift,
      LinearMap.det_prodMap, LinearMap.det_id, one_mul, one_mul]
  refine ⟨R, hb, hLform, hDet, ?_⟩
  intro γ R' hγ hForm
  have hu : u = (velocityFactor ‖γ‖, velocityFactor ‖γ‖ • γ) := by
    change L (unitTimeAxis E) = _
    have hLift : orthogonalSpatialLift R' (unitTimeAxis E) = unitTimeAxis E := by
      simp [orthogonalSpatialLift, unitTimeAxis]
    rw [hForm, LinearMap.comp_apply, hLift]
    exact pureSpatialBoost_negative_unitTime γ
  have hEq : γ = β := by
    symm
    change u.1⁻¹ • u.2 = γ
    rw [hu]
    change (velocityFactor ‖γ‖)⁻¹ • (velocityFactor ‖γ‖ • γ) = γ
    rw [smul_smul, inv_mul_cancel₀ (velocity_norm_factor_pos hγ).ne', one_smul]
  refine ⟨hEq, LinearIsometryEquiv.ext fun x => ?_⟩
  rw [hEq] at hForm
  have hLiftEq := LinearMap.congr_fun (hForm.symm.trans hLform) (0, x)
  have hUndo (w : ℝ × E) : pureSpatialBoost β (pureSpatialBoost (-β) w) = w := by
    simpa only [neg_neg] using pureSpatialBoost_inverse hn w
  have hSpatial := congrArg (pureSpatialBoost β) hLiftEq
  simp only [LinearMap.comp_apply, hUndo] at hSpatial
  exact congrArg Prod.snd hSpatial

/-- Preservation of the full future cone is equivalent to positivity of the transformed unit
clock's time coordinate, for every finite-dimensional linear pairing-preserver.
Math Workspace anchor: h-8651eae587894a31 -/
theorem lorentz_future_iff_unitTime_positive [FiniteDimensional ℝ E]
    {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hL : PreservesSpacetimePairing L) :
    L '' futureCausalCone E = futureCausalCone E ↔ 0 < (L (unitTimeAxis E)).1 := by
  constructor
  · intro hCone
    have hInput : unitTimeAxis E ∈ futureCausalCone E := by
      change ‖(0 : E)‖ ≤ 1
      simp
    have hImage : L (unitTimeAxis E) ∈ futureCausalCone E := by
      rw [← hCone]
      exact ⟨unitTimeAxis E, hInput, rfl⟩
    have hq : spacetimeSquare (L (unitTimeAxis E)) = 1 :=
      (hL (unitTimeAxis E) (unitTimeAxis E)).trans unitTime_square
    have hn : L (unitTimeAxis E) ≠ 0 := by
      intro h
      norm_num [h, spacetimeSquare_eq] at hq
    exact (futureCausal_nonzero_and_null hImage hn).1
  · intro h
    let β := (L (unitTimeAxis E)).1⁻¹ • (L (unitTimeAxis E)).2
    obtain ⟨R, hb, hLform, _, _⟩ := lorentz_spatial_factorization hL h
    have hFactor : L = (pureSpatialBoost (-β)).comp (orthogonalSpatialLift R) := hLform
    rw [hFactor]
    change (fun w : ℝ × E => pureSpatialBoost (-β) (orthogonalSpatialLift R w)) '' futureCausalCone E = _
    rw [← Set.image_image (pureSpatialBoost (-β)) (orthogonalSpatialLift R),
      orthogonalSpatialLift_future]
    exact pureSpatialBoost_future_cone (by simpa only [norm_neg] using hb)

end

end MathLibrary.MathematicalRelativity
