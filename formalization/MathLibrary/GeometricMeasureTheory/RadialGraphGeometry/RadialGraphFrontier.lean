import MathLibrary.GeometricMeasureTheory.RadialGraphSymmetricDifference.RadialGraphSymmetricDifference

/-! # The frontier of a positive continuous radial graph -/

open Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The topological boundary of the actual radial region is its positive radial graph. -/
theorem frontier_radial_graph_domain {d : ℕ}
    {r : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hr : Continuous r) (hPos : ∀ θ, 0 < r θ) :
    frontier (radial_graph_domain r) =
      range (fun θ => r θ • (θ.val : EuclideanSpace ℝ (Fin (d + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let X := ({(0 : E)}ᶜ : Set E)
  let e := homeomorphUnitSphereProd E
  let D : Set E := radial_graph_domain r
  let lift : X → E := Subtype.val
  have hOpenLift : IsOpenMap lift :=
    (isOpen_compl_singleton : IsOpen X).isOpenMap_subtype_val
  have hNorm : Continuous (fun x : X => ‖lift x‖) := continuous_subtype_val.norm
  have hRadius : Continuous (fun x : X => r (e x).1) := hr.comp (continuous_fst.comp e.continuous)
  have hInner (x : X) : x.val ∈ D ↔ ‖x.val‖ < r (e x).1 := mem_radial_graph_domain_polar r x
  have hOrigin : (0 : E) ∈ interior D := by
    let S := sphere (0 : E) 1
    obtain ⟨θ, hθ⟩ : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    haveI : Nonempty S := ⟨⟨θ, hθ⟩⟩
    obtain ⟨m, _, hMin⟩ := isCompact_univ.exists_isMinOn
      (univ_nonempty : (univ : Set S).Nonempty) hr.continuousOn
    have hBall : ball (0 : E) (r m) ⊆ D := by
      intro x hx
      by_cases hZero : x = 0
      · subst x
        exact ⟨m, 0, le_rfl, hPos m, zero_smul ℝ _⟩
      · exact (hInner ⟨x, hZero⟩).mpr ((mem_ball_zero_iff.mp hx).trans_le (hMin (mem_univ _)))
    exact interior_maximal hBall isOpen_ball (mem_ball_self (hPos m))
  change frontier D = _
  apply subset_antisymm
  · intro x hx
    have hZero : x ≠ 0 := by
      rintro rfl
      exact hx.2 hOrigin
    let y : X := ⟨x, hZero⟩
    have hEqual : ‖y.val‖ = r (e y).1 := by
      refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
      · intro hlt
        have hOpen : IsOpen (lift '' {w : X | r (e w).1 < ‖lift w‖}) :=
          hOpenLift _ (isOpen_lt hRadius hNorm)
        have hDisjoint : Disjoint D (lift '' {w : X | r (e w).1 < ‖lift w‖}) := by
          refine disjoint_left.mpr fun _ hw ⟨z, hZ, heq⟩ => ?_
          rw [← heq] at hw
          exact ((hInner z).mp hw).not_gt hZ
        exact Set.disjoint_left.mp (hDisjoint.frontier_left hOpen) hx ⟨y, hlt, rfl⟩
      · intro hlt
        have hOpen : IsOpen (lift '' {w : X | ‖lift w‖ < r (e w).1}) :=
          hOpenLift _ (isOpen_lt hNorm hRadius)
        have hSub : lift '' {w : X | ‖lift w‖ < r (e w).1} ⊆ D := by
          rintro _ ⟨w, hw, rfl⟩
          exact (hInner w).mpr hw
        exact hx.2 (interior_maximal hSub hOpen ⟨y, hlt, rfl⟩)
    refine ⟨(e y).1, ?_⟩
    change r (e y).1 • (e y).1.val = x
    rw [← hEqual, ← homeomorphUnitSphereProd_apply_snd_coe E y,
      ← homeomorphUnitSphereProd_symm_apply_coe E (e y), e.symm_apply_apply]
  · rintro _ ⟨θ, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    let ray := fun a : ℝ => a • (θ.val : E)
    have hRay : Continuous ray := continuous_id.smul continuous_const
    have hInside : ray '' Ioo 0 (r θ) ⊆ D := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨θ, a, ha.1.le, ha.2, rfl⟩
    have hNear : r θ ∈ closure (Ioo 0 (r θ)) := by
      rw [closure_Ioo (hPos θ).ne]
      exact ⟨(hPos θ).le, le_rfl⟩
    refine ⟨closure_mono hInside (image_closure_subset_closure_image hRay ⟨r θ, hNear, rfl⟩),
      subset_closure ?_⟩
    have hNorm : ‖r θ • θ.val‖ = r θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hPos θ),
        mem_sphere_zero_iff_norm.mp θ.property, mul_one]
    have hNonzero : r θ • θ.val ≠ 0 := fun h => (hPos θ).ne' (hNorm.symm.trans (by simp [h]))
    let p : sphere (0 : E) 1 × Ioi (0 : ℝ) := (θ, ⟨r θ, hPos θ⟩)
    have hBack : e.symm p = (⟨r θ • θ.val, hNonzero⟩ : X) :=
      Subtype.ext (homeomorphUnitSphereProd_symm_apply_coe E p)
    have hAngle : (e (⟨r θ • θ.val, hNonzero⟩ : X)).1 = θ := by
      rw [← hBack, e.apply_symm_apply]
    exact fun hMem => (lt_irrefl (r θ)) (by simpa only [hNorm, hAngle] using
      (hInner (⟨r θ • θ.val, hNonzero⟩ : X)).mp hMem)

end MathLibrary.GeometricMeasureTheory
