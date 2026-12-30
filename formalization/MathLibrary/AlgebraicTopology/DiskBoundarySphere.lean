import MathLibrary.AlgebraicTopology.DiskCellAttachment

namespace MathLibrary.AlgebraicTopology.DiskBoundarySphere

open DiskCylinderRetraction (Disk)
open DiskCellAttachment (Interior)
open Filter Set
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)

private theorem norm_lt_one (x : Interior E) : ‖(x : E)‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using x.property

private theorem norm_le_one (x : Disk E) : ‖(x : E)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

variable [NormedSpace ℝ E]

private theorem norm_inv_smul (v : E) {d : ℝ} (hd : 0 < d) :
    ‖d⁻¹ • v‖ = ‖v‖ / d := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]

/-- The radial coordinate of the answer, with inverse `u ↦ (1 + ‖u‖)⁻¹ • u`. -/
def radialHomeomorph : Interior E ≃ₜ E where
  toFun x := (1 - ‖(x : E)‖)⁻¹ • (x : E)
  invFun u := ⟨(1 + ‖u‖)⁻¹ • u, by
    rw [Metric.mem_ball, dist_zero_right, norm_inv_smul u (by positivity)]
    exact (div_lt_one (by positivity)).mpr (lt_one_add _)⟩
  left_inv x := by
    have hx := (sub_pos.mpr (norm_lt_one x)).ne'
    apply Subtype.ext
    change (1 + ‖(1 - ‖(x : E)‖)⁻¹ • (x : E)‖)⁻¹ •
        ((1 - ‖(x : E)‖)⁻¹ • (x : E)) = (x : E)
    rw [norm_inv_smul _ (sub_pos.mpr (norm_lt_one x)), smul_smul,
      ← mul_inv, add_mul, one_mul, div_mul_cancel₀ _ hx, sub_add_cancel, inv_one, one_smul]
  right_inv u := by
    have hu : 0 < 1 + ‖u‖ := by positivity
    change (1 - ‖(1 + ‖u‖)⁻¹ • u‖)⁻¹ • ((1 + ‖u‖)⁻¹ • u) = u
    rw [norm_inv_smul _ hu, smul_smul, ← mul_inv, sub_mul, one_mul,
      div_mul_cancel₀ _ hu.ne', add_sub_cancel_right, inv_one, one_smul]
  continuous_toFun := by
    exact ((continuous_const.sub continuous_subtype_val.norm).inv₀
      fun x => (sub_pos.mpr (norm_lt_one x)).ne').smul continuous_subtype_val
  continuous_invFun := by
    have hc : Continuous fun u : E => 1 + ‖u‖ := continuous_const.add continuous_norm
    exact ((hc.inv₀ fun u => by positivity).smul continuous_id).subtype_mk _

theorem radialHomeomorph_norm (x : Interior E) :
    ‖radialHomeomorph x‖ = ‖(x : E)‖ / (1 - ‖(x : E)‖) :=
  norm_inv_smul _ (sub_pos.mpr (norm_lt_one x))

/-- When the radius approaches one from inside the disk, the radial coordinate escapes to
infinity, independently of direction. -/
theorem radialHomeomorph_norm_tendsto_atTop {α : Type*} {l : Filter α} {x : α → Interior E}
    (hx : Tendsto (fun a => ‖(x a : E)‖) l (𝓝 1)) :
    Tendsto (fun a => ‖radialHomeomorph (x a)‖) l atTop := by
  have hd : Tendsto (fun a => 1 - ‖(x a : E)‖) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have h : Tendsto (fun _ : α => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
        simpa only [sub_self] using h.sub hx,
        Eventually.of_forall fun a => sub_pos.mpr (norm_lt_one (x a))⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hd
  refine (tendsto_atTop_add_const_right l (-1) hi).congr fun a => ?_
  rw [radialHomeomorph_norm, Function.comp_apply]
  field_simp [(sub_pos.mpr (norm_lt_one (x a))).ne']
  ring

/-- The north pole of the unit sphere in the Euclidean product `E × ℝ`. -/
def northPole : Sphere E :=
  ⟨WithLp.toLp 2 (0, 1), by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : E)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 1 ^ 2
    simp⟩

private def stereoDenominator (x : E) (s : ℝ) : ℝ := s ^ 2 + ‖x‖ ^ 2

private def stereoPoint (x : E) (s : ℝ) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((2 * s / stereoDenominator x s) • x,
    (‖x‖ ^ 2 - s ^ 2) / stereoDenominator x s)

private theorem stereoPoint_mem_sphere (x : E) (s : ℝ) (h : stereoDenominator x s ≠ 0) :
    stereoPoint x s ∈ Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(2 * s / stereoDenominator x s) • x‖ ^ 2 +
    ‖(‖x‖ ^ 2 - s ^ 2) / stereoDenominator x s‖ ^ 2 = 1 ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp [h]
  unfold stereoDenominator
  ring

private theorem continuous_stereoPoint {X : Type*} [TopologicalSpace X]
    {x : X → E} {s : X → ℝ} (hx : Continuous x) (hs : Continuous s)
    (hn : ∀ a, stereoDenominator (x a) (s a) ≠ 0) :
    Continuous fun a => stereoPoint (x a) (s a) := by
  have hd : Continuous fun a => stereoDenominator (x a) (s a) :=
    (hs.pow 2).add (hx.norm.pow 2)
  exact (WithLp.prod_continuous_toLp 2 E ℝ).comp
    ((((continuous_const.mul hs).div hd hn).smul hx).prodMk
      (((hx.norm.pow 2).sub (hs.pow 2)).div hd hn))

omit [NormedSpace ℝ E] in
private theorem stereoDenominator_one_pos (u : E) : 0 < stereoDenominator u 1 := by
  unfold stereoDenominator
  positivity

/-- Inverse stereographic projection from the north pole, in the coordinates of the answer. -/
def inverseStereographic (u : E) : Sphere E :=
  ⟨stereoPoint u 1, stereoPoint_mem_sphere u 1 (stereoDenominator_one_pos u).ne'⟩

theorem continuous_inverseStereographic : Continuous (inverseStereographic : E → Sphere E) := by
  have hc : Continuous fun u : E => stereoPoint u 1 :=
    continuous_stereoPoint (x := id) (s := fun _ : E => 1) continuous_id continuous_const
      (fun u => (stereoDenominator_one_pos u).ne')
  exact hc.subtype_mk _

theorem inverseStereographic_apply (u : E) :
    (inverseStereographic u : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((2 / (1 + ‖u‖ ^ 2)) • u, (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2)) := by
  simp [inverseStereographic, stereoPoint, stereoDenominator]

theorem inverseStereographic_ne_northPole (u : E) :
    inverseStereographic u ≠ northPole := by
  intro h
  have hs := congrArg (fun z : Sphere E => (z : WithLp 2 (E × ℝ)).snd) h
  change (inverseStereographic u : WithLp 2 (E × ℝ)).snd =
    ((northPole (E := E) : Sphere E) : WithLp 2 (E × ℝ)).snd at hs
  rw [inverseStereographic_apply] at hs
  change (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) = 1 at hs
  have hp : 0 < 1 + ‖u‖ ^ 2 := by positivity
  linarith only [((div_eq_iff hp.ne').mp hs)]

omit [NormedSpace ℝ E] in
private theorem sphere_coordinates (z : Sphere E) :
    ‖(z : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (z : WithLp 2 (E × ℝ)).snd ^ 2 = 1 := by
  have h : ‖(z : WithLp 2 (E × ℝ))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (z : WithLp 2 (E × ℝ))
  rw [h, Real.norm_eq_abs, sq_abs, one_pow] at hsq
  exact hsq.symm

omit [NormedSpace ℝ E] in
private theorem sphere_snd_lt_one (z : Sphere E) (hz : z ≠ northPole) :
    (z : WithLp 2 (E × ℝ)).snd < 1 := by
  have h := sphere_coordinates z
  have hs : (z : WithLp 2 (E × ℝ)).snd ≤ 1 := by nlinarith
  refine lt_of_le_of_ne hs fun hs_one => hz ?_
  have hf : ‖(z : WithLp 2 (E × ℝ)).fst‖ = 0 := by
    rw [hs_one] at h
    nlinarith
  apply Subtype.ext
  apply (WithLp.equiv 2 (E × ℝ)).injective
  exact Prod.ext (norm_eq_zero.mp hf) hs_one

private def stereographic (z : Sphere E) : E :=
  (1 - (z : WithLp 2 (E × ℝ)).snd)⁻¹ • (z : WithLp 2 (E × ℝ)).fst

private theorem stereographic_inverse (u : E) : stereographic (inverseStereographic u) = u := by
  unfold stereographic
  rw [inverseStereographic_apply]
  change (1 - (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2))⁻¹ •
    ((2 / (1 + ‖u‖ ^ 2)) • u) = u
  have hp : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hd : 1 - (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) = 2 / (1 + ‖u‖ ^ 2) := by
    field_simp [hp.ne']
    ring
  rw [hd, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private theorem inverse_stereographic (z : Sphere E) (hz : z ≠ northPole) :
    inverseStereographic (stereographic z) = z := by
  let v := (z : WithLp 2 (E × ℝ)).fst
  let y := (z : WithLp 2 (E × ℝ)).snd
  have hd : 0 < 1 - y := sub_pos.mpr (sphere_snd_lt_one z hz)
  have hv : ‖v‖ ^ 2 = 1 - y ^ 2 := by linarith only [sphere_coordinates z]
  have hs : ‖stereographic z‖ ^ 2 = (1 + y) / (1 - y) := by
    change ‖(1 - y)⁻¹ • v‖ ^ 2 = _
    rw [norm_inv_smul _ hd, div_pow, hv]
    field_simp [hd.ne']
    ring
  have hden : 1 + (1 + y) / (1 - y) = 2 / (1 - y) := by
    field_simp [hd.ne']
    ring
  apply Subtype.ext
  rw [inverseStereographic_apply, hs, hden]
  apply (WithLp.equiv 2 (E × ℝ)).injective
  apply Prod.ext
  · change (2 / (2 / (1 - y))) • ((1 - y)⁻¹ • v) = v
    have hscale : (2 / (2 / (1 - y))) * (1 - y)⁻¹ = 1 := by
      field_simp [hd.ne']
    rw [smul_smul, hscale, one_smul]
  · change ((1 + y) / (1 - y) - 1) / (2 / (1 - y)) = y
    field_simp [hd.ne']
    ring

/-- The inverse projection is a homeomorphism onto the punctured sphere. -/
def stereographicHomeomorph : E ≃ₜ {z : Sphere E // z ≠ northPole} where
  toFun u := ⟨inverseStereographic u, inverseStereographic_ne_northPole u⟩
  invFun z := stereographic z.val
  left_inv := stereographic_inverse
  right_inv z := by
    apply Subtype.ext
    exact inverse_stereographic z.val z.property
  continuous_toFun := continuous_inverseStereographic.subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun z : {z : Sphere E // z ≠ northPole} =>
        ((z : Sphere E) : WithLp 2 (E × ℝ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_const.sub ((WithLp.continuous_snd 2 E ℝ).comp hc)).inv₀
      fun z => (sub_pos.mpr (sphere_snd_lt_one z.val z.property)).ne').smul
      ((WithLp.continuous_fst 2 E ℝ).comp hc)

omit [NormedSpace ℝ E] in
private theorem disk_denominator_pos (x : E) : 0 < stereoDenominator x (1 - ‖x‖) := by
  unfold stereoDenominator
  nlinarith [sq_nonneg (‖x‖ - 1 / 2)]

/-- Clear the radial denominators to extend the stereographic formula over the closed disk. -/
def diskSphereMap (x : Disk E) : Sphere E :=
  ⟨stereoPoint (x : E) (1 - ‖(x : E)‖),
    stereoPoint_mem_sphere _ _ (disk_denominator_pos (x : E)).ne'⟩

theorem continuous_diskSphereMap : Continuous (diskSphereMap : Disk E → Sphere E) :=
  (continuous_stereoPoint continuous_subtype_val (continuous_const.sub continuous_subtype_val.norm)
    fun x => (disk_denominator_pos (x : E)).ne').subtype_mk _

theorem diskSphereMap_interior (x : Interior E) :
    diskSphereMap ⟨(x : E), Metric.ball_subset_closedBall x.property⟩ =
      inverseStereographic (radialHomeomorph x) := by
  let r := ‖(x : E)‖
  have hs : 0 < 1 - r := sub_pos.mpr (norm_lt_one x)
  have hd : stereoDenominator (x : E) (1 - r) ≠ 0 := (disk_denominator_pos (x : E)).ne'
  have hh : 0 < 1 + (r / (1 - r)) ^ 2 := by positivity
  apply Subtype.ext
  rw [inverseStereographic_apply, radialHomeomorph_norm]
  apply (WithLp.equiv 2 (E × ℝ)).injective
  apply Prod.ext
  · change (2 * (1 - r) / stereoDenominator (x : E) (1 - r)) • (x : E) =
      (2 / (1 + (r / (1 - r)) ^ 2)) • ((1 - r)⁻¹ • (x : E))
    rw [smul_smul]
    congr 1
    unfold stereoDenominator at hd ⊢
    field_simp [hs.ne', hd, hh.ne']
    ring
  · change (r ^ 2 - (1 - r) ^ 2) / stereoDenominator (x : E) (1 - r) =
      ((r / (1 - r)) ^ 2 - 1) / (1 + (r / (1 - r)) ^ 2)
    unfold stereoDenominator at hd ⊢
    field_simp [hs.ne', hd, hh.ne']
    ring

theorem diskSphereMap_boundary (x : Disk E) (hx : ‖(x : E)‖ = 1) :
    diskSphereMap x = northPole := by
  apply Subtype.ext
  change stereoPoint (x : E) (1 - ‖(x : E)‖) = WithLp.toLp 2 (0, 1)
  simp [stereoPoint, stereoDenominator, hx]

theorem diskSphereMap_tendsto_boundary (x : Disk E) (hx : ‖(x : E)‖ = 1) :
    Tendsto diskSphereMap (𝓝 x) (𝓝 northPole) := by
  rw [← diskSphereMap_boundary x hx]
  exact continuous_diskSphereMap.continuousAt

theorem diskSphereMap_tendsto_boundary_coordinates (x : Disk E) (hx : ‖(x : E)‖ = 1) :
    Tendsto (fun p : Disk E => (diskSphereMap p : WithLp 2 (E × ℝ)).fst) (𝓝 x) (𝓝 0) ∧
      Tendsto (fun p : Disk E => (diskSphereMap p : WithLp 2 (E × ℝ)).snd) (𝓝 x) (𝓝 1) := by
  have h := diskSphereMap_tendsto_boundary x hx
  have hf := (WithLp.continuous_fst 2 E ℝ).comp
    (continuous_subtype_val : Continuous ((↑) : Sphere E → WithLp 2 (E × ℝ)))
  have hs := (WithLp.continuous_snd 2 E ℝ).comp
    (continuous_subtype_val : Continuous ((↑) : Sphere E → WithLp 2 (E × ℝ)))
  exact ⟨hf.continuousAt.tendsto.comp h, hs.continuousAt.tendsto.comp h⟩

/-- The disk quotient identifies exactly the pairs of points on the unit sphere boundary. -/
def boundarySetoid (E : Type*) [NormedAddCommGroup E] : Setoid (Disk E) where
  r x y := x = y ∨ (‖(x : E)‖ = 1 ∧ ‖(y : E)‖ = 1)
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm),
      fun hxy hyz => by
        rcases hxy with rfl | ⟨hx, hy⟩
        · exact hyz
        rcases hyz with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

abbrev BoundaryQuotient (E : Type*) [NormedAddCommGroup E] := Quotient (boundarySetoid E)

private def asInterior (x : Disk E) (hx : ‖(x : E)‖ ≠ 1) : Interior E :=
  ⟨(x : E), by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_ne (norm_le_one x) hx⟩

private theorem diskSphereMap_interior_of_ne (x : Disk E) (hx : ‖(x : E)‖ ≠ 1) :
    diskSphereMap x = inverseStereographic (radialHomeomorph (asInterior x hx)) :=
  diskSphereMap_interior (asInterior x hx)

theorem diskSphereMap_eq_iff (x y : Disk E) :
    diskSphereMap x = diskSphereMap y ↔ (boundarySetoid E).r x y := by
  constructor
  · intro h
    by_cases hx : ‖(x : E)‖ = 1
    · by_cases hy : ‖(y : E)‖ = 1
      · exact Or.inr ⟨hx, hy⟩
      · rw [diskSphereMap_boundary _ hx, diskSphereMap_interior_of_ne _ hy] at h
        exact (inverseStereographic_ne_northPole _ h.symm).elim
    · rw [diskSphereMap_interior_of_ne _ hx] at h
      by_cases hy : ‖(y : E)‖ = 1
      · rw [diskSphereMap_boundary _ hy] at h
        exact (inverseStereographic_ne_northPole _ h).elim
      · rw [diskSphereMap_interior_of_ne _ hy] at h
        have hxy := congrArg stereographic h
        rw [stereographic_inverse, stereographic_inverse] at hxy
        have he := radialHomeomorph.injective hxy
        exact Or.inl (Subtype.ext (congrArg (fun u : Interior E => (u : E)) he))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [diskSphereMap_boundary _ hx, diskSphereMap_boundary _ hy]

theorem diskSphereMap_surjective [Nontrivial E] : Function.Surjective (diskSphereMap (E := E)) := by
  intro z
  by_cases hz : z = northPole
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let x := ‖v‖⁻¹ • v
    have hx : ‖x‖ = 1 := by
      rw [show ‖x‖ = ‖v‖ / ‖v‖ from norm_inv_smul v (norm_pos_iff.mpr hv)]
      exact div_self (norm_ne_zero_iff.mpr hv)
    let p : Disk E := ⟨x, by rw [Metric.mem_closedBall, dist_zero_right, hx]⟩
    exact ⟨p, (diskSphereMap_boundary p hx).trans hz.symm⟩
  · let p := radialHomeomorph.symm (stereographic z)
    refine ⟨⟨(p : E), Metric.ball_subset_closedBall p.property⟩, ?_⟩
    rw [diskSphereMap_interior, Homeomorph.apply_symm_apply, inverse_stereographic _ hz]

/-- The continuous extension descends to the quotient by the unit sphere boundary. -/
def quotientSphereMap : BoundaryQuotient E → Sphere E :=
  Quotient.lift diskSphereMap fun x y h => (diskSphereMap_eq_iff x y).2 h

theorem continuous_quotientSphereMap :
    Continuous (quotientSphereMap : BoundaryQuotient E → Sphere E) :=
  continuous_diskSphereMap.quotient_lift _

theorem quotientSphereMap_bijective [Nontrivial E] :
    Function.Bijective (quotientSphereMap (E := E)) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r fun x y h => ?_
    exact Quotient.sound ((diskSphereMap_eq_iff x y).1 h)
  · intro z
    obtain ⟨x, hx⟩ := diskSphereMap_surjective z
    exact ⟨⟦x⟧, hx⟩

/-- The quotient topology is compact and the sphere is Hausdorff. -/
def quotientSphereHomeomorph [ProperSpace E] [Nontrivial E] : BoundaryQuotient E ≃ₜ Sphere E :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective quotientSphereMap quotientSphereMap_bijective)
    continuous_quotientSphereMap

private def euclideanLine : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' z := by
    change ‖z.ofLp 0‖ = ‖z‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private def euclideanProduct (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin 1 => ℝ)).trans
      (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _) euclideanLine))).symm

/-- Math Workspace anchor: h-546c966be1ae30b6. Collapsing the entire boundary of the
Euclidean closed `n`-disk gives the unit `n`-sphere for `n ≥ 1`. -/
def diskBoundarySphere (n : ℕ) (hn : 0 < n) :
    BoundaryQuotient (EuclideanSpace ℝ (Fin n)) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact quotientSphereHomeomorph.trans ((euclideanProduct n).toHomeomorph.subtype fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ ‖euclideanProduct n x‖ = 1
    rw [(euclideanProduct n).norm_map])

end

end MathLibrary.AlgebraicTopology.DiskBoundarySphere
