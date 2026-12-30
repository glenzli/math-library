import MathLibrary.AlgebraicTopology.CirclePowerCovering
import MathLibrary.AlgebraicTopology.CoveringSheets

namespace MathLibrary.AlgebraicTopology

open Set

noncomputable section

private theorem two_pi_ne_zero : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- The real covering of the unit circle, parametrized by turns. -/
def normalized_circle_exp (t : ℝ) : Circle := Circle.exp ((2 * Real.pi) * t)

theorem normalized_circle_is_covering_map : IsCoveringMap normalized_circle_exp :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ _ two_pi_ne_zero)

theorem normalized_circle_cover : IsCoveringBySheets normalized_circle_exp :=
  (isCoveringBySheets_iff normalized_circle_exp).mpr ⟨normalized_circle_is_covering_map,
    Circle.isAddQuotientCoveringMap_exp.surjective.comp
      (Homeomorph.mulLeft₀ _ two_pi_ne_zero).surjective⟩

private theorem normalized_circle_exp_eq_iff (t s : ℝ) :
    normalized_circle_exp t = normalized_circle_exp s ↔ ∃ n : ℤ, t = s + n := by
  unfold normalized_circle_exp
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ two_pi_ne_zero ?_⟩
    simpa only [mul_add, mul_comm (2 * Real.pi) (n : ℝ)] using hn
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, mul_add, mul_comm (2 * Real.pi) (n : ℝ)]⟩

/-- The open arc parametrized by the interval `(a,b)` in units of a full turn. -/
def short_circle_arc (a b : ℝ) : Set Circle := normalized_circle_exp '' Ioo a b

theorem short_circle_arc_isOpen (a b : ℝ) : IsOpen (short_circle_arc a b) :=
  normalized_circle_is_covering_map.isOpenMap _ isOpen_Ioo

private theorem normalized_circle_exp_injOn {a b : ℝ} (h_length : b - a < 1) :
    InjOn normalized_circle_exp (Ioo a b) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := (normalized_circle_exp_eq_iff s t).mp h
  have low : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith only [hs.1, ht.2, hn, h_length])
  have high : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith only [hs.2, ht.1, hn, h_length])
  have hn_zero : n = 0 := by omega
  simpa only [hn_zero, Int.cast_zero, add_zero] using hn

/-- The angular coordinate on an open arc of length less than one turn. -/
def short_circle_arc_chart (a b : ℝ) (h_length : b - a < 1) :
    ↥(Ioo a b) ≃ₜ short_circle_arc a b :=
  (Equiv.Set.imageOfInjOn normalized_circle_exp (Ioo a b)
    (normalized_circle_exp_injOn h_length)).toHomeomorphOfContinuousOpen
    ((normalized_circle_is_covering_map.continuous.comp continuous_subtype_val).subtype_mk _)
    ((normalized_circle_is_covering_map.isOpenMap.restrict isOpen_Ioo).codRestrict
      (fun t => mem_image_of_mem normalized_circle_exp t.property))

private def translate_circle_interval (a b r : ℝ) : ↥(Ioo (a + r) (b + r)) ≃ₜ Ioo a b where
  toFun t := ⟨t - r, ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩⟩
  invFun t := ⟨t + r, ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩⟩
  left_inv t := Subtype.ext (sub_add_cancel (t : ℝ) r)
  right_inv t := Subtype.ext (add_sub_cancel_right (t : ℝ) r)
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

/-- Math Workspace anchor: h-b03ea9c9beef49ea. A short arc lifts to the disjoint integer
translates of its interval of angular coordinates. -/
def normalized_circle_sheets (a b : ℝ) (h_length : b - a < 1) :
    CoveringSheets normalized_circle_exp (short_circle_arc a b) ℤ where
  sheet n := Ioo (a + (n : ℝ)) (b + (n : ℝ))
  isOpen_sheet _ := isOpen_Ioo
  pairwise_disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    have hi' := (translate_circle_interval a b i ⟨t, hi⟩).property
    have hj' := (translate_circle_interval a b j ⟨t, hj⟩).property
    have h_angle (n : ℤ) : normalized_circle_exp (t - (n : ℝ)) = normalized_circle_exp t :=
      (normalized_circle_exp_eq_iff _ _).mpr ⟨-n, by simp [sub_eq_add_neg]⟩
    have same := normalized_circle_exp_injOn h_length hi' hj' ((h_angle i).trans (h_angle j).symm)
    change t - (i : ℝ) = t - (j : ℝ) at same
    exact hij (Int.cast_injective (α := ℝ) (by linarith only [same]))
  iUnion_eq_preimage := by
    ext t
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      refine ⟨t - (n : ℝ), (translate_circle_interval a b n ⟨t, hn⟩).property, ?_⟩
      exact (normalized_circle_exp_eq_iff _ _).mpr ⟨-n, by simp [sub_eq_add_neg]⟩
    · rintro ⟨s, hs, he⟩
      obtain ⟨n, hn⟩ := (normalized_circle_exp_eq_iff _ _).mp he.symm
      refine mem_iUnion.mpr ⟨n, ?_⟩
      rw [hn]
      exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  homeomorph n := (translate_circle_interval a b n).trans (short_circle_arc_chart a b h_length)
  projects n t := (normalized_circle_exp_eq_iff _ _).mpr ⟨-n, by
    change (t : ℝ) - (n : ℝ) = (t : ℝ) + ((-n : ℤ) : ℝ)
    simp [sub_eq_add_neg]⟩

theorem normalized_circle_sheet_inverse (a b : ℝ) (h_length : b - a < 1) (n : ℤ)
    (x : short_circle_arc a b) :
    (((normalized_circle_sheets a b h_length).homeomorph n).symm x : ℝ) =
      ((short_circle_arc_chart a b h_length).symm x : ℝ) + (n : ℝ) := rfl

/-- A positive power map satisfies the textbook's surjective covering condition. -/
theorem circle_power_cover_by_sheets (m : ℕ) [NeZero m] :
    IsCoveringBySheets (fun z : Circle => z ^ m) :=
  (isCoveringBySheets_iff _).mpr ⟨circle_power_cover m, (Circle.isQuotientCoveringMap_npow m).surjective⟩

private def circle_power_arc_section (a b : ℝ) (h_length : b - a < 1) (m : ℕ) :
    C(short_circle_arc a b, Circle) :=
  ⟨fun x => normalized_circle_exp (((short_circle_arc_chart a b h_length).symm x : ℝ) / m), by
    unfold normalized_circle_exp
    fun_prop⟩

private theorem circle_power_arc_section_projects (a b : ℝ) (h_length : b - a < 1)
    (m : ℕ) [NeZero m] (x : short_circle_arc a b) :
    circle_power_arc_section a b h_length m x ^ m = x := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  let t := ((short_circle_arc_chart a b h_length).symm x : ℝ)
  change Circle.exp ((2 * Real.pi) * (t / m)) ^ m = x
  rw [← Circle.exp_natCast_mul]
  have h_angle : (m : ℝ) * ((2 * Real.pi) * (t / m)) = (2 * Real.pi) * t := by
    field_simp [hm]
  rw [h_angle]
  exact congrArg Subtype.val ((short_circle_arc_chart a b h_length).apply_symm_apply x)

/-- A continuous root on an arc trivializes the power covering by multiplication by points
of the fibre over the identity. -/
private def circle_power_arc_product (a b : ℝ) (h_length : b - a < 1) (m : ℕ) [NeZero m] :
    ↥((fun z : Circle => z ^ m) ⁻¹' short_circle_arc a b) ≃ₜ
      short_circle_arc a b × {z : Circle // z ^ m = 1} := by
  let σ := circle_power_arc_section a b h_length m
  let base (z : ↥((fun z : Circle => z ^ m) ⁻¹' short_circle_arc a b)) : short_circle_arc a b :=
    ⟨(z : Circle) ^ m, z.property⟩
  let assemble (x : short_circle_arc a b × {z : Circle // z ^ m = 1}) :
      ↥((fun z : Circle => z ^ m) ⁻¹' short_circle_arc a b) :=
    ⟨(x.2 : Circle) * σ x.1, by
      change ((x.2 : Circle) * σ x.1) ^ m ∈ short_circle_arc a b
      rw [mul_pow, x.2.property, one_mul, circle_power_arc_section_projects]
      exact x.1.property⟩
  have base_assemble (x : short_circle_arc a b × {z : Circle // z ^ m = 1}) :
      base (assemble x) = x.1 := by
    apply Subtype.ext
    change ((x.2 : Circle) * σ x.1) ^ m = x.1
    rw [mul_pow, x.2.property, one_mul, circle_power_arc_section_projects]
  have base_cont : Continuous base := (continuous_subtype_val.pow m).subtype_mk _
  have kernel (z : ↥((fun z : Circle => z ^ m) ⁻¹' short_circle_arc a b)) :
      ((z : Circle) / σ (base z)) ^ m = 1 := by
    rw [div_pow, circle_power_arc_section_projects]
    change (z : Circle) ^ m / (z : Circle) ^ m = 1
    simp
  refine {
    toFun := fun z => (base z, ⟨(z : Circle) / σ (base z), kernel z⟩)
    invFun := assemble
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := base_cont.prodMk
      ((continuous_subtype_val.div' (σ.continuous.comp base_cont)).subtype_mk kernel)
    continuous_invFun := ((continuous_subtype_val.comp continuous_snd).mul
      (σ.continuous.comp continuous_fst)).subtype_mk (fun x => (assemble x).property)
  }
  · intro z
    apply Subtype.ext
    change ((z : Circle) / σ (base z)) * σ (base z) = z
    simp
  · intro x
    refine Prod.ext (base_assemble x) (Subtype.ext ?_)
    change (x.2 : Circle) * σ x.1 / σ (base (assemble x)) = x.2
    rw [base_assemble]
    simp

private theorem finEquiv_eq_intCast (m : ℕ) [NeZero m] (j : Fin m) :
    ZMod.finEquiv m j = ((j.val : ℤ) : ZMod m) := by
  have h_val : (ZMod.finEquiv m j).val = j.val := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  rw [Int.cast_natCast, ← h_val, ZMod.natCast_zmod_val]

/-- The power covering over a short arc has one sheet for each of the `m` roots of unity. -/
def circle_power_arc_sheets (a b : ℝ) (h_length : b - a < 1) (m : ℕ) [NeZero m] :
    CoveringSheets (fun z : Circle => z ^ m) (short_circle_arc a b) (Fin m) := by
  letI : DiscreteTopology {z : Circle // z ^ m = 1} := ((circle_power_cover m) (1 : Circle)).1
  let sheets := CoveringSheets.ofProductHomeomorph
    ((short_circle_arc_isOpen a b).preimage (continuous_id.pow m))
    (circle_power_arc_product a b h_length m) (fun _ => rfl)
  exact sheets.reindex ((ZMod.finEquiv m).toEquiv.trans (circle_power_fibre_equiv m))

/-- On the sheet labelled `j`, the inverse lifts an angle `t` to `(t+j)/m` turns. -/
theorem circle_power_arc_sheet_inverse (a b : ℝ) (h_length : b - a < 1) (m : ℕ) [NeZero m]
    (j : Fin m) (x : short_circle_arc a b) :
    (((circle_power_arc_sheets a b h_length m).homeomorph j).symm x : Circle) =
      normalized_circle_exp ((((short_circle_arc_chart a b h_length).symm x : ℝ) + (j.val : ℝ)) / m) := by
  change (circle_power_fibre_equiv m (ZMod.finEquiv m j) : Circle) *
    circle_power_arc_section a b h_length m x = _
  rw [finEquiv_eq_intCast, circle_power_fibre_equiv_intCast]
  let t := ((short_circle_arc_chart a b h_length).symm x : ℝ)
  change Circle.exp ((2 * Real.pi) * (((j.val : ℤ) : ℝ) / m)) *
    Circle.exp ((2 * Real.pi) * (t / m)) = Circle.exp ((2 * Real.pi) * ((t + (j.val : ℝ)) / m))
  rw [← Circle.exp_add, Int.cast_natCast]
  congr 1
  ring

end

end MathLibrary.AlgebraicTopology
